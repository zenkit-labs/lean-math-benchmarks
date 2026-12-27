import Mathlib

/--
The ring \(A = k[x,y]/(y^{2} - f(x))\),
where \(k\) is a field and \(f(x) = (x - t_{1})\ldots(x - t_{n})\).
-/
abbrev A {k : Type} [Field k] {n : ℕ} (t : (Fin n) → k) : Type := (MvPolynomial (Fin 2) k) ⧸ Ideal.span {(.X 1 ^ 2) - ∏ (m : Fin n), (.X 0 - .C (t m) : (MvPolynomial (Fin 2) k))}

noncomputable section QuadDedekind

open Polynomial

private lemma two_ne_zero_of_not_charP_two {k : Type} [Field k] (h : ¬ CharP k 2) :
    (2 : k) ≠ 0 := by
  intro h2
  apply h
  refine ⟨fun m => ?_⟩
  constructor
  · intro hm
    have hdiv : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
    have hrem : ((m % 2 : ℕ) : k) = 0 := by
      have hm' : ((2 * (m / 2) + m % 2 : ℕ) : k) = 0 := by rwa [← hdiv]
      simp [Nat.cast_add, Nat.cast_mul, h2] at hm'
      exact hm'
    have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
    interval_cases hmod : m % 2
    · exact Nat.dvd_of_mod_eq_zero hmod
    · simp at hrem
  · rintro ⟨q, rfl⟩
    simp [Nat.cast_mul, h2]

@[ext]
private structure QuadRing (k : Type) [Field k] (f : Polynomial k) where
  a : Polynomial k
  b : Polynomial k

namespace QuadRing

variable {k : Type} [Field k] {f : Polynomial k}

private instance : Zero (QuadRing k f) := ⟨⟨0, 0⟩⟩
private instance : One (QuadRing k f) := ⟨⟨1, 0⟩⟩
private instance : Add (QuadRing k f) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg (QuadRing k f) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private instance : Sub (QuadRing k f) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
private instance : Mul (QuadRing k f) :=
  ⟨fun x y => ⟨x.a * y.a + x.b * y.b * f, x.a * y.b + x.b * y.a⟩⟩

@[simp] private lemma zero_a : (0 : QuadRing k f).a = 0 := rfl
@[simp] private lemma zero_b : (0 : QuadRing k f).b = 0 := rfl
@[simp] private lemma one_a : (1 : QuadRing k f).a = 1 := rfl
@[simp] private lemma one_b : (1 : QuadRing k f).b = 0 := rfl
@[simp] private lemma add_a (x y : QuadRing k f) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma add_b (x y : QuadRing k f) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma neg_a (x : QuadRing k f) : (-x).a = -x.a := rfl
@[simp] private lemma neg_b (x : QuadRing k f) : (-x).b = -x.b := rfl
@[simp] private lemma sub_a (x y : QuadRing k f) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma sub_b (x y : QuadRing k f) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma mul_a (x y : QuadRing k f) : (x * y).a = x.a * y.a + x.b * y.b * f := rfl
@[simp] private lemma mul_b (x y : QuadRing k f) : (x * y).b = x.a * y.b + x.b * y.a := rfl

private instance : CommRing (QuadRing k f) where
  add := (· + ·)
  add_assoc x y z := by apply QuadRing.ext <;> simp <;> ring
  zero := 0
  zero_add x := by apply QuadRing.ext <;> simp
  add_zero x := by apply QuadRing.ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg x y := by apply QuadRing.ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel x := by apply QuadRing.ext <;> simp
  add_comm x y := by apply QuadRing.ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib x y z := by apply QuadRing.ext <;> simp <;> ring
  right_distrib x y z := by apply QuadRing.ext <;> simp <;> ring
  zero_mul x := by apply QuadRing.ext <;> simp
  mul_zero x := by apply QuadRing.ext <;> simp
  mul_assoc x y z := by apply QuadRing.ext <;> simp <;> ring
  one := 1
  one_mul x := by apply QuadRing.ext <;> simp
  mul_one x := by apply QuadRing.ext <;> simp
  mul_comm x y := by apply QuadRing.ext <;> simp <;> ring

private def ofPoly : Polynomial k →+* QuadRing k f where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' p q := by apply QuadRing.ext <;> simp
  map_zero' := rfl
  map_add' p q := by apply QuadRing.ext <;> simp

private instance : Algebra (Polynomial k) (QuadRing k f) :=
  RingHom.toAlgebra ofPoly

private instance : Algebra k (QuadRing k f) :=
  RingHom.toAlgebra (ofPoly.comp Polynomial.C)

@[simp] private lemma algebraMap_poly_apply (p : Polynomial k) :
    algebraMap (Polynomial k) (QuadRing k f) p = ⟨p, 0⟩ := rfl

private def conj (x : QuadRing k f) : QuadRing k f := ⟨x.a, -x.b⟩

private def norm (x : QuadRing k f) : Polynomial k := x.a ^ 2 - x.b ^ 2 * f

private lemma mul_conj (x : QuadRing k f) : x * x.conj = ⟨x.norm, 0⟩ := by
  apply QuadRing.ext <;> simp [conj, norm] <;> ring

private lemma norm_mul (x y : QuadRing k f) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_a, mul_b]
  ring

private lemma isIntegral_poly (x : QuadRing k f) :
    IsIntegral (Polynomial k) x := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * x.a) * Polynomial.X + Polynomial.C x.norm, ?_, ?_⟩
  · have hdeg1 : (Polynomial.C (2 * x.a) * Polynomial.X : Polynomial (Polynomial k)).degree <
        (Polynomial.X ^ 2 : Polynomial (Polynomial k)).degree := by
      calc (Polynomial.C (2 * x.a) * Polynomial.X).degree
          ≤ (Polynomial.C (2 * x.a)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ < 2 := by norm_num
        _ = (Polynomial.X ^ 2 : Polynomial (Polynomial k)).degree := by simp
    have hdeg2 : (Polynomial.C x.norm : Polynomial (Polynomial k)).degree <
        (Polynomial.X ^ 2 - Polynomial.C (2 * x.a) * Polynomial.X : Polynomial (Polynomial k)).degree := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1]
      calc (Polynomial.C x.norm : Polynomial (Polynomial k)).degree
          ≤ 0 := Polynomial.degree_C_le
        _ < 2 := by norm_num
        _ = (Polynomial.X ^ 2 : Polynomial (Polynomial k)).degree := by simp
    have hm1 : (Polynomial.X ^ 2 - Polynomial.C (2 * x.a) * Polynomial.X : Polynomial (Polynomial k)).Monic :=
      (Polynomial.monic_X_pow 2).sub_of_left hdeg1
    exact hm1.add_of_left hdeg2
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, algebraMap_poly_apply]
    apply QuadRing.ext <;> simp [norm, sq] <;> ring

private lemma isNoetherianRing : IsNoetherianRing (QuadRing k f) := by
  let e : QuadRing k f ≃ₗ[Polynomial k] Polynomial k × Polynomial k :=
    { toFun := fun x => (x.a, x.b)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        apply Prod.ext <;> simp [Algebra.smul_def, algebraMap_poly_apply] }
  haveI : IsNoetherian (Polynomial k) (QuadRing k f) :=
    isNoetherian_of_linearEquiv e.symm
  exact isNoetherian_of_tower (Polynomial k) inferInstance

private lemma norm_eq_zero_iff (hf_odd : Odd f.natDegree) (x : QuadRing k f) :
    x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hf0 : f ≠ 0 := by
      intro hf
      rw [hf, Polynomial.natDegree_zero] at hf_odd
      rcases hf_odd with ⟨m, hm⟩
      omega
    have heq : x.a ^ 2 = x.b ^ 2 * f := sub_eq_zero.mp h
    by_cases hb : x.b = 0
    · have ha2 : x.a ^ 2 = 0 := by simpa [hb] using heq
      have ha : x.a = 0 := sq_eq_zero_iff.mp ha2
      apply QuadRing.ext <;> simp [ha, hb]
    · have hbf0 : x.b ^ 2 * f ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) hf0
      have ha0 : x.a ≠ 0 := by
        intro ha
        rw [ha, zero_pow (by norm_num)] at heq
        exact hbf0 heq.symm
      have hd1 : (x.a ^ 2).natDegree = 2 * x.a.natDegree := Polynomial.natDegree_pow x.a 2
      have hd2 : (x.b ^ 2 * f).natDegree = 2 * x.b.natDegree + f.natDegree := by
        rw [Polynomial.natDegree_mul (pow_ne_zero 2 hb) hf0, Polynomial.natDegree_pow x.b 2]
      have hdeg := congrArg Polynomial.natDegree heq
      rw [hd1, hd2] at hdeg
      rcases hf_odd with ⟨m, hm⟩
      omega
  · rintro rfl
    simp [norm]

private lemma isDomain (hf_odd : Odd f.natDegree) : IsDomain (QuadRing k f) := by
  haveI : Nontrivial (QuadRing k f) := ⟨⟨0, 1, fun h => by
    have := congrArg QuadRing.a h
    simp at this⟩⟩
  haveI : NoZeroDivisors (QuadRing k f) := ⟨fun {x y} hxy => by
    have hn : x.norm * y.norm = 0 := by
      rw [← norm_mul, hxy, (norm_eq_zero_iff hf_odd 0).mpr rfl]
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((norm_eq_zero_iff hf_odd x).mp hx)
    · exact Or.inr ((norm_eq_zero_iff hf_odd y).mp hy)⟩
  exact NoZeroDivisors.to_isDomain (QuadRing k f)

private lemma dimensionLEOne (hf_odd : Odd f.natDegree) : Ring.DimensionLEOne (QuadRing k f) := by
  refine ⟨fun {P} hP0 hP => ?_⟩
  have hP_ne_bot : ∃ x ∈ P, x ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hP0
    ext x
    simp only [Ideal.mem_bot]
    exact ⟨fun hx => hall x hx, fun hx => hx ▸ P.zero_mem⟩
  obtain ⟨x, hxP, hx0⟩ := hP_ne_bot
  let p : Ideal (Polynomial k) := P.comap (algebraMap (Polynomial k) (QuadRing k f))
  have hp_prime : p.IsPrime := Ideal.IsPrime.comap _
  have hp_ne_bot : p ≠ ⊥ := by
    intro hbot
    have hnorm_mem : x.norm ∈ p := by
      change algebraMap (Polynomial k) (QuadRing k f) x.norm ∈ P
      rw [algebraMap_poly_apply, ← mul_conj]
      exact P.mul_mem_right x.conj hxP
    rw [hbot, Ideal.mem_bot] at hnorm_mem
    exact hx0 ((norm_eq_zero_iff hf_odd x).mp hnorm_mem)
  have hp_max : p.IsMaximal := hp_prime.isMaximal hp_ne_bot
  have hint : (algebraMap (Polynomial k) (QuadRing k f)).IsIntegral := fun z => isIntegral_poly z
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' _ hint P hp_max

end QuadRing

@[ext]
private structure QuadField (k : Type) [Field k] (f : Polynomial k) where
  a : RatFunc k
  b : RatFunc k

namespace QuadField

variable {k : Type} [Field k] {f : Polynomial k}

private def fR (f : Polynomial k) : RatFunc k := algebraMap (Polynomial k) (RatFunc k) f

private instance : Zero (QuadField k f) := ⟨⟨0, 0⟩⟩
private instance : One (QuadField k f) := ⟨⟨1, 0⟩⟩
private instance : Add (QuadField k f) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg (QuadField k f) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private instance : Sub (QuadField k f) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
private instance : Mul (QuadField k f) :=
  ⟨fun x y => ⟨x.a * y.a + x.b * y.b * fR f, x.a * y.b + x.b * y.a⟩⟩

@[simp] private lemma zero_a : (0 : QuadField k f).a = 0 := rfl
@[simp] private lemma zero_b : (0 : QuadField k f).b = 0 := rfl
@[simp] private lemma one_a : (1 : QuadField k f).a = 1 := rfl
@[simp] private lemma one_b : (1 : QuadField k f).b = 0 := rfl
@[simp] private lemma add_a (x y : QuadField k f) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma add_b (x y : QuadField k f) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma neg_a (x : QuadField k f) : (-x).a = -x.a := rfl
@[simp] private lemma neg_b (x : QuadField k f) : (-x).b = -x.b := rfl
@[simp] private lemma sub_a (x y : QuadField k f) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma sub_b (x y : QuadField k f) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma mul_a (x y : QuadField k f) : (x * y).a = x.a * y.a + x.b * y.b * fR f := rfl
@[simp] private lemma mul_b (x y : QuadField k f) : (x * y).b = x.a * y.b + x.b * y.a := rfl

private instance : CommRing (QuadField k f) where
  add := (· + ·)
  add_assoc x y z := by apply QuadField.ext <;> simp <;> ring
  zero := 0
  zero_add x := by apply QuadField.ext <;> simp
  add_zero x := by apply QuadField.ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg x y := by apply QuadField.ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel x := by apply QuadField.ext <;> simp
  add_comm x y := by apply QuadField.ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib x y z := by apply QuadField.ext <;> simp <;> ring
  right_distrib x y z := by apply QuadField.ext <;> simp <;> ring
  zero_mul x := by apply QuadField.ext <;> simp
  mul_zero x := by apply QuadField.ext <;> simp
  mul_assoc x y z := by apply QuadField.ext <;> simp <;> ring
  one := 1
  one_mul x := by apply QuadField.ext <;> simp
  mul_one x := by apply QuadField.ext <;> simp
  mul_comm x y := by apply QuadField.ext <;> simp <;> ring

private def norm (x : QuadField k f) : RatFunc k := x.a ^ 2 - x.b ^ 2 * fR f

private lemma norm_eq_zero_iff (hf_odd : Odd f.natDegree) (x : QuadField k f) :
    x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨a₁, ⟨b₁, hb₁⟩, ha₁⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial k)) x.a
    obtain ⟨a₂, ⟨b₂, hb₂⟩, ha₂⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial k)) x.b
    have hb₁0 : b₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁
    have hb₂0 : b₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₂
    have ha₁' : x.a = algebraMap (Polynomial k) (RatFunc k) a₁ / algebraMap (Polynomial k) (RatFunc k) b₁ := by
      rw [← ha₁, IsFractionRing.mk'_eq_div]
    have ha₂' : x.b = algebraMap (Polynomial k) (RatFunc k) a₂ / algebraMap (Polynomial k) (RatFunc k) b₂ := by
      rw [← ha₂, IsFractionRing.mk'_eq_div]
    have hmb₁ : algebraMap (Polynomial k) (RatFunc k) b₁ ≠ 0 := by
      intro hz
      exact hb₁0 (IsFractionRing.injective (Polynomial k) (RatFunc k) (by simpa using hz))
    have hmb₂ : algebraMap (Polynomial k) (RatFunc k) b₂ ≠ 0 := by
      intro hz
      exact hb₂0 (IsFractionRing.injective (Polynomial k) (RatFunc k) (by simpa using hz))
    have hclear : algebraMap (Polynomial k) (RatFunc k) ((a₁ * b₂) ^ 2 - (a₂ * b₁) ^ 2 * f) = 0 := by
      have h0 : (x.a ^ 2 - x.b ^ 2 * fR f) * (algebraMap (Polynomial k) (RatFunc k) b₁ *
          algebraMap (Polynomial k) (RatFunc k) b₂) ^ 2 = 0 := by
        rw [show x.a ^ 2 - x.b ^ 2 * fR f = x.norm from rfl, h, zero_mul]
      rw [ha₁', ha₂', fR] at h0
      have hcalc : ((algebraMap (Polynomial k) (RatFunc k) a₁ / algebraMap (Polynomial k) (RatFunc k) b₁) ^ 2 -
          (algebraMap (Polynomial k) (RatFunc k) a₂ / algebraMap (Polynomial k) (RatFunc k) b₂) ^ 2 *
          algebraMap (Polynomial k) (RatFunc k) f) *
          (algebraMap (Polynomial k) (RatFunc k) b₁ * algebraMap (Polynomial k) (RatFunc k) b₂) ^ 2 =
          algebraMap (Polynomial k) (RatFunc k) ((a₁ * b₂) ^ 2 - (a₂ * b₁) ^ 2 * f) := by
        simp only [map_sub, map_pow, map_mul]
        field_simp [hmb₁, hmb₂]
        ring
      rw [← hcalc]
      exact h0
    have hpoly : (a₁ * b₂) ^ 2 - (a₂ * b₁) ^ 2 * f = 0 :=
      IsFractionRing.injective (Polynomial k) (RatFunc k) (by simpa using hclear)
    have hq0 : (⟨a₁ * b₂, a₂ * b₁⟩ : QuadRing k f) = 0 :=
      (QuadRing.norm_eq_zero_iff hf_odd ⟨a₁ * b₂, a₂ * b₁⟩).mp hpoly
    have h1 : a₁ * b₂ = 0 := congrArg QuadRing.a hq0
    have h2 : a₂ * b₁ = 0 := congrArg QuadRing.b hq0
    have ha₁0 : a₁ = 0 := (mul_eq_zero.mp h1).resolve_right hb₂0
    have ha₂0 : a₂ = 0 := (mul_eq_zero.mp h2).resolve_right hb₁0
    apply QuadField.ext <;> simp [ha₁', ha₂', ha₁0, ha₂0]
  · rintro rfl
    simp [norm]

private def instField (hf_odd : Odd f.natDegree) : Field (QuadField k f) where
  inv x := ⟨x.a / x.norm, -x.b / x.norm⟩
  exists_pair_ne := ⟨0, 1, fun h => by
    have := congrArg QuadField.a h
    simp at this⟩
  mul_inv_cancel x hx := by
    have hn : x.norm ≠ 0 := fun h0 => hx ((norm_eq_zero_iff hf_odd x).mp h0)
    apply QuadField.ext <;> simp only [mul_a, mul_b, one_a, one_b]
    · dsimp [norm] at hn ⊢
      field_simp [hn]
      ring
    · dsimp [norm] at hn ⊢
      field_simp [hn]
      ring
  inv_zero := by
    apply QuadField.ext <;> simp [norm]
  nnqsmul := _
  qsmul := _

private def ofQuadRing : QuadRing k f →+* QuadField k f where
  toFun x := ⟨algebraMap (Polynomial k) (RatFunc k) x.a, algebraMap (Polynomial k) (RatFunc k) x.b⟩
  map_one' := by apply QuadField.ext <;> simp
  map_mul' x y := by apply QuadField.ext <;> simp [fR]
  map_zero' := by apply QuadField.ext <;> simp
  map_add' x y := by apply QuadField.ext <;> simp

private def ofRatFunc : RatFunc k →+* QuadField k f where
  toFun u := ⟨u, 0⟩
  map_one' := rfl
  map_mul' u v := by apply QuadField.ext <;> simp
  map_zero' := rfl
  map_add' u v := by apply QuadField.ext <;> simp

private instance : Algebra (QuadRing k f) (QuadField k f) :=
  RingHom.toAlgebra ofQuadRing

private instance : Algebra (Polynomial k) (QuadField k f) :=
  RingHom.toAlgebra (ofRatFunc.comp (algebraMap (Polynomial k) (RatFunc k)))

private instance : IsScalarTower (Polynomial k) (QuadRing k f) (QuadField k f) :=
  IsScalarTower.of_algebraMap_eq fun p => by
    apply QuadField.ext
    · rfl
    · change (0 : RatFunc k) = algebraMap (Polynomial k) (RatFunc k) 0
      simp

private lemma isFractionRing (hf_odd : Odd f.natDegree) :
    IsFractionRing (QuadRing k f) (QuadField k f) := by
  letI : IsDomain (QuadRing k f) := QuadRing.isDomain hf_odd
  letI : Field (QuadField k f) := instField hf_odd
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨x, hx⟩
    have hx0 : x ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hx
    have hfx : ofQuadRing x ≠ 0 := by
      intro h0
      apply hx0
      apply QuadRing.ext
      · exact IsFractionRing.injective (Polynomial k) (RatFunc k)
          (by simpa [ofQuadRing] using congrArg QuadField.a h0)
      · exact IsFractionRing.injective (Polynomial k) (RatFunc k)
          (by simpa [ofQuadRing] using congrArg QuadField.b h0)
    exact isUnit_iff_ne_zero.mpr hfx
  · intro z
    obtain ⟨a₁, ⟨b₁, hb₁⟩, ha₁⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial k)) z.a
    obtain ⟨a₂, ⟨b₂, hb₂⟩, ha₂⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial k)) z.b
    have hb₁0 : b₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁
    have hb₂0 : b₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₂
    have hb12_ne : (⟨b₁ * b₂, 0⟩ : QuadRing k f) ≠ 0 := by
      intro h0
      exact mul_ne_zero hb₁0 hb₂0 (congrArg QuadRing.a h0)
    refine ⟨(⟨a₁ * b₂, a₂ * b₁⟩, ⟨⟨b₁ * b₂, 0⟩, mem_nonZeroDivisors_iff_ne_zero.mpr hb12_ne⟩), ?_⟩
    have hmb₁ : algebraMap (Polynomial k) (RatFunc k) b₁ ≠ 0 := fun hz =>
      hb₁0 (IsFractionRing.injective (Polynomial k) (RatFunc k) (by simpa using hz))
    have hmb₂ : algebraMap (Polynomial k) (RatFunc k) b₂ ≠ 0 := fun hz =>
      hb₂0 (IsFractionRing.injective (Polynomial k) (RatFunc k) (by simpa using hz))
    have ha₁' : z.a = algebraMap (Polynomial k) (RatFunc k) a₁ / algebraMap (Polynomial k) (RatFunc k) b₁ := by
      rw [← ha₁, IsFractionRing.mk'_eq_div]
    have ha₂' : z.b = algebraMap (Polynomial k) (RatFunc k) a₂ / algebraMap (Polynomial k) (RatFunc k) b₂ := by
      rw [← ha₂, IsFractionRing.mk'_eq_div]
    apply QuadField.ext
    · simp only [mul_a]
      change z.a * algebraMap (Polynomial k) (RatFunc k) (b₁ * b₂) +
        z.b * algebraMap (Polynomial k) (RatFunc k) 0 * fR f =
        algebraMap (Polynomial k) (RatFunc k) (a₁ * b₂)
      rw [map_zero, mul_zero, zero_mul, add_zero, ha₁', map_mul, map_mul]
      field_simp [hmb₁]
      ring
    · simp only [mul_b]
      change z.a * algebraMap (Polynomial k) (RatFunc k) 0 +
        z.b * algebraMap (Polynomial k) (RatFunc k) (b₁ * b₂) =
        algebraMap (Polynomial k) (RatFunc k) (a₂ * b₁)
      rw [map_zero, mul_zero, zero_add, ha₂', map_mul, map_mul]
      field_simp [hmb₂]
      ring
  · intro x y hxy
    have hxy' : x = y := by
      apply QuadRing.ext
      · exact IsFractionRing.injective (Polynomial k) (RatFunc k) (congrArg QuadField.a hxy)
      · exact IsFractionRing.injective (Polynomial k) (RatFunc k) (congrArg QuadField.b hxy)
    exact ⟨1, by simp [hxy']⟩

private def conjAlgEquiv : QuadField k f ≃ₐ[Polynomial k] QuadField k f where
  toFun x := ⟨x.a, -x.b⟩
  invFun x := ⟨x.a, -x.b⟩
  left_inv x := by apply QuadField.ext <;> simp
  right_inv x := by apply QuadField.ext <;> simp
  map_mul' x y := by apply QuadField.ext <;> (dsimp; ring)
  map_add' x y := by
    apply QuadField.ext
    · rfl
    · exact neg_add x.b y.b
  commutes' p := by
    apply QuadField.ext
    · rfl
    · change -(0 : RatFunc k) = 0
      simp

private lemma isIntegral_ratFunc_of_ofRatFunc {u : RatFunc k}
    (hu : IsIntegral (Polynomial k) (ofRatFunc u : QuadField k f)) :
    IsIntegral (Polynomial k) u := by
  obtain ⟨P, hPmonic, hPeval⟩ := hu
  refine ⟨P, hPmonic, ?_⟩
  have ha := congrArg QuadField.a hPeval
  have hcomm : ∀ q : Polynomial (Polynomial k),
      Polynomial.eval₂ (algebraMap (Polynomial k) (QuadField k f)) (ofRatFunc u) q =
      ofRatFunc (Polynomial.eval₂ (algebraMap (Polynomial k) (RatFunc k)) u q) := by
    intro q
    induction q using Polynomial.induction_on' with
    | h_add p₁ p₂ hp₁ hp₂ => simp [Polynomial.eval₂_add, hp₁, hp₂]
    | h_monomial d c =>
      simp only [Polynomial.eval₂_monomial, map_mul, map_pow]
      rfl
  rw [hcomm P] at ha
  exact ha

private lemma integral_mem_quadRing
    {n : ℕ} {t : Fin n → k} (h_char : ¬ CharP k 2) (h_inj : Function.Injective t)
    {f : Polynomial k} (hf : f = ∏ m : Fin n, (Polynomial.X - Polynomial.C (t m)))
    {x : QuadField k f} (hx : IsIntegral (QuadRing k f) x) :
    ∃ y : QuadRing k f, algebraMap (QuadRing k f) (QuadField k f) y = x := by
  classical
  have hAlgInt : Algebra.IsIntegral (Polynomial k) (QuadRing k f) := ⟨QuadRing.isIntegral_poly⟩
  have hx_poly : IsIntegral (Polynomial k) x :=
    @isIntegral_trans (Polynomial k) (QuadRing k f) (QuadField k f) _ _ _ _ _ _ _ hAlgInt x hx
  have hconj_poly : IsIntegral (Polynomial k) (conjAlgEquiv x) :=
    hx_poly.map conjAlgEquiv.toAlgHom
  have hsum : IsIntegral (Polynomial k) (x + conjAlgEquiv x) := hx_poly.add hconj_poly
  have hmul : IsIntegral (Polynomial k) (x * conjAlgEquiv x) := hx_poly.mul hconj_poly
  have h2a_eq : x + conjAlgEquiv x = ofRatFunc (2 * x.a) := by
    apply QuadField.ext
    · change x.a + x.a = 2 * x.a; ring
    · change x.b + -x.b = 0; ring
  rw [h2a_eq] at hsum
  have h2a_int : IsIntegral (Polynomial k) (2 * x.a) := isIntegral_ratFunc_of_ofRatFunc hsum
  obtain ⟨p₂, hp₂⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h2a_int
  have h2ne : (2 : k) ≠ 0 := two_ne_zero_of_not_charP_two h_char
  let pa : Polynomial k := Polynomial.C (2 : k)⁻¹ * p₂
  have hpa : algebraMap (Polynomial k) (RatFunc k) pa = x.a := by
    have h2R : algebraMap (Polynomial k) (RatFunc k) (Polynomial.C (2 : k)) = (2 : RatFunc k) := by
      have hC2 : Polynomial.C (2 : k) = (2 : Polynomial k) := map_ofNat Polynomial.C 2
      rw [hC2, map_ofNat]
    have h2R_ne : (2 : RatFunc k) ≠ 0 := by
      rw [← h2R]
      intro h0
      have hC0 : Polynomial.C (2 : k) = 0 :=
        IsFractionRing.injective (Polynomial k) (RatFunc k) (by simpa using h0)
      exact h2ne (Polynomial.C_eq_zero.mp hC0)
    have hcalc : (2 : RatFunc k) * algebraMap (Polynomial k) (RatFunc k) pa = (2 : RatFunc k) * x.a := by
      rw [← hp₂, ← h2R, ← map_mul]
      congr 1
      dsimp [pa]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ h2ne, Polynomial.C_1, one_mul]
    exact mul_left_cancel₀ h2R_ne hcalc
  have hprod_eq : x * conjAlgEquiv x = ofRatFunc (x.a ^ 2 - x.b ^ 2 * fR f) := by
    apply QuadField.ext <;> simp [conjAlgEquiv, ofRatFunc] <;> ring
  rw [hprod_eq] at hmul
  have hnorm_int : IsIntegral (Polynomial k) (x.a ^ 2 - x.b ^ 2 * fR f) :=
    isIntegral_ratFunc_of_ofRatFunc hmul
  obtain ⟨pN, hpN⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hnorm_int
  have hbf_alg : algebraMap (Polynomial k) (RatFunc k) (pa ^ 2 - pN) = x.b ^ 2 * fR f := by
    rw [map_sub, map_pow, hpa, hpN]
    ring
  obtain ⟨u₀, ⟨v₀, hv₀⟩, huv₀⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial k)) x.b
  have hv₀_ne : v₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hv₀
  let d := EuclideanDomain.gcd u₀ v₀
  have hd_ne : d ≠ 0 := fun h0 => hv₀_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left u₀ v₀
  obtain ⟨v, hv⟩ := EuclideanDomain.gcd_dvd_right u₀ v₀
  have hv_ne : v ≠ 0 := fun h0 => hv₀_ne (by rw [hv, h0, mul_zero])
  have hcop : IsCoprime u v := by
    let ca := EuclideanDomain.gcdA u₀ v₀
    let cb := EuclideanDomain.gcdB u₀ v₀
    refine ⟨ca, cb, ?_⟩
    apply mul_left_cancel₀ hd_ne
    have hbez : d = u₀ * ca + v₀ * cb := EuclideanDomain.gcd_eq_gcd_ab u₀ v₀
    calc d * (ca * u + cb * v)
        = (d * u) * ca + (d * v) * cb := by ring
      _ = u₀ * ca + v₀ * cb := by rw [← hu, ← hv]
      _ = d * 1 := by rw [← hbez, mul_one]
  have hxb : x.b = algebraMap (Polynomial k) (RatFunc k) u / algebraMap (Polynomial k) (RatFunc k) v := by
    have huv' : x.b = algebraMap (Polynomial k) (RatFunc k) u₀ / algebraMap (Polynomial k) (RatFunc k) v₀ := by
      rw [← huv₀, IsFractionRing.mk'_eq_div]
    have hmv₀ : algebraMap (Polynomial k) (RatFunc k) v₀ ≠ 0 := fun h0 =>
      hv₀_ne (IsFractionRing.injective (Polynomial k) (RatFunc k) (by simpa using h0))
    have hmv : algebraMap (Polynomial k) (RatFunc k) v ≠ 0 := fun h0 =>
      hv_ne (IsFractionRing.injective (Polynomial k) (RatFunc k) (by simpa using h0))
    rw [huv', div_eq_div_iff hmv₀ hmv, ← map_mul, ← map_mul]
    congr 1
    calc u₀ * v = (d * u) * v := by rw [hu]
      _ = u * (d * v) := by ring
      _ = u * v₀ := by rw [← hv]
  have hmv : algebraMap (Polynomial k) (RatFunc k) v ≠ 0 := fun h0 =>
    hv_ne (IsFractionRing.injective (Polynomial k) (RatFunc k) (by simpa using h0))
  have hdvd_eq : (pa ^ 2 - pN) * v ^ 2 = u ^ 2 * f := by
    apply IsFractionRing.injective (Polynomial k) (RatFunc k)
    rw [map_mul, map_pow, hbf_alg, hxb, fR, map_mul, map_pow]
    field_simp [hmv]
  have hv2_dvd : v ^ 2 ∣ f := by
    have h1 : v ^ 2 ∣ u ^ 2 * f := ⟨pa ^ 2 - pN, by rw [← hdvd_eq, mul_comm]⟩
    exact (hcop.pow_left.pow_right).symm.dvd_of_dvd_mul_left h1
  have hv_unit : IsUnit v := by
    by_contra hnu
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hv_ne
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq2_dvd_f : q ^ 2 ∣ f := dvd_trans (pow_dvd_pow_of_dvd hq_dvd 2) hv2_dvd
    have hq_dvd_f : q ∣ ∏ m : Fin n, (Polynomial.X - Polynomial.C (t m)) :=
      hf ▸ dvd_trans (dvd_pow_self q (by norm_num)) hq2_dvd_f
    obtain ⟨m₀, _, hq_dvd_lin⟩ := (hq_prime.dvd_finset_prod_iff _).mp hq_dvd_f
    have hlin_irr : Irreducible (Polynomial.X - Polynomial.C (t m₀)) :=
      Polynomial.irreducible_X_sub_C (t m₀)
    have hassoc : Associated q (Polynomial.X - Polynomial.C (t m₀)) :=
      hq_irr.associated_of_dvd hlin_irr hq_dvd_lin
    have hlin2_dvd_f : (Polynomial.X - Polynomial.C (t m₀)) ^ 2 ∣ f :=
      dvd_trans (pow_dvd_pow_of_dvd hassoc.symm.dvd 2) hq2_dvd_f
    have hf_split : f = (Polynomial.X - Polynomial.C (t m₀)) *
        ∏ m ∈ Finset.univ.erase m₀, (Polynomial.X - Polynomial.C (t m)) := by
      rw [hf, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    rw [hf_split, sq] at hlin2_dvd_f
    have hlin_ne : (Polynomial.X - Polynomial.C (t m₀)) ≠ 0 := Polynomial.X_sub_C_ne_zero (t m₀)
    have hlin_dvd_rest : (Polynomial.X - Polynomial.C (t m₀)) ∣
        ∏ m ∈ Finset.univ.erase m₀, (Polynomial.X - Polynomial.C (t m)) :=
      (mul_dvd_mul_iff_left hlin_ne).mp hlin2_dvd_f
    obtain ⟨r, hr⟩ := hlin_dvd_rest
    have heval := congrArg (Polynomial.eval (t m₀)) hr
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul, Polynomial.eval_prod] at heval
    rw [Finset.prod_eq_zero_iff] at heval
    obtain ⟨m₁, hm₁_mem, hm₁_zero⟩ := heval
    have htm : t m₀ = t m₁ := sub_eq_zero.mp hm₁_zero
    exact (Finset.ne_of_mem_erase hm₁_mem) (h_inj htm).symm
  obtain ⟨uv, huv⟩ := hv_unit
  let pb : Polynomial k := u * (↑uv⁻¹ : Polynomial k)
  have hpb : algebraMap (Polynomial k) (RatFunc k) pb = x.b := by
    rw [hxb, ← huv]
    have hinv : algebraMap (Polynomial k) (RatFunc k) (↑uv⁻¹ : Polynomial k) *
        algebraMap (Polynomial k) (RatFunc k) (↑uv : Polynomial k) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have huvR : algebraMap (Polynomial k) (RatFunc k) (↑uv : Polynomial k) ≠ 0 := by
      rwa [huv]
    dsimp [pb]
    rw [map_mul, eq_div_iff huvR, mul_assoc, mul_comm (algebraMap _ _ (↑uv⁻¹ : Polynomial k)),
      mul_comm (algebraMap _ _ (↑uv : Polynomial k)), hinv, mul_one]
  refine ⟨⟨pa, pb⟩, ?_⟩
  apply QuadField.ext
  · exact hpa
  · exact hpb

end QuadField

private def equivQuadRing {k : Type} [Field k] {n : ℕ} (t : Fin n → k) :
    A t ≃+* QuadRing k (∏ m : Fin n, (Polynomial.X - Polynomial.C (t m))) := by
  set f : Polynomial k := ∏ m : Fin n, (Polynomial.X - Polynomial.C (t m))
  set I : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span {(.X 1 ^ 2) - ∏ (m : Fin n), (.X 0 - .C (t m) : (MvPolynomial (Fin 2) k))}
  let φ0 : MvPolynomial (Fin 2) k →ₐ[k] QuadRing k f :=
    MvPolynomial.aeval ![(⟨Polynomial.X, 0⟩ : QuadRing k f), (⟨0, 1⟩ : QuadRing k f)]
  have hφ0_X0 : φ0 (MvPolynomial.X 0) = ⟨Polynomial.X, 0⟩ := by simp [φ0]
  have hφ0_X1 : φ0 (MvPolynomial.X 1) = ⟨0, 1⟩ := by simp [φ0]
  have hφ0_C : ∀ c : k, φ0 (MvPolynomial.C c) = ⟨Polynomial.C c, 0⟩ := fun c => by
    rw [MvPolynomial.aeval_C]
    rfl
  have hφ0_ker : ∀ g ∈ I, φ0 g = 0 := by
    intro g hg
    rw [Ideal.mem_span_singleton] at hg
    obtain ⟨q, rfl⟩ := hg
    rw [map_mul]
    have hgen : φ0 ((.X 1 ^ 2) - ∏ (m : Fin n), (.X 0 - .C (t m) : (MvPolynomial (Fin 2) k))) = 0 := by
      rw [map_sub, map_pow, map_prod]
      have hprod : (∏ m : Fin n, φ0 (.X 0 - .C (t m))) = ⟨f, 0⟩ := by
        have hstep : ∀ s : Finset (Fin n),
            (∏ m ∈ s, φ0 (.X 0 - .C (t m))) = ⟨∏ m ∈ s, (Polynomial.X - Polynomial.C (t m)), 0⟩ := by
          intro s
          induction s using Finset.induction_on with
          | empty => rfl
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
            have hterm : φ0 (.X 0 - .C (t a)) = ⟨Polynomial.X - Polynomial.C (t a), 0⟩ := by
              rw [map_sub, hφ0_X0, hφ0_C]
              apply QuadRing.ext <;> simp
            rw [hterm]
            apply QuadRing.ext <;> simp
        exact hstep Finset.univ
      rw [hφ0_X1, hprod]
      apply QuadRing.ext <;> simp [sq]
    rw [hgen, zero_mul]
  let toFunHom : A t →+* QuadRing k f := Ideal.Quotient.lift I φ0.toRingHom hφ0_ker
  let embX : Polynomial k →+* MvPolynomial (Fin 2) k :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  let invFun : QuadRing k f → A t := fun z =>
    Ideal.Quotient.mk I (embX z.a + embX z.b * MvPolynomial.X 1)
  have hφ0_embX : ∀ p : Polynomial k, φ0 (embX p) = ⟨p, 0⟩ := by
    intro p
    induction p using Polynomial.induction_on' with
    | h_add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, map_add, hp₁, hp₂]
      apply QuadRing.ext <;> simp
    | h_monomial d c =>
      have hpow : ∀ m : ℕ, ((⟨Polynomial.X, 0⟩ : QuadRing k f) ^ m) = ⟨Polynomial.X ^ m, 0⟩ := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [pow_succ, pow_succ, ihm]
          apply QuadRing.ext <;> simp
      have hemb_mon : embX (Polynomial.monomial d c) = MvPolynomial.C c * MvPolynomial.X 0 ^ d := by
        simp [embX, Polynomial.eval₂_monomial]
      rw [hemb_mon, map_mul, map_pow, hφ0_C, hφ0_X0, hpow d]
      apply QuadRing.ext
      · simp only [QuadRing.mul_a, zero_mul, add_zero, Polynomial.C_mul_X_pow_eq_monomial]
      · simp only [QuadRing.mul_b, mul_zero, zero_mul, add_zero]
  have hright : Function.RightInverse invFun toFunHom := by
    intro z
    dsimp [invFun, toFunHom]
    rw [Ideal.Quotient.lift_mk]
    change φ0 (embX z.a + embX z.b * MvPolynomial.X 1) = z
    rw [map_add, map_mul, hφ0_embX z.a, hφ0_embX z.b, hφ0_X1]
    apply QuadRing.ext <;> simp
  have hinv_add : ∀ x y : QuadRing k f, invFun (x + y) = invFun x + invFun y := by
    intro x y
    dsimp [invFun]
    rw [← map_add (Ideal.Quotient.mk I)]
    congr 1
    simp only [QuadRing.add_a, QuadRing.add_b, map_add]
    ring
  have hinv_mul : ∀ x y : QuadRing k f, invFun (x * y) = invFun x * invFun y := by
    intro x y
    dsimp [invFun]
    rw [← map_mul (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    have hf_emb : embX f = ∏ m : Fin n, (MvPolynomial.X 0 - MvPolynomial.C (t m)) := by
      have hf' : embX (∏ m : Fin n, (Polynomial.X - Polynomial.C (t m))) =
          ∏ m : Fin n, embX (Polynomial.X - Polynomial.C (t m)) := map_prod embX _ _
      rw [show f = ∏ m : Fin n, (Polynomial.X - Polynomial.C (t m)) from rfl, hf']
      refine Finset.prod_congr rfl fun m _ => ?_
      simp [embX]
    have hdiff : (embX (x.a * y.a + x.b * y.b * f) + embX (x.a * y.b + x.b * y.a) * MvPolynomial.X 1) -
        (embX x.a + embX x.b * MvPolynomial.X 1) * (embX y.a + embX y.b * MvPolynomial.X 1) =
        -(embX x.b * embX y.b) *
        ((MvPolynomial.X 1 ^ 2) - ∏ m : Fin n, (MvPolynomial.X 0 - MvPolynomial.C (t m))) := by
      simp only [map_add, map_mul, hf_emb]
      ring
    rw [hdiff]
    exact Ideal.mul_mem_left I _ (Ideal.subset_span (Set.mem_singleton _))
  let invHom : QuadRing k f →+* A t :=
    { toFun := invFun
      map_one' := by
        show Ideal.Quotient.mk I (embX 1 + embX 0 * MvPolynomial.X 1) = Ideal.Quotient.mk I 1
        rw [map_one, map_zero, zero_mul, add_zero]
      map_mul' := hinv_mul
      map_zero' := by
        show Ideal.Quotient.mk I (embX 0 + embX 0 * MvPolynomial.X 1) = Ideal.Quotient.mk I 0
        rw [map_zero, zero_mul, add_zero]
      map_add' := hinv_add }
  have hleft : Function.LeftInverse invHom toFunHom := by
    have hcomp : (invHom.comp toFunHom).comp (Ideal.Quotient.mk I) = Ideal.Quotient.mk I := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change invHom (φ0 (MvPolynomial.C c)) = Ideal.Quotient.mk I (MvPolynomial.C c)
        rw [hφ0_C]
        show Ideal.Quotient.mk I (embX (Polynomial.C c) + embX 0 * MvPolynomial.X 1) =
          Ideal.Quotient.mk I (MvPolynomial.C c)
        rw [map_zero, zero_mul, add_zero]
        simp [embX]
      · intro i
        fin_cases i
        · change invHom (φ0 (MvPolynomial.X 0)) = Ideal.Quotient.mk I (MvPolynomial.X 0)
          rw [hφ0_X0]
          show Ideal.Quotient.mk I (embX Polynomial.X + embX 0 * MvPolynomial.X 1) =
            Ideal.Quotient.mk I (MvPolynomial.X 0)
          rw [map_zero, zero_mul, add_zero]
          simp [embX]
        · change invHom (φ0 (MvPolynomial.X 1)) = Ideal.Quotient.mk I (MvPolynomial.X 1)
          rw [hφ0_X1]
          show Ideal.Quotient.mk I (embX 0 + embX 1 * MvPolynomial.X 1) =
            Ideal.Quotient.mk I (MvPolynomial.X 1)
          rw [map_zero, map_one, one_mul, zero_add]
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H p => exact congrFun (congrArg DFunLike.coe hcomp) p
  exact RingEquiv.ofHomInv toFunHom invHom (RingHom.ext hleft) (RingHom.ext hright)

private lemma natDegree_f {k : Type} [Field k] {n : ℕ} (t : Fin n → k) :
    (∏ m : Fin n, (Polynomial.X - Polynomial.C (t m))).natDegree = n := by
  rw [Polynomial.natDegree_prod _ _ (fun m _ => Polynomial.X_sub_C_ne_zero (t m))]
  simp [Polynomial.natDegree_X_sub_C]

private lemma isDedekindDomain_A {k : Type} [Field k] (h_char : ¬ CharP k 2)
    {n : ℕ} (h_odd : Odd n) (t : (Fin n) → k) (h_inj : Function.Injective t) :
    IsDedekindDomain (A t) := by
  classical
  set f : Polynomial k := ∏ m : Fin n, (Polynomial.X - Polynomial.C (t m))
  have hf_deg : f.natDegree = n := natDegree_f t
  have hf_odd : Odd f.natDegree := by rwa [hf_deg]
  let e : A t ≃+* QuadRing k f := equivQuadRing t
  letI hDomQ : IsDomain (QuadRing k f) := QuadRing.isDomain hf_odd
  letI hNoethQ : IsNoetherianRing (QuadRing k f) := QuadRing.isNoetherianRing
  letI hDimQ : Ring.DimensionLEOne (QuadRing k f) := QuadRing.dimensionLEOne hf_odd
  letI hFld : Field (QuadField k f) := QuadField.instField hf_odd
  letI hFracQ : IsFractionRing (QuadRing k f) (QuadField k f) := QuadField.isFractionRing hf_odd
  haveI hNontrivA : Nontrivial (A t) :=
    ⟨⟨e.symm 0, e.symm 1, fun h => zero_ne_one (e.symm.injective h)⟩⟩
  haveI hNZDA : NoZeroDivisors (A t) := ⟨fun {x y} hxy => by
    have h0 : e x * e y = 0 := by rw [← map_mul, hxy, map_zero]
    rcases mul_eq_zero.mp h0 with hx | hy
    · exact Or.inl (e.injective (by simpa using hx))
    · exact Or.inr (e.injective (by simpa using hy))⟩
  letI hDomA : IsDomain (A t) := NoZeroDivisors.to_isDomain (A t)
  have hNoethA : IsNoetherianRing (A t) := isNoetherianRing_of_ringEquiv (QuadRing k f) e.symm
  have hDimA : Ring.DimensionLEOne (A t) := by
    refine ⟨fun {P} hP0 hP => ?_⟩
    let Q : Ideal (QuadRing k f) := Ideal.comap e.symm.toRingHom P
    have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap _
    have hQ0 : Q ≠ ⊥ := by
      intro hbot
      apply hP0
      ext x
      simp only [Ideal.mem_bot]
      constructor
      · intro hx
        have : e x ∈ Q := by change e.symm (e x) ∈ P; simpa using hx
        rw [hbot, Ideal.mem_bot] at this
        exact e.injective (by simpa using this)
      · rintro rfl
        exact P.zero_mem
    have hQ_max : Q.IsMaximal := hQ_prime.isMaximal hQ0
    have hP_eq : P = Ideal.comap e.toRingHom Q := by
      ext x; simp [Q]
    rw [hP_eq]
    exact (Ideal.isMaximal_comap_iff_of_bijective e.toRingHom e.bijective).mpr hQ_max
  letI : Algebra (A t) (QuadField k f) :=
    RingHom.toAlgebra ((algebraMap (QuadRing k f) (QuadField k f)).comp e.toRingHom)
  haveI hFracA : IsFractionRing (A t) (QuadField k f) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, hx⟩
      have hx0 : x ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hx
      have hex : e x ≠ 0 := fun h0 => hx0 (e.injective (by simpa using h0))
      exact IsLocalization.map_units (QuadField k f) ⟨e x, mem_nonZeroDivisors_iff_ne_zero.mpr hex⟩
    · intro z
      obtain ⟨⟨y, ⟨s, hs⟩⟩, hys⟩ := IsLocalization.surj (nonZeroDivisors (QuadRing k f)) z
      have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
      have hes0 : e.symm s ≠ 0 := fun h0 => hs0 (e.symm.injective (by simpa using h0))
      refine ⟨(e.symm y, ⟨e.symm s, mem_nonZeroDivisors_iff_ne_zero.mpr hes0⟩), ?_⟩
      change z * algebraMap (QuadRing k f) (QuadField k f) (e (e.symm s)) =
        algebraMap (QuadRing k f) (QuadField k f) (e (e.symm y))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hys
    · intro x y hxy
      have hxy' : algebraMap (QuadRing k f) (QuadField k f) (e x) =
          algebraMap (QuadRing k f) (QuadField k f) (e y) := hxy
      have hxyQ : e x = e y := IsFractionRing.injective (QuadRing k f) (QuadField k f) hxy'
      exact ⟨1, by simp [e.injective hxyQ]⟩
  rw [isDedekindDomain_iff (A := A t) (K := QuadField k f)]
  refine ⟨hDomA, hNoethA, hDimA, fun {z} hz => ?_⟩
  have hzQ : IsIntegral (QuadRing k f) z := by
    obtain ⟨P, hPmonic, hPeval⟩ := hz
    refine ⟨P.map e.toRingHom, hPmonic.map e.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hPeval
  obtain ⟨y, hy⟩ := QuadField.integral_mem_quadRing h_char h_inj rfl hzQ
  refine ⟨e.symm y, ?_⟩
  change algebraMap (QuadRing k f) (QuadField k f) (e (e.symm y)) = z
  rw [e.apply_symm_apply]
  exact hy

private lemma nontrivial_classGroup_of_equiv {k R : Type} [Field k] [CommRing R]
    [IsDedekindDomain R]
    {n : ℕ} (h_ge : n ≥ 3) (h_odd : Odd n) (t : (Fin n) → k) (h_inj : Function.Injective t)
    (e : R ≃+* QuadRing k (∏ m : Fin n, (Polynomial.X - Polynomial.C (t m)))) :
    Nontrivial (ClassGroup R) := by
  classical
  set f : Polynomial k := ∏ m : Fin n, (Polynomial.X - Polynomial.C (t m))
  have hf_deg : f.natDegree = n := natDegree_f t
  let i0 : Fin n := ⟨0, by omega⟩
  let g1 : QuadRing k f := ⟨Polynomial.X - Polynomial.C (t i0), 0⟩
  let g2 : QuadRing k f := ⟨0, 1⟩
  let IQ : Ideal (QuadRing k f) := Ideal.span {g1, g2}
  let IA : Ideal R := Ideal.span {e.symm g1, e.symm g2}
  have hIA_ne_bot : IA ≠ ⊥ := by
    intro hbot
    have hmem : e.symm g2 ∈ IA := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at hmem
    have hg2 : g2 = 0 := by simpa using congrArg e hmem
    have : (1 : Polynomial k) = 0 := congrArg QuadRing.b hg2
    exact one_ne_zero this
  have hIA_nz : IA ∈ nonZeroDivisors (Ideal R) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr hIA_ne_bot
  have hnot_princ : ¬ IA.IsPrincipal := by
    rintro ⟨⟨gA, hgA⟩⟩
    let g : QuadRing k f := e gA
    have hIQ_eq : IQ = Ideal.span {g} := by
      have hmap : Ideal.map e.toRingHom IA = IQ := by
        dsimp [IA, IQ]
        rw [Ideal.map_span]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe]
        constructor
        · rintro ⟨w, rfl | rfl, rfl⟩
          · exact Or.inl (e.apply_symm_apply g1)
          · exact Or.inr (e.apply_symm_apply g2)
        · rintro (rfl | rfl)
          · exact ⟨e.symm g1, Or.inl rfl, e.apply_symm_apply g1⟩
          · exact ⟨e.symm g2, Or.inr rfl, e.apply_symm_apply g2⟩
      rw [← hmap, hgA]
      change Ideal.map e.toRingHom (Ideal.span {gA}) = Ideal.span {g}
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    let ev0 : QuadRing k f →+* k :=
      { toFun := fun z => z.a.eval (t i0)
        map_one' := by simp
        map_mul' := fun x y => by
          have hf0 : f.eval (t i0) = 0 := by
            dsimp [f]
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp)
          simp [hf0]
        map_zero' := by simp
        map_add' := fun x y => by simp }
    have hIQ_ne_top : IQ ≠ ⊤ := by
      intro htop
      have h1 : (1 : QuadRing k f) ∈ IQ := htop ▸ Submodule.mem_top
      have hev_zero : ∀ z ∈ IQ, ev0 z = 0 := by
        intro z hz
        refine Submodule.span_induction (p := fun w _ => ev0 w = 0) ?_ ?_ ?_ ?_ hz
        · rintro w (rfl | rfl) <;> simp [ev0, g1, g2]
        · simp
        · intro u v _ _ hu hv; simp [hu, hv]
        · intro r u _ hu; simp [hu]
      have h10 : (1 : k) = 0 := by simpa [ev0] using hev_zero 1 h1
      exact one_ne_zero h10
    have hg_not_unit : ¬ IsUnit g := by
      intro hu
      apply hIQ_ne_top
      rw [hIQ_eq, Ideal.span_singleton_eq_top]
      exact hu
    have hgnorm_not_unit : ¬ IsUnit g.norm := by
      intro hu
      apply hg_not_unit
      obtain ⟨u, hu⟩ := hu
      have hinv : (⟨(↑u⁻¹ : Polynomial k), 0⟩ : QuadRing k f) * g.conj * g = 1 := by
        rw [mul_assoc, mul_comm g.conj g, QuadRing.mul_conj]
        apply QuadRing.ext <;> simp [← hu]
      exact isUnit_of_mul_eq_one_right _ _ hinv
    have hg_dvd_g1 : g ∣ g1 := by
      have : g1 ∈ Ideal.span {g} := by rw [← hIQ_eq]; exact Ideal.subset_span (by simp)
      exact Ideal.mem_span_singleton.mp this
    have hg_dvd_g2 : g ∣ g2 := by
      have : g2 ∈ Ideal.span {g} := by rw [← hIQ_eq]; exact Ideal.subset_span (by simp)
      exact Ideal.mem_span_singleton.mp this
    have hgnorm_dvd_lin2 : g.norm ∣ (Polynomial.X - Polynomial.C (t i0)) ^ 2 := by
      obtain ⟨q, hq⟩ := hg_dvd_g1
      refine ⟨q.norm, ?_⟩
      have := congrArg QuadRing.norm hq
      rw [QuadRing.norm_mul] at this
      simpa [QuadRing.norm, g1] using this
    have hgnorm_dvd_f : g.norm ∣ f := by
      obtain ⟨q, hq⟩ := hg_dvd_g2
      refine ⟨-q.norm, ?_⟩
      have := congrArg QuadRing.norm hq
      rw [QuadRing.norm_mul] at this
      have hnf : g2.norm = -f := by simp [QuadRing.norm, g2]
      rw [hnf] at this
      linear_combination -this
    let fRest : Polynomial k := ∏ m ∈ Finset.univ.erase i0, (Polynomial.X - Polynomial.C (t m))
    have hf_split : f = (Polynomial.X - Polynomial.C (t i0)) * fRest := by
      dsimp [f, fRest]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hfRest_eval : fRest.eval (t i0) ≠ 0 := by
      dsimp [fRest]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun m hm => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hm (h_inj h).symm)
    have hmod : (Polynomial.X - Polynomial.C (t i0)) ∣ (fRest - Polynomial.C (fRest.eval (t i0))) := by
      rw [Polynomial.dvd_iff_isRoot]
      simp [Polynomial.IsRoot]
    obtain ⟨q0, hq0⟩ := hmod
    have hlin_comb : Polynomial.X - Polynomial.C (t i0) =
        Polynomial.C (fRest.eval (t i0))⁻¹ * (f - q0 * (Polynomial.X - Polynomial.C (t i0)) ^ 2) := by
      have h1 : fRest = (Polynomial.X - Polynomial.C (t i0)) * q0 + Polynomial.C (fRest.eval (t i0)) := by
        linear_combination hq0
      have h2 : f - q0 * (Polynomial.X - Polynomial.C (t i0)) ^ 2 =
          Polynomial.C (fRest.eval (t i0)) * (Polynomial.X - Polynomial.C (t i0)) := by
        linear_combination hf_split + (Polynomial.X - Polynomial.C (t i0)) * h1
      rw [h2, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hfRest_eval, Polynomial.C_1, one_mul]
    have hgnorm_dvd_lin : g.norm ∣ (Polynomial.X - Polynomial.C (t i0)) := by
      rw [hlin_comb]
      exact dvd_mul_of_dvd_right (dvd_sub hgnorm_dvd_f (dvd_mul_of_dvd_right hgnorm_dvd_lin2 q0)) _
    have hgnorm_ne : g.norm ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hgnorm_dvd_lin
      exact Polynomial.X_sub_C_ne_zero (t i0) hgnorm_dvd_lin
    have hgnorm_deg_le : g.norm.natDegree ≤ 1 := by
      have hle := Polynomial.natDegree_le_of_dvd hgnorm_dvd_lin (Polynomial.X_sub_C_ne_zero (t i0))
      simpa [Polynomial.natDegree_X_sub_C] using hle
    have hgnorm_deg_ne0 : g.norm.natDegree ≠ 0 := by
      intro h0
      apply hgnorm_not_unit
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      have hc0 : g.norm.coeff 0 ≠ 0 := by
        intro hc
        apply hgnorm_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
    have hgnorm_deg : g.norm.natDegree = 1 := by omega
    by_cases hgb : g.b = 0
    · have hnorm_a : g.norm = g.a ^ 2 := by simp [QuadRing.norm, hgb]
      rw [hnorm_a, Polynomial.natDegree_pow] at hgnorm_deg
      omega
    · have hf0 : f ≠ 0 := by
        intro hf
        rw [hf, Polynomial.natDegree_zero] at hf_deg
        omega
      have hbf_ne : g.b ^ 2 * f ≠ 0 := mul_ne_zero (pow_ne_zero 2 hgb) hf0
      have hbf_deg : (g.b ^ 2 * f).natDegree = 2 * g.b.natDegree + n := by
        rw [Polynomial.natDegree_mul (pow_ne_zero 2 hgb) hf0, Polynomial.natDegree_pow, hf_deg]
      have ha2_deg : (g.a ^ 2).natDegree = 2 * g.a.natDegree := Polynomial.natDegree_pow g.a 2
      have hne_deg : (g.a ^ 2).natDegree ≠ (g.b ^ 2 * f).natDegree := by
        rw [ha2_deg, hbf_deg]
        rcases h_odd with ⟨m, rfl⟩
        omega
      have hsub_deg : (g.a ^ 2 - g.b ^ 2 * f).natDegree =
          max (g.a ^ 2).natDegree (g.b ^ 2 * f).natDegree := by
        rw [sub_eq_add_neg]
        have hneg_deg : (-(g.b ^ 2 * f)).natDegree = (g.b ^ 2 * f).natDegree :=
          Polynomial.natDegree_neg _
        rcases lt_or_gt_of_ne hne_deg with hlt | hgt
        · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rwa [hneg_deg]), hneg_deg,
            max_eq_right (le_of_lt hlt)]
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [hneg_deg]),
            max_eq_left (le_of_lt hgt)]
      change (g.a ^ 2 - g.b ^ 2 * f).natDegree = 1 at hgnorm_deg
      rw [hsub_deg, hbf_deg] at hgnorm_deg
      have hge3 : 3 ≤ max (g.a ^ 2).natDegree (2 * g.b.natDegree + n) := by omega
      omega
  have hmk_ne : ClassGroup.mk0 ⟨IA, hIA_nz⟩ ≠ 1 := by
    intro h1
    exact hnot_princ ((ClassGroup.mk0_eq_one_iff hIA_nz).mp h1)
  exact ⟨⟨ClassGroup.mk0 ⟨IA, hIA_nz⟩, 1, hmk_ne⟩⟩

end QuadDedekind

/--
Show that the ring \(A = k[x,y]/(y^{2} - f(x))\) is a Dedekind domain and the class group of the ring \(A\) is not trivial,
where \(k\) is a field of characteristic not 2, \(f(x) = (x - t_{1})\ldots(x - t_{n})\)
with \(t_{1},\ldots,t_{n} \in k\) distinct and \(n \geq 3\) is an odd integer.-/
theorem isEmpty_isomorphism_UFD_of_quotient (k : Type) [Field k] (h_char : ¬ CharP k 2)
    (n : ℕ) (h_ge : n ≥ 3) (h_odd : Odd n) (t : (Fin n) → k) (h_inj : Function.Injective t) :
    ∃ _ : IsDedekindDomain (A t), Nontrivial (ClassGroup (A t)) := by
  haveI hDed : IsDedekindDomain (A t) := isDedekindDomain_A h_char h_odd t h_inj
  exact ⟨hDed, nontrivial_classGroup_of_equiv h_ge h_odd t h_inj (equivQuadRing t)⟩
