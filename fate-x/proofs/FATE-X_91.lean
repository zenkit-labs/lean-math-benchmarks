import Mathlib

open CategoryTheory MvPolynomial

/-- The Picard group of a commutative ring R consists of the invertible R-modules,
  up to isomorphism. -/
abbrev CommRing.Pic (R : Type) [CommRing R] : Type 1 := (Skeleton <| ModuleCat.{0} R)ˣ

section FATE_X_91_Helpers

noncomputable section

open scoped TensorProduct

/-! ### Part 1: Transport of `CommRing.Pic` along a `RingEquiv` -/

private structure RestrictCarrier {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (M : Type) where
  val : M

private instance {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (M : Type) [AddCommGroup M] : AddCommGroup (RestrictCarrier e M) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := congrArg RestrictCarrier.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg RestrictCarrier.mk (zero_add a.val)
  add_zero a := congrArg RestrictCarrier.mk (add_zero a.val)
  nsmul_zero a := congrArg RestrictCarrier.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg RestrictCarrier.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg RestrictCarrier.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg RestrictCarrier.mk (by simp [add_smul, one_smul])
  zsmul_neg' n a := congrArg RestrictCarrier.mk (by
    change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := congrArg RestrictCarrier.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg RestrictCarrier.mk (sub_eq_add_neg a.val b.val)
  add_comm a b := congrArg RestrictCarrier.mk (add_comm a.val b.val)

private instance {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (M : Type) [AddCommGroup M] [Module R M] : Module S (RestrictCarrier e M) where
  smul s a := ⟨e.symm s • a.val⟩
  one_smul a := congrArg RestrictCarrier.mk (by
    change e.symm 1 • a.val = a.val
    rw [map_one, one_smul])
  mul_smul s₁ s₂ a := congrArg RestrictCarrier.mk (by
    change e.symm (s₁ * s₂) • a.val = e.symm s₁ • e.symm s₂ • a.val
    rw [map_mul, mul_smul])
  smul_zero s := congrArg RestrictCarrier.mk (smul_zero _)
  smul_add s a b := congrArg RestrictCarrier.mk (smul_add _ _ _)
  add_smul s₁ s₂ a := congrArg RestrictCarrier.mk (by
    change e.symm (s₁ + s₂) • a.val = e.symm s₁ • a.val + e.symm s₂ • a.val
    rw [map_add, add_smul])
  zero_smul a := congrArg RestrictCarrier.mk (by
    change e.symm 0 • a.val = 0
    rw [map_zero, zero_smul])

private def restrictMod {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (M : ModuleCat.{0} R) : ModuleCat.{0} S :=
  ModuleCat.of S (RestrictCarrier e M)

private def restrictIsoOfIso {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    {M N : ModuleCat.{0} R} (h : M ≅ N) : restrictMod e M ≅ restrictMod e N :=
  LinearEquiv.toModuleIso
    { toFun := fun a => ⟨h.hom.hom a.val⟩
      invFun := fun b => ⟨h.inv.hom b.val⟩
      left_inv := fun a => congrArg RestrictCarrier.mk (by
        have := congrArg (fun f : M ⟶ M => f.hom a.val) h.hom_inv_id
        simpa using this)
      right_inv := fun b => congrArg RestrictCarrier.mk (by
        have := congrArg (fun f : N ⟶ N => f.hom b.val) h.inv_hom_id
        simpa using this)
      map_add' := fun a b => congrArg RestrictCarrier.mk (map_add h.hom.hom _ _)
      map_smul' := fun s a => congrArg RestrictCarrier.mk (map_smul h.hom.hom (e.symm s) a.val) }

private def restrictTensorIso {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (M N : ModuleCat.{0} R) :
    restrictMod e (MonoidalCategory.tensorObj M N) ≅
      MonoidalCategory.tensorObj (restrictMod e M) (restrictMod e N) := by
  let toBilin : M →ₗ[R] N →ₗ[R]
      RestrictCarrier e.symm (RestrictCarrier e M ⊗[S] RestrictCarrier e N) :=
    { toFun := fun m =>
        { toFun := fun n => ⟨(⟨m⟩ : RestrictCarrier e M) ⊗ₜ[S] (⟨n⟩ : RestrictCarrier e N)⟩
          map_add' := fun n₁ n₂ => congrArg RestrictCarrier.mk (by
            change (⟨m⟩ : RestrictCarrier e M) ⊗ₜ[S] ((⟨n₁⟩ : RestrictCarrier e N) + ⟨n₂⟩) = _
            rw [TensorProduct.tmul_add])
          map_smul' := fun r n => congrArg RestrictCarrier.mk (by
            have h1 : (⟨r • n⟩ : RestrictCarrier e N) = e r • (⟨n⟩ : RestrictCarrier e N) := by
              change (⟨r • n⟩ : RestrictCarrier e N) = ⟨e.symm (e r) • n⟩
              rw [e.symm_apply_apply]
            change (⟨m⟩ : RestrictCarrier e M) ⊗ₜ[S] (⟨r • n⟩ : RestrictCarrier e N) =
              e r • ((⟨m⟩ : RestrictCarrier e M) ⊗ₜ[S] (⟨n⟩ : RestrictCarrier e N))
            rw [h1, TensorProduct.tmul_smul]) }
      map_add' := fun m₁ m₂ => by
        ext n
        exact congrArg RestrictCarrier.mk (by
          change ((⟨m₁⟩ : RestrictCarrier e M) + ⟨m₂⟩) ⊗ₜ[S] (⟨n⟩ : RestrictCarrier e N) = _
          rw [TensorProduct.add_tmul]; rfl)
      map_smul' := fun r m => by
        ext n
        exact congrArg RestrictCarrier.mk (by
          have h1 : (⟨r • m⟩ : RestrictCarrier e M) = e r • (⟨m⟩ : RestrictCarrier e M) := by
            change (⟨r • m⟩ : RestrictCarrier e M) = ⟨e.symm (e r) • m⟩
            rw [e.symm_apply_apply]
          change (⟨r • m⟩ : RestrictCarrier e M) ⊗ₜ[S] (⟨n⟩ : RestrictCarrier e N) =
            e r • ((⟨m⟩ : RestrictCarrier e M) ⊗ₜ[S] (⟨n⟩ : RestrictCarrier e N))
          rw [h1, TensorProduct.smul_tmul']) }
  let toLinR : M ⊗[R] N →ₗ[R]
      RestrictCarrier e.symm (RestrictCarrier e M ⊗[S] RestrictCarrier e N) :=
    TensorProduct.lift toBilin
  let toFun : RestrictCarrier e (M ⊗[R] N) →ₗ[S] RestrictCarrier e M ⊗[S] RestrictCarrier e N :=
    { toFun := fun x => (toLinR x.val).val
      map_add' := fun x y => congrArg RestrictCarrier.val (map_add toLinR x.val y.val)
      map_smul' := fun s x => by
        change (toLinR (e.symm s • x.val)).val = s • (toLinR x.val).val
        rw [map_smul]
        change e (e.symm s) • (toLinR x.val).val = s • (toLinR x.val).val
        rw [e.apply_symm_apply] }
  let invBilin : RestrictCarrier e M →ₗ[S] RestrictCarrier e N →ₗ[S] RestrictCarrier e (M ⊗[R] N) :=
    { toFun := fun m =>
        { toFun := fun n => ⟨m.val ⊗ₜ[R] n.val⟩
          map_add' := fun n₁ n₂ => congrArg RestrictCarrier.mk (TensorProduct.tmul_add _ _ _)
          map_smul' := fun s n => congrArg RestrictCarrier.mk (TensorProduct.tmul_smul _ _ _) }
      map_add' := fun m₁ m₂ => by
        ext n; exact congrArg RestrictCarrier.mk (TensorProduct.add_tmul _ _ _)
      map_smul' := fun s m => by
        ext n; exact congrArg RestrictCarrier.mk (TensorProduct.smul_tmul' _ _ _) }
  let invFun : RestrictCarrier e M ⊗[S] RestrictCarrier e N →ₗ[S] RestrictCarrier e (M ⊗[R] N) :=
    TensorProduct.lift invBilin
  refine LinearEquiv.toModuleIso (LinearEquiv.ofLinear toFun invFun ?_ ?_)
  · apply TensorProduct.ext'
    intro m n
    rfl
  · ext ⟨x⟩
    induction x using TensorProduct.induction_on with
    | zero =>
      change invFun (toFun (0 : RestrictCarrier e (M ⊗[R] N))) = 0
      simp
    | tmul m n => rfl
    | add a b ha hb =>
      have hadd : (⟨a + b⟩ : RestrictCarrier e (M ⊗[R] N)) = ⟨a⟩ + ⟨b⟩ := rfl
      rw [hadd, map_add, map_add, ha, hb]

private def restrictSelfIso {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (M : ModuleCat.{0} R) : restrictMod e.symm (restrictMod e M) ≅ M :=
  LinearEquiv.toModuleIso
    { toFun := fun a => a.val.val
      invFun := fun m => ⟨⟨m⟩⟩
      left_inv := fun ⟨⟨_⟩⟩ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r a => by
        change e.symm (e r) • a.val.val = r • a.val.val
        rw [e.symm_apply_apply] }

private def skeletonMulEquivOfRingEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Skeleton (ModuleCat.{0} R) ≃* Skeleton (ModuleCat.{0} S) where
  toFun := Quotient.lift (fun M => CategoryTheory.toSkeleton (restrictMod e M))
    (fun _ _ ⟨h⟩ => Quotient.sound ⟨restrictIsoOfIso e h⟩)
  invFun := Quotient.lift (fun N => CategoryTheory.toSkeleton (restrictMod e.symm N))
    (fun _ _ ⟨h⟩ => Quotient.sound ⟨restrictIsoOfIso e.symm h⟩)
  left_inv := fun x => Quotient.inductionOn x fun M => Quotient.sound ⟨restrictSelfIso e M⟩
  right_inv := fun y => Quotient.inductionOn y fun N => Quotient.sound ⟨restrictSelfIso e.symm N⟩
  map_mul' := fun x y => Quotient.inductionOn₂ x y fun M N => by
    dsimp only
    have hmul : CategoryTheory.toSkeleton M * CategoryTheory.toSkeleton N =
        CategoryTheory.toSkeleton (MonoidalCategory.tensorObj M N) :=
      (Skeleton.toSkeleton_tensorObj M N).symm
    change Quotient.lift (fun M => CategoryTheory.toSkeleton (restrictMod e M)) _
      (CategoryTheory.toSkeleton M * CategoryTheory.toSkeleton N) =
      CategoryTheory.toSkeleton (restrictMod e M) * CategoryTheory.toSkeleton (restrictMod e N)
    rw [hmul]
    change CategoryTheory.toSkeleton (restrictMod e (MonoidalCategory.tensorObj M N)) = _
    rw [← Skeleton.toSkeleton_tensorObj]
    exact Quotient.sound ⟨restrictTensorIso e M N⟩

private def picEquivOfRingEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    CommRing.Pic R ≃* CommRing.Pic S :=
  Units.mapEquiv (skeletonMulEquivOfRingEquiv e)

/-! ### Part 2: Identification of `k[x, y] / (xy(x + y - 1))` with `TriRing k` -/

private structure TriRing (k : Type) [Field k] where
  val : Polynomial k × Polynomial k × Polynomial k
  h12 : val.1.eval 0 = val.2.1.eval 0
  h13 : val.1.eval 1 = val.2.2.eval 0
  h23 : val.2.1.eval 1 = val.2.2.eval 1

private lemma TriRing.ext {k : Type} [Field k] {a b : TriRing k} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private instance {k : Type} [Field k] : CommRing (TriRing k) where
  add a b := ⟨a.val + b.val,
    by change (a.val.1 + b.val.1).eval 0 = (a.val.2.1 + b.val.2.1).eval 0; simp [a.h12, b.h12],
    by change (a.val.1 + b.val.1).eval 1 = (a.val.2.2 + b.val.2.2).eval 0; simp [a.h13, b.h13],
    by change (a.val.2.1 + b.val.2.1).eval 1 = (a.val.2.2 + b.val.2.2).eval 1; simp [a.h23, b.h23]⟩
  zero := ⟨0, by simp, by simp, by simp⟩
  neg a := ⟨-a.val,
    by change (-a.val.1).eval 0 = (-a.val.2.1).eval 0; simp [a.h12],
    by change (-a.val.1).eval 1 = (-a.val.2.2).eval 0; simp [a.h13],
    by change (-a.val.2.1).eval 1 = (-a.val.2.2).eval 1; simp [a.h23]⟩
  sub a b := ⟨a.val - b.val,
    by change (a.val.1 - b.val.1).eval 0 = (a.val.2.1 - b.val.2.1).eval 0; simp [a.h12, b.h12],
    by change (a.val.1 - b.val.1).eval 1 = (a.val.2.2 - b.val.2.2).eval 0; simp [a.h13, b.h13],
    by change (a.val.2.1 - b.val.2.1).eval 1 = (a.val.2.2 - b.val.2.2).eval 1; simp [a.h23, b.h23]⟩
  mul a b := ⟨a.val * b.val,
    by change (a.val.1 * b.val.1).eval 0 = (a.val.2.1 * b.val.2.1).eval 0; simp [a.h12, b.h12],
    by change (a.val.1 * b.val.1).eval 1 = (a.val.2.2 * b.val.2.2).eval 0; simp [a.h13, b.h13],
    by change (a.val.2.1 * b.val.2.1).eval 1 = (a.val.2.2 * b.val.2.2).eval 1; simp [a.h23, b.h23]⟩
  one := ⟨1, by simp, by simp, by simp⟩
  nsmul n a := ⟨n • a.val,
    by change (n • a.val.1).eval 0 = (n • a.val.2.1).eval 0; simp [a.h12],
    by change (n • a.val.1).eval 1 = (n • a.val.2.2).eval 0; simp [a.h13],
    by change (n • a.val.2.1).eval 1 = (n • a.val.2.2).eval 1; simp [a.h23]⟩
  zsmul z a := ⟨z • a.val,
    by change (z • a.val.1).eval 0 = (z • a.val.2.1).eval 0; simp [a.h12],
    by change (z • a.val.1).eval 1 = (z • a.val.2.2).eval 0; simp [a.h13],
    by change (z • a.val.2.1).eval 1 = (z • a.val.2.2).eval 1; simp [a.h23]⟩
  npow n a := ⟨a.val ^ n,
    by change (a.val.1 ^ n).eval 0 = (a.val.2.1 ^ n).eval 0; simp [a.h12],
    by change (a.val.1 ^ n).eval 1 = (a.val.2.2 ^ n).eval 0; simp [a.h13],
    by change (a.val.2.1 ^ n).eval 1 = (a.val.2.2 ^ n).eval 1; simp [a.h23]⟩
  natCast n := ⟨((n : Polynomial k), (n : Polynomial k), (n : Polynomial k)),
    by simp, by simp, by simp⟩
  intCast z := ⟨((z : Polynomial k), (z : Polynomial k), (z : Polynomial k)),
    by simp, by simp, by simp⟩
  add_assoc a b c := TriRing.ext (add_assoc _ _ _)
  zero_add a := TriRing.ext (zero_add _)
  add_zero a := TriRing.ext (add_zero _)
  nsmul_zero a := TriRing.ext (zero_nsmul _)
  nsmul_succ n a := TriRing.ext (succ_nsmul _ _)
  zsmul_zero' a := TriRing.ext (zero_zsmul _)
  zsmul_succ' n a := TriRing.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    push_cast; rw [add_smul, one_smul])
  zsmul_neg' n a := TriRing.ext (by
    change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := TriRing.ext (neg_add_cancel _)
  sub_eq_add_neg a b := TriRing.ext (sub_eq_add_neg _ _)
  add_comm a b := TriRing.ext (add_comm _ _)
  left_distrib a b c := TriRing.ext (left_distrib _ _ _)
  right_distrib a b c := TriRing.ext (right_distrib _ _ _)
  zero_mul a := TriRing.ext (zero_mul _)
  mul_zero a := TriRing.ext (mul_zero _)
  mul_assoc a b c := TriRing.ext (mul_assoc _ _ _)
  one_mul a := TriRing.ext (one_mul _)
  mul_one a := TriRing.ext (mul_one _)
  npow_zero a := TriRing.ext (pow_zero _)
  npow_succ n a := TriRing.ext (pow_succ _ _)
  natCast_zero := TriRing.ext (by simp; rfl)
  natCast_succ n := TriRing.ext (by
    refine Prod.ext (Nat.cast_succ n) (Prod.ext (Nat.cast_succ n) (Nat.cast_succ n)))
  intCast_ofNat n := TriRing.ext (by
    refine Prod.ext (Int.cast_natCast n) (Prod.ext (Int.cast_natCast n) (Int.cast_natCast n)))
  intCast_negSucc n := TriRing.ext (by
    refine Prod.ext (Int.cast_negSucc n) (Prod.ext (Int.cast_negSucc n) (Int.cast_negSucc n)))
  mul_comm a b := TriRing.ext (mul_comm _ _)

private def triEval1 (k : Type) [Field k] : MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then 0 else Polynomial.X)

private def triEval2 (k : Type) [Field k] : MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 0)

private def triEval3 (k : Type) [Field k] : MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 1 - Polynomial.X)

private lemma triEval_glues {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) :
    (triEval1 k p).eval 0 = (triEval2 k p).eval 0 ∧
    (triEval1 k p).eval 1 = (triEval3 k p).eval 0 ∧
    (triEval2 k p).eval 1 = (triEval3 k p).eval 1 := by
  have h1 : (Polynomial.evalRingHom 0).comp (triEval1 k) =
      (Polynomial.evalRingHom 0).comp (triEval2 k) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [triEval1, triEval2]
    · intro i; fin_cases i <;> simp [triEval1, triEval2]
  have h2 : (Polynomial.evalRingHom 1).comp (triEval1 k) =
      (Polynomial.evalRingHom 0).comp (triEval3 k) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [triEval1, triEval3]
    · intro i; fin_cases i <;> simp [triEval1, triEval3]
  have h3 : (Polynomial.evalRingHom 1).comp (triEval2 k) =
      (Polynomial.evalRingHom 1).comp (triEval3 k) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [triEval2, triEval3]
    · intro i; fin_cases i <;> simp [triEval2, triEval3]
  exact ⟨RingHom.congr_fun h1 p, RingHom.congr_fun h2 p, RingHom.congr_fun h3 p⟩

private def triMap (k : Type) [Field k] : MvPolynomial (Fin 2) k →+* TriRing k where
  toFun p := ⟨(triEval1 k p, triEval2 k p, triEval3 k p),
    (triEval_glues p).1, (triEval_glues p).2.1, (triEval_glues p).2.2⟩
  map_one' := TriRing.ext (by
    refine Prod.ext (map_one _) (Prod.ext (map_one _) (map_one _)))
  map_mul' p q := TriRing.ext (by
    refine Prod.ext (map_mul _ _ _) (Prod.ext (map_mul _ _ _) (map_mul _ _ _)))
  map_zero' := TriRing.ext (by
    refine Prod.ext (map_zero _) (Prod.ext (map_zero _) (map_zero _)))
  map_add' p q := TriRing.ext (by
    refine Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (map_add _ _ _)))

private lemma poly_dvd_X_mul_X_sub_one {k : Type} [Field k] (f : Polynomial k)
    (h0 : f.eval 0 = 0) (h1 : f.eval 1 = 0) :
    ∃ g : Polynomial k, f = Polynomial.X * (Polynomial.X - 1) * g := by
  have hd0 : Polynomial.X ∣ f := by
    have h := (Polynomial.dvd_iff_isRoot (p := f) (a := 0)).mpr h0
    simpa using h
  rcases hd0 with ⟨q, rfl⟩
  have hq1 : q.eval 1 = 0 := by simpa using h1
  have hd1 : (Polynomial.X - 1) ∣ q := by
    have h := (Polynomial.dvd_iff_isRoot (p := q) (a := 1)).mpr hq1
    simpa using h
  rcases hd1 with ⟨g, rfl⟩
  exact ⟨g, by ring⟩

private lemma triMap_surjective (k : Type) [Field k] : Function.Surjective (triMap k) := by
  rintro ⟨⟨f₁, f₂, f₃⟩, hf12, hf13, hf23⟩
  let c0 := f₁.eval 0
  let c1 := f₂.eval 1
  let c2 := f₁.eval 1
  let L : MvPolynomial (Fin 2) k :=
    MvPolynomial.C c0 + MvPolynomial.C (c1 - c0) * MvPolynomial.X 0 +
      MvPolynomial.C (c2 - c0) * MvPolynomial.X 1
  have hL1 : triEval1 k L = Polynomial.C c0 + Polynomial.C (c2 - c0) * Polynomial.X := by
    simp [L, triEval1]
  have hL2 : triEval2 k L = Polynomial.C c0 + Polynomial.C (c1 - c0) * Polynomial.X := by
    simp [L, triEval2]
  have hL3 : triEval3 k L = Polynomial.C c0 + Polynomial.C (c1 - c0) * Polynomial.X +
      Polynomial.C (c2 - c0) * (1 - Polynomial.X) := by
    simp [L, triEval3]
  obtain ⟨g₁, hg₁⟩ := poly_dvd_X_mul_X_sub_one (f₁ - triEval1 k L)
    (by simp [hL1, c0]) (by simp [hL1, c0, c2])
  obtain ⟨g₂, hg₂⟩ := poly_dvd_X_mul_X_sub_one (f₂ - triEval2 k L)
    (by simp [hL2, c0, hf12]) (by simp [hL2, c0, c1])
  obtain ⟨g₃, hg₃⟩ := poly_dvd_X_mul_X_sub_one (f₃ - triEval3 k L)
    (by simp [hL3, c0, c2, hf13]) (by simp [hL3, c0, c1, hf23])
  let liftX0 : Polynomial k →+* MvPolynomial (Fin 2) k :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  let liftX1 : Polynomial k →+* MvPolynomial (Fin 2) k :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)
  have h1_liftX1 : ∀ g : Polynomial k, triEval1 k (liftX1 g) = g := by
    intro g; induction g using Polynomial.induction_on' with
    | h_add a b ha hb => simp [ha, hb]
    | h_monomial n a =>
      change triEval1 k (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) (Polynomial.monomial n a)) = _
      rw [Polynomial.eval₂_monomial, map_mul, map_pow]
      simp [triEval1, Polynomial.C_mul_X_pow_eq_monomial]
  have h2_liftX0 : ∀ g : Polynomial k, triEval2 k (liftX0 g) = g := by
    intro g; induction g using Polynomial.induction_on' with
    | h_add a b ha hb => simp [ha, hb]
    | h_monomial n a =>
      change triEval2 k (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) (Polynomial.monomial n a)) = _
      rw [Polynomial.eval₂_monomial, map_mul, map_pow]
      simp [triEval2, Polynomial.C_mul_X_pow_eq_monomial]
  have h3_liftX0 : ∀ g : Polynomial k, triEval3 k (liftX0 g) = g := by
    intro g; induction g using Polynomial.induction_on' with
    | h_add a b ha hb => simp [ha, hb]
    | h_monomial n a =>
      change triEval3 k (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) (Polynomial.monomial n a)) = _
      rw [Polynomial.eval₂_monomial, map_mul, map_pow]
      simp [triEval3, Polynomial.C_mul_X_pow_eq_monomial]
  let p₁ : MvPolynomial (Fin 2) k := MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * liftX1 g₁
  let p₂ : MvPolynomial (Fin 2) k := MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * liftX0 g₂
  let p₃ : MvPolynomial (Fin 2) k := -(MvPolynomial.X 0 * MvPolynomial.X 1 * liftX0 g₃)
  refine ⟨L + p₁ + p₂ + p₃, ?_⟩
  apply TriRing.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change triEval1 k (L + p₁ + p₂ + p₃) = f₁
    have hp1 : triEval1 k p₁ = Polynomial.X * (Polynomial.X - 1) * g₁ := by
      simp only [p₁, map_mul, map_sub, map_add, map_one, h1_liftX1]
      simp [triEval1]
    have hp2 : triEval1 k p₂ = 0 := by simp [p₂, triEval1]
    have hp3 : triEval1 k p₃ = 0 := by simp [p₃, triEval1]
    rw [map_add, map_add, map_add, hp1, hp2, hp3, ← hg₁]; ring
  · change triEval2 k (L + p₁ + p₂ + p₃) = f₂
    have hp1 : triEval2 k p₁ = 0 := by simp [p₁, triEval2]
    have hp2 : triEval2 k p₂ = Polynomial.X * (Polynomial.X - 1) * g₂ := by
      simp only [p₂, map_mul, map_sub, map_add, map_one, h2_liftX0]
      simp [triEval2]
    have hp3 : triEval2 k p₃ = 0 := by simp [p₃, triEval2]
    rw [map_add, map_add, map_add, hp1, hp2, hp3, ← hg₂]; ring
  · change triEval3 k (L + p₁ + p₂ + p₃) = f₃
    have hp1 : triEval3 k p₁ = 0 := by simp [p₁, triEval3]
    have hp2 : triEval3 k p₂ = 0 := by simp [p₂, triEval3]
    have hp3 : triEval3 k p₃ = Polynomial.X * (Polynomial.X - 1) * g₃ := by
      simp only [p₃, map_neg, map_mul, h3_liftX0]
      simp [triEval3]; ring
    rw [map_add, map_add, map_add, hp1, hp2, hp3, ← hg₃]; ring

private lemma triMap_ker (k : Type) [Field k] :
    RingHom.ker (triMap k) =
      Ideal.span ({(MvPolynomial.X 0) * (MvPolynomial.X 1) * (MvPolynomial.X 0 + MvPolynomial.X 1 - 1)} :
        Set (MvPolynomial (Fin 2) k)) := by
  let gen : MvPolynomial (Fin 2) k :=
    MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1 - 1)
  have hgen : gen ∈ RingHom.ker (triMap k) := by
    rw [RingHom.mem_ker]
    apply TriRing.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change triEval1 k gen = 0; simp [gen, triEval1]
    · change triEval2 k gen = 0; simp [gen, triEval2]
    · change triEval3 k gen = 0; simp [gen, triEval3]
  -- Equivalence `e0 : MvPolynomial (Fin 2) k ≃+* (Polynomial k)[X]` with `X 0 ↦ X`, `X 1 ↦ C X`
  let e0_to : MvPolynomial (Fin 2) k →+* Polynomial (Polynomial k) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun i => if i = 0 then Polynomial.X else Polynomial.C Polynomial.X)
  let e0_inv : Polynomial (Polynomial k) →+* MvPolynomial (Fin 2) k :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 0)
  let e0 : MvPolynomial (Fin 2) k ≃+* Polynomial (Polynomial k) :=
    RingEquiv.ofHomInv e0_to e0_inv
      (by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [e0_to, e0_inv]
        · intro i; fin_cases i <;> simp [e0_to, e0_inv])
      (by
        apply Polynomial.ringHom_ext'
        · apply Polynomial.ringHom_ext'
          · ext c; simp [e0_to, e0_inv]
          · simp [e0_to, e0_inv]
        · simp [e0_to, e0_inv])
  -- Equivalence `e1 : MvPolynomial (Fin 2) k ≃+* (Polynomial k)[X]` with `X 1 ↦ X`, `X 0 ↦ C X`
  let e1_to : MvPolynomial (Fin 2) k →+* Polynomial (Polynomial k) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun i => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)
  let e1_inv : Polynomial (Polynomial k) →+* MvPolynomial (Fin 2) k :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)
  let e1 : MvPolynomial (Fin 2) k ≃+* Polynomial (Polynomial k) :=
    RingEquiv.ofHomInv e1_to e1_inv
      (by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [e1_to, e1_inv]
        · intro i; fin_cases i <;> simp [e1_to, e1_inv])
      (by
        apply Polynomial.ringHom_ext'
        · apply Polynomial.ringHom_ext'
          · ext c; simp [e1_to, e1_inv]
          · simp [e1_to, e1_inv]
        · simp [e1_to, e1_inv])
  have hev1 : ∀ p, (e0 p).eval 0 = triEval1 k p := by
    have : (Polynomial.evalRingHom 0).comp e0_to = triEval1 k := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [e0_to, triEval1]
      · intro i; fin_cases i <;> simp [e0_to, triEval1]
    exact fun p => RingHom.congr_fun this p
  have hev2 : ∀ p, (e1 p).eval 0 = triEval2 k p := by
    have : (Polynomial.evalRingHom 0).comp e1_to = triEval2 k := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [e1_to, triEval2]
      · intro i; fin_cases i <;> simp [e1_to, triEval2]
    exact fun p => RingHom.congr_fun this p
  have hev3 : ∀ p, (e1 p).eval (1 - Polynomial.X) = triEval3 k p := by
    have : (Polynomial.evalRingHom (1 - Polynomial.X)).comp e1_to = triEval3 k := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [e1_to, triEval3]
      · intro i; fin_cases i <;> simp [e1_to, triEval3]
    exact fun p => RingHom.congr_fun this p
  apply le_antisymm
  · intro p hp
    rw [Ideal.mem_span_singleton]
    have h1 : triEval1 k p = 0 := congrArg (fun x : TriRing k => x.val.1) hp
    have h2 : triEval2 k p = 0 := congrArg (fun x : TriRing k => x.val.2.1) hp
    have h3 : triEval3 k p = 0 := congrArg (fun x : TriRing k => x.val.2.2) hp
    have hd1 : Polynomial.X ∣ e0 p := by
      have h := (Polynomial.dvd_iff_isRoot (p := e0 p) (a := 0)).mpr (by rw [Polynomial.IsRoot, hev1, h1])
      simpa using h
    rcases hd1 with ⟨q0, hq0⟩
    have hpq : p = MvPolynomial.X 0 * e0.symm q0 := by
      apply e0.injective
      rw [hq0, map_mul, e0.apply_symm_apply]
      simp [e0, e0_to]
    set q := e0.symm q0
    have hq2 : triEval2 k q = 0 := by
      rw [hpq, map_mul] at h2
      have hXne : triEval2 k (MvPolynomial.X 0) ≠ 0 := by simp [triEval2, Polynomial.X_ne_zero]
      exact (mul_eq_zero.mp h2).resolve_left hXne
    have hd2 : Polynomial.X ∣ e1 q := by
      have h := (Polynomial.dvd_iff_isRoot (p := e1 q) (a := 0)).mpr (by rw [Polynomial.IsRoot, hev2, hq2])
      simpa using h
    rcases hd2 with ⟨r1, hr1⟩
    have hqr : q = MvPolynomial.X 1 * e1.symm r1 := by
      apply e1.injective
      rw [hr1, map_mul, e1.apply_symm_apply]
      simp [e1, e1_to]
    set r := e1.symm r1
    have hr3 : triEval3 k r = 0 := by
      rw [hpq, hqr, map_mul, map_mul] at h3
      have hXne : triEval3 k (MvPolynomial.X 0) ≠ 0 := by simp [triEval3, Polynomial.X_ne_zero]
      have hYne : triEval3 k (MvPolynomial.X 1) ≠ 0 := by
        simp only [triEval3, eval₂Hom_X', Fin.one_eq_zero_iff, OfNat.one_ne_ofNat, ↓reduceIte]
        intro hc
        have := congrArg (Polynomial.eval 0) hc
        simp at this
      have h' := (mul_eq_zero.mp h3).resolve_left hXne
      exact (mul_eq_zero.mp h').resolve_left hYne
    have hd3 : (Polynomial.X - Polynomial.C (1 - Polynomial.X)) ∣ e1 r := by
      exact (Polynomial.dvd_iff_isRoot (p := e1 r) (a := 1 - Polynomial.X)).mpr
        (by rw [Polynomial.IsRoot, hev3, hr3])
    rcases hd3 with ⟨s1, hs1⟩
    have hrs : r = (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * e1.symm s1 := by
      apply e1.injective
      rw [hs1, map_mul, e1.apply_symm_apply]
      congr 1
      simp [e1, e1_to]
      ring
    refine ⟨e1.symm s1, ?_⟩
    show p = MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * e1.symm s1
    rw [hpq, hqr, hrs]; ring
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hgen

private def triRingEquiv (k : Type) [Field k] :
    (MvPolynomial (Fin 2) k ⧸ Ideal.span ({(MvPolynomial.X 0) * (MvPolynomial.X 1) *
      (MvPolynomial.X 0 + MvPolynomial.X 1 - 1)} : Set (MvPolynomial (Fin 2) k))) ≃+*
      TriRing k :=
  (Ideal.quotEquivOfEq (triMap_ker k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (triMap_surjective k))

/-! ### Part 3: Invertible modules over a PID `k[X]` are free of rank 1 -/

private lemma invertible_module_free_rank_one_of_pid {R : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {P Q : Type} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (e : P ⊗[R] Q ≃ₗ[R] R) :
    Nonempty (P ≃ₗ[R] R) := by
  -- Helper: any module `X` with `X ⊗ Y ≃ R` admits a `Fin n` basis
  have hbasis : ∀ {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y],
      (X ⊗[R] Y ≃ₗ[R] R) → ∃ n : ℕ, Nonempty (Basis (Fin n) R X) := by
    intro X Y _ _ _ _ eXY
    -- Express `eXY.symm 1` as a finite sum `∑ i : Fin m, x i ⊗ₜ y i`
    have hex : ∃ (m : ℕ) (x : Fin m → X) (y : Fin m → Y),
        ∑ i : Fin m, x i ⊗ₜ[R] y i = eXY.symm 1 := by
      induction (eXY.symm 1) using TensorProduct.induction_on with
      | zero => exact ⟨0, finZeroElim, finZeroElim, by simp⟩
      | tmul a b => exact ⟨1, fun _ => a, fun _ => b, by simp⟩
      | add u v hu hv =>
        rcases hu with ⟨m₁, x₁, y₁, h₁⟩
        rcases hv with ⟨m₂, x₂, y₂, h₂⟩
        refine ⟨m₁ + m₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_⟩
        rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right, h₁, h₂]
    rcases hex with ⟨m, x, y, hxy⟩
    -- Define `α : X →ₗ[R] (Fin m → R)` by `(α u) i = eXY (u ⊗ₜ y i)` and show it is injective
    let α : X →ₗ[R] (Fin m → R) :=
      { toFun := fun u i => eXY (u ⊗ₜ[R] y i)
        map_add' := fun u₁ u₂ => by ext i; simp [TensorProduct.add_tmul]
        map_smul' := fun r u => by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul] }
    have hα_inj : Function.Injective α := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hu0 : ∀ i : Fin m, u ⊗ₜ[R] y i = 0 := fun i =>
        eXY.injective (by rw [map_zero]; exact congrFun hu i)
      let eYX : Y ⊗[R] X ≃ₗ[R] R := (TensorProduct.comm R Y X).trans eXY
      let Φ : X ≃ₗ[R] (X ⊗[R] Y) ⊗[R] X :=
        (TensorProduct.rid R X).symm.trans
          ((LinearEquiv.lTensor X eYX.symm).trans (TensorProduct.assoc R X Y X).symm)
      have hΦu : Φ u = 0 := by
        have heYX : eYX.symm 1 = ∑ i : Fin m, y i ⊗ₜ[R] x i := by
          apply eYX.injective
          rw [eYX.apply_symm_apply, map_sum]
          change 1 = ∑ i : Fin m, eXY (x i ⊗ₜ[R] y i)
          rw [← map_sum, hxy, eXY.apply_symm_apply]
        change (TensorProduct.assoc R X Y X).symm (u ⊗ₜ[R] eYX.symm 1) = 0
        rw [heYX, TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        change (u ⊗ₜ[R] y i) ⊗ₜ[R] x i = 0
        rw [hu0 i, TensorProduct.zero_tmul]
      exact Φ.injective (by rw [hΦu, map_zero])
    let eRange : X ≃ₗ[R] LinearMap.range α := LinearEquiv.ofInjective α hα_inj
    obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun R (Fin m)) (LinearMap.range α)
    exact ⟨n, ⟨b.map eRange.symm⟩⟩
  obtain ⟨n, ⟨bP⟩⟩ := hbasis e
  obtain ⟨m, ⟨bQ⟩⟩ := hbasis ((TensorProduct.comm R Q P).trans e)
  let bPQ : Basis (Fin n × Fin m) R (P ⊗[R] Q) := bP.tensorProduct bQ
  let bR : Basis (Fin n × Fin m) R R := bPQ.map e
  have hcard : Fintype.card (Fin n × Fin m) = Fintype.card (Fin 1) := by
    have := bR.indexEquiv (Pi.basisFun R (Fin 1) |>.map (LinearEquiv.funUnique (Fin 1) R R))
    exact Fintype.card_eq.mpr ⟨this⟩
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_right hcard
  subst hn1
  exact ⟨bP.equivFun.trans (LinearEquiv.funUnique (Fin 1) R R)⟩

/-! ### Part 4: The explicit line bundles `M_λ` over `TriRing k` -/

private abbrev BaseB (k : Type) [Field k] := Polynomial k × Polynomial k × Polynomial k

private structure MLam {k : Type} [Field k] (lam : kˣ) where
  val : BaseB k
  h12 : val.1.eval 0 = val.2.1.eval 0
  h13 : val.1.eval 1 = val.2.2.eval 0
  h23 : val.2.1.eval 1 = (lam : k) * val.2.2.eval 1

private lemma MLam.ext {k : Type} [Field k] {lam : kˣ} {x y : MLam lam}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private instance {k : Type} [Field k] (lam : kˣ) : AddCommGroup (MLam lam) where
  add x y := ⟨x.val + y.val,
    by change (x.val.1 + y.val.1).eval 0 = (x.val.2.1 + y.val.2.1).eval 0; simp [x.h12, y.h12],
    by change (x.val.1 + y.val.1).eval 1 = (x.val.2.2 + y.val.2.2).eval 0; simp [x.h13, y.h13],
    by change (x.val.2.1 + y.val.2.1).eval 1 = (lam : k) * (x.val.2.2 + y.val.2.2).eval 1
       simp [x.h23, y.h23, mul_add]⟩
  zero := ⟨0, by simp, by simp, by simp⟩
  neg x := ⟨-x.val,
    by change (-x.val.1).eval 0 = (-x.val.2.1).eval 0; simp [x.h12],
    by change (-x.val.1).eval 1 = (-x.val.2.2).eval 0; simp [x.h13],
    by change (-x.val.2.1).eval 1 = (lam : k) * (-x.val.2.2).eval 1; simp [x.h23]⟩
  sub x y := ⟨x.val - y.val,
    by change (x.val.1 - y.val.1).eval 0 = (x.val.2.1 - y.val.2.1).eval 0; simp [x.h12, y.h12],
    by change (x.val.1 - y.val.1).eval 1 = (x.val.2.2 - y.val.2.2).eval 0; simp [x.h13, y.h13],
    by change (x.val.2.1 - y.val.2.1).eval 1 = (lam : k) * (x.val.2.2 - y.val.2.2).eval 1
       simp [x.h23, y.h23, mul_sub]⟩
  nsmul n x := ⟨n • x.val,
    by change (n • x.val.1).eval 0 = (n • x.val.2.1).eval 0; simp [x.h12],
    by change (n • x.val.1).eval 1 = (n • x.val.2.2).eval 0; simp [x.h13],
    by change (n • x.val.2.1).eval 1 = (lam : k) * (n • x.val.2.2).eval 1
       simp [x.h23]; ring⟩
  zsmul z x := ⟨z • x.val,
    by change (z • x.val.1).eval 0 = (z • x.val.2.1).eval 0; simp [x.h12],
    by change (z • x.val.1).eval 1 = (z • x.val.2.2).eval 0; simp [x.h13],
    by change (z • x.val.2.1).eval 1 = (lam : k) * (z • x.val.2.2).eval 1
       simp [x.h23]; ring⟩
  add_assoc a b c := MLam.ext (add_assoc _ _ _)
  zero_add a := MLam.ext (zero_add _)
  add_zero a := MLam.ext (add_zero _)
  nsmul_zero a := MLam.ext (zero_nsmul _)
  nsmul_succ n a := MLam.ext (succ_nsmul _ _)
  zsmul_zero' a := MLam.ext (zero_zsmul _)
  zsmul_succ' n a := MLam.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    push_cast; rw [add_smul, one_smul])
  zsmul_neg' n a := MLam.ext (by
    change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := MLam.ext (neg_add_cancel _)
  sub_eq_add_neg a b := MLam.ext (sub_eq_add_neg _ _)
  add_comm a b := MLam.ext (add_comm _ _)

private instance {k : Type} [Field k] (lam : kˣ) : Module (TriRing k) (MLam lam) where
  smul a x := ⟨a.val * x.val,
    by change (a.val.1 * x.val.1).eval 0 = (a.val.2.1 * x.val.2.1).eval 0; simp [a.h12, x.h12],
    by change (a.val.1 * x.val.1).eval 1 = (a.val.2.2 * x.val.2.2).eval 0; simp [a.h13, x.h13],
    by change (a.val.2.1 * x.val.2.1).eval 1 = (lam : k) * (a.val.2.2 * x.val.2.2).eval 1
       simp only [Polynomial.eval_mul, a.h23, x.h23]; ring⟩
  one_smul x := MLam.ext (one_mul _)
  mul_smul a b x := MLam.ext (mul_assoc _ _ _)
  smul_zero a := MLam.ext (mul_zero _)
  smul_add a x y := MLam.ext (mul_add _ _ _)
  add_smul a b x := MLam.ext (add_mul _ _ _)
  zero_smul x := MLam.ext (zero_mul _)

private def mLamOneEquiv (k : Type) [Field k] : MLam (1 : kˣ) ≃ₗ[TriRing k] TriRing k where
  toFun x := ⟨x.val, x.h12, x.h13, by simpa using x.h23⟩
  invFun a := ⟨a.val, a.h12, a.h13, by simpa using a.h23⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma mLam_partition_poly (k : Type) [Field k] :
    (1 - Polynomial.X : Polynomial k) ^ 2 * (1 + 2 * Polynomial.X) +
      Polynomial.X ^ 2 * (3 - 2 * Polynomial.X) = 1 := by
  ring

private def mLamTensorEquiv {k : Type} [Field k] (lam mu : kˣ) :
    MLam lam ⊗[TriRing k] MLam mu ≃ₗ[TriRing k] MLam (lam * mu) := by
  let mulBilin : MLam lam →ₗ[TriRing k] MLam mu →ₗ[TriRing k] MLam (lam * mu) :=
    { toFun := fun x =>
        { toFun := fun y =>
            ⟨x.val * y.val,
              by change (x.val.1 * y.val.1).eval 0 = (x.val.2.1 * y.val.2.1).eval 0
                 simp [x.h12, y.h12],
              by change (x.val.1 * y.val.1).eval 1 = (x.val.2.2 * y.val.2.2).eval 0
                 simp [x.h13, y.h13],
              by change (x.val.2.1 * y.val.2.1).eval 1 = ((lam * mu : kˣ) : k) * (x.val.2.2 * y.val.2.2).eval 1
                 simp only [Polynomial.eval_mul, x.h23, y.h23, Units.val_mul]; ring⟩
          map_add' := fun y₁ y₂ => MLam.ext (mul_add _ _ _)
          map_smul' := fun a y => MLam.ext (by
            change x.val * (a.val * y.val) = a.val * (x.val * y.val); ring) }
      map_add' := fun x₁ x₂ => by ext y; exact MLam.ext (add_mul _ _ _)
      map_smul' := fun a x => by
        ext y; exact MLam.ext (by change (a.val * x.val) * y.val = a.val * (x.val * y.val); ring) }
  let toFun : MLam lam ⊗[TriRing k] MLam mu →ₗ[TriRing k] MLam (lam * mu) :=
    TensorProduct.lift mulBilin
  -- Explicit partition of unity `u₁ v₁ + u₂ v₂ = 1` with `u_i ∈ MLam lam`, `v_i ∈ MLam lam⁻¹`
  let X : Polynomial k := Polynomial.X
  let u₁ : MLam lam :=
    ⟨(1, 1 - X, 1 - X), by simp [X], by simp [X], by simp [X]⟩
  let v₁ : BaseB k := (1, (1 - X) * (1 + 2 * X), (1 - X) * (1 + 2 * X))
  let u₂ : MLam lam :=
    ⟨(0, Polynomial.C (lam : k) * X, X), by simp [X], by simp [X], by simp [X]⟩
  let v₂ : BaseB k := (0, Polynomial.C ((lam⁻¹ : kˣ) : k) * X * (3 - 2 * X), X * (3 - 2 * X))
  have hpart : u₁.val * v₁ + u₂.val * v₂ = 1 := by
    have hpoly := mLam_partition_poly k
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (1 : Polynomial k) * 1 + 0 * 0 = 1; ring
    · change (1 - X) * ((1 - X) * (1 + 2 * X)) +
        (Polynomial.C (lam : k) * X) * (Polynomial.C ((lam⁻¹ : kˣ) : k) * X * (3 - 2 * X)) = 1
      have hlam : Polynomial.C (lam : k) * Polynomial.C ((lam⁻¹ : kˣ) : k) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      calc (1 - X) * ((1 - X) * (1 + 2 * X)) +
            (Polynomial.C (lam : k) * X) * (Polynomial.C ((lam⁻¹ : kˣ) : k) * X * (3 - 2 * X))
          = (1 - X) ^ 2 * (1 + 2 * X) +
              (Polynomial.C (lam : k) * Polynomial.C ((lam⁻¹ : kˣ) : k)) * (X ^ 2 * (3 - 2 * X)) := by ring
        _ = (1 - X) ^ 2 * (1 + 2 * X) + X ^ 2 * (3 - 2 * X) := by rw [hlam, one_mul]
        _ = 1 := hpoly
    · change (1 - X) * ((1 - X) * (1 + 2 * X)) + X * (X * (3 - 2 * X)) = 1
      calc (1 - X) * ((1 - X) * (1 + 2 * X)) + X * (X * (3 - 2 * X))
          = (1 - X) ^ 2 * (1 + 2 * X) + X ^ 2 * (3 - 2 * X) := by ring
        _ = 1 := hpoly
  let mulv₁ : MLam (lam * mu) → MLam mu := fun w =>
    ⟨v₁ * w.val,
     by change (v₁.1 * w.val.1).eval 0 = (v₁.2.1 * w.val.2.1).eval 0; simp [v₁, X, w.h12],
     by change (v₁.1 * w.val.1).eval 1 = (v₁.2.2 * w.val.2.2).eval 0; simp [v₁, X, w.h13],
     by change (v₁.2.1 * w.val.2.1).eval 1 = (mu : k) * (v₁.2.2 * w.val.2.2).eval 1; simp [v₁, X]⟩
  let mulv₂ : MLam (lam * mu) → MLam mu := fun w =>
    ⟨v₂ * w.val,
     by change (v₂.1 * w.val.1).eval 0 = (v₂.2.1 * w.val.2.1).eval 0; simp [v₂, X],
     by change (v₂.1 * w.val.1).eval 1 = (v₂.2.2 * w.val.2.2).eval 0; simp [v₂, X],
     by change (v₂.2.1 * w.val.2.1).eval 1 = (mu : k) * (v₂.2.2 * w.val.2.2).eval 1
        simp only [v₂, X, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_C, w.h23, Units.val_mul]
        have hli : ((lam⁻¹ : kˣ) : k) * (lam : k) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc ((lam⁻¹ : kˣ) : k) * 1 * (3 - 2 * 1) * ((lam : k) * (mu : k) * Polynomial.eval 1 w.val.2.2)
            = (((lam⁻¹ : kˣ) : k) * (lam : k)) * ((mu : k) * (1 * (3 - 2 * 1) * Polynomial.eval 1 w.val.2.2)) := by ring
          _ = (mu : k) * (1 * (3 - 2 * 1) * Polynomial.eval 1 w.val.2.2) := by rw [hli, one_mul]⟩
  let invFun : MLam (lam * mu) →ₗ[TriRing k] MLam lam ⊗[TriRing k] MLam mu :=
    { toFun := fun w => u₁ ⊗ₜ[TriRing k] mulv₁ w + u₂ ⊗ₜ[TriRing k] mulv₂ w
      map_add' := fun w₁ w₂ => by
        change u₁ ⊗ₜ[TriRing k] mulv₁ (w₁ + w₂) + u₂ ⊗ₜ[TriRing k] mulv₂ (w₁ + w₂) = _
        have h1 : mulv₁ (w₁ + w₂) = mulv₁ w₁ + mulv₁ w₂ := MLam.ext (mul_add _ _ _)
        have h2 : mulv₂ (w₁ + w₂) = mulv₂ w₁ + mulv₂ w₂ := MLam.ext (mul_add _ _ _)
        rw [h1, h2, TensorProduct.tmul_add, TensorProduct.tmul_add]
        exact add_add_add_comm _ _ _ _
      map_smul' := fun a w => by
        change u₁ ⊗ₜ[TriRing k] mulv₁ (a • w) + u₂ ⊗ₜ[TriRing k] mulv₂ (a • w) =
          a • (u₁ ⊗ₜ[TriRing k] mulv₁ w + u₂ ⊗ₜ[TriRing k] mulv₂ w)
        have h1 : mulv₁ (a • w) = a • mulv₁ w := MLam.ext (by
          change v₁ * (a.val * w.val) = a.val * (v₁ * w.val); ring)
        have h2 : mulv₂ (a • w) = a • mulv₂ w := MLam.ext (by
          change v₂ * (a.val * w.val) = a.val * (v₂ * w.val); ring)
        rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← smul_add] }
  refine LinearEquiv.ofLinear toFun invFun ?_ ?_
  · apply LinearMap.ext
    intro w
    apply MLam.ext
    change u₁.val * (v₁ * w.val) + u₂.val * (v₂ * w.val) = w.val
    calc u₁.val * (v₁ * w.val) + u₂.val * (v₂ * w.val) = (u₁.val * v₁ + u₂.val * v₂) * w.val := by ring
      _ = 1 * w.val := by rw [hpart]
      _ = w.val := one_mul _
  · apply TensorProduct.ext'
    intro x y
    let a₁ : TriRing k :=
      ⟨v₁ * x.val,
       by change (v₁.1 * x.val.1).eval 0 = (v₁.2.1 * x.val.2.1).eval 0; simp [v₁, X, x.h12],
       by change (v₁.1 * x.val.1).eval 1 = (v₁.2.2 * x.val.2.2).eval 0; simp [v₁, X, x.h13],
       by change (v₁.2.1 * x.val.2.1).eval 1 = (v₁.2.2 * x.val.2.2).eval 1; simp [v₁, X]⟩
    let a₂ : TriRing k :=
      ⟨v₂ * x.val,
       by change (v₂.1 * x.val.1).eval 0 = (v₂.2.1 * x.val.2.1).eval 0; simp [v₂, X],
       by change (v₂.1 * x.val.1).eval 1 = (v₂.2.2 * x.val.2.2).eval 0; simp [v₂, X],
       by change (v₂.2.1 * x.val.2.1).eval 1 = (v₂.2.2 * x.val.2.2).eval 1
          simp only [v₂, X, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_ofNat,
            Polynomial.eval_X, Polynomial.eval_C, x.h23]
          have hli : ((lam⁻¹ : kˣ) : k) * (lam : k) = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          calc ((lam⁻¹ : kˣ) : k) * 1 * (3 - 2 * 1) * ((lam : k) * Polynomial.eval 1 x.val.2.2)
              = (((lam⁻¹ : kˣ) : k) * (lam : k)) * (1 * (3 - 2 * 1) * Polynomial.eval 1 x.val.2.2) := by ring
            _ = 1 * (3 - 2 * 1) * Polynomial.eval 1 x.val.2.2 := by rw [hli, one_mul]⟩
    have hy₁ : mulv₁ (mulBilin x y) = a₁ • y :=
      MLam.ext (by change v₁ * (x.val * y.val) = (v₁ * x.val) * y.val; ring)
    have hy₂ : mulv₂ (mulBilin x y) = a₂ • y :=
      MLam.ext (by change v₂ * (x.val * y.val) = (v₂ * x.val) * y.val; ring)
    change u₁ ⊗ₜ[TriRing k] mulv₁ (mulBilin x y) +
      u₂ ⊗ₜ[TriRing k] mulv₂ (mulBilin x y) = x ⊗ₜ[TriRing k] y
    rw [hy₁, hy₂, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    apply MLam.ext
    change (v₁ * x.val) * u₁.val + (v₂ * x.val) * u₂.val = x.val
    calc (v₁ * x.val) * u₁.val + (v₂ * x.val) * u₂.val = (u₁.val * v₁ + u₂.val * v₂) * x.val := by ring
      _ = 1 * x.val := by rw [hpart]
      _ = x.val := one_mul _

private def mLamUnit {k : Type} [Field k] (lam : kˣ) : CommRing.Pic (TriRing k) where
  val := CategoryTheory.toSkeleton (ModuleCat.of (TriRing k) (MLam lam))
  inv := CategoryTheory.toSkeleton (ModuleCat.of (TriRing k) (MLam lam⁻¹))
  val_inv := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    refine Quotient.sound ⟨(mLamTensorEquiv lam lam⁻¹).toModuleIso.trans ?_⟩
    rw [mul_inv_cancel]
    exact (mLamOneEquiv k).toModuleIso
  inv_val := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    refine Quotient.sound ⟨(mLamTensorEquiv lam⁻¹ lam).toModuleIso.trans ?_⟩
    rw [inv_mul_cancel]
    exact (mLamOneEquiv k).toModuleIso

private def phiHom (k : Type) [Field k] : kˣ →* CommRing.Pic (TriRing k) where
  toFun := mLamUnit
  map_one' := by
    apply Units.ext
    change CategoryTheory.toSkeleton (ModuleCat.of (TriRing k) (MLam 1)) = 1
    rw [Skeleton.one_eq]
    exact Quotient.sound ⟨(mLamOneEquiv k).toModuleIso⟩
  map_mul' lam mu := by
    apply Units.ext
    change CategoryTheory.toSkeleton (ModuleCat.of (TriRing k) (MLam (lam * mu))) =
      CategoryTheory.toSkeleton (ModuleCat.of (TriRing k) (MLam lam)) *
      CategoryTheory.toSkeleton (ModuleCat.of (TriRing k) (MLam mu))
    rw [← Skeleton.toSkeleton_tensorObj]
    exact Quotient.sound ⟨(mLamTensorEquiv lam mu).symm.toModuleIso⟩

private lemma phiHom_injective (k : Type) [Field k] : Function.Injective (phiHom k) := by
  rw [injective_iff_map_eq_one]
  intro lam hlam
  have hskel : CategoryTheory.toSkeleton (ModuleCat.of (TriRing k) (MLam lam)) =
      CategoryTheory.toSkeleton (ModuleCat.of (TriRing k) (TriRing k)) :=
    congrArg Units.val hlam
  rcases Quotient.exact hskel with ⟨iso⟩
  let e : TriRing k ≃ₗ[TriRing k] MLam lam :=
    LinearEquiv.ofLinear iso.inv.hom iso.hom.hom
      (LinearMap.ext fun x => congrArg (fun f : ModuleCat.of (TriRing k) (MLam lam) ⟶ _ => f.hom x) iso.hom_inv_id)
      (LinearMap.ext fun x => congrArg (fun f : ModuleCat.of (TriRing k) (TriRing k) ⟶ _ => f.hom x) iso.inv_hom_id)
  let g := e 1
  let X : Polynomial k := Polynomial.X
  let u₁ : MLam lam := ⟨(1, 1 - X, 1 - X), by simp [X], by simp [X], by simp [X]⟩
  let v₁ : BaseB k := (1, (1 - X) * (1 + 2 * X), (1 - X) * (1 + 2 * X))
  let u₂ : MLam lam := ⟨(0, Polynomial.C (lam : k) * X, X), by simp [X], by simp [X], by simp [X]⟩
  let v₂ : BaseB k := (0, Polynomial.C ((lam⁻¹ : kˣ) : k) * X * (3 - 2 * X), X * (3 - 2 * X))
  have hpart : u₁.val * v₁ + u₂.val * v₂ = 1 := by
    have hpoly := mLam_partition_poly k
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (1 : Polynomial k) * 1 + 0 * 0 = 1; ring
    · change (1 - X) * ((1 - X) * (1 + 2 * X)) +
        (Polynomial.C (lam : k) * X) * (Polynomial.C ((lam⁻¹ : kˣ) : k) * X * (3 - 2 * X)) = 1
      have hlam1 : Polynomial.C (lam : k) * Polynomial.C ((lam⁻¹ : kˣ) : k) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      calc (1 - X) * ((1 - X) * (1 + 2 * X)) +
            (Polynomial.C (lam : k) * X) * (Polynomial.C ((lam⁻¹ : kˣ) : k) * X * (3 - 2 * X))
          = (1 - X) ^ 2 * (1 + 2 * X) +
              (Polynomial.C (lam : k) * Polynomial.C ((lam⁻¹ : kˣ) : k)) * (X ^ 2 * (3 - 2 * X)) := by ring
        _ = (1 - X) ^ 2 * (1 + 2 * X) + X ^ 2 * (3 - 2 * X) := by rw [hlam1, one_mul]
        _ = 1 := hpoly
    · change (1 - X) * ((1 - X) * (1 + 2 * X)) + X * (X * (3 - 2 * X)) = 1
      calc (1 - X) * ((1 - X) * (1 + 2 * X)) + X * (X * (3 - 2 * X))
          = (1 - X) ^ 2 * (1 + 2 * X) + X ^ 2 * (3 - 2 * X) := by ring
        _ = 1 := hpoly
  let a₁ := e.symm u₁
  let a₂ := e.symm u₂
  have hu₁ : u₁ = a₁ • g := by
    dsimp [g, a₁]; rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  have hu₂ : u₂ = a₂ • g := by
    dsimp [g, a₂]; rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  have hunit : (a₁.val * v₁ + a₂.val * v₂) * g.val = 1 := by
    calc (a₁.val * v₁ + a₂.val * v₂) * g.val = (a₁.val * g.val) * v₁ + (a₂.val * g.val) * v₂ := by ring
      _ = u₁.val * v₁ + u₂.val * v₂ := by
          rw [show a₁.val * g.val = u₁.val from congrArg MLam.val hu₁.symm,
              show a₂.val * g.val = u₂.val from congrArg MLam.val hu₂.symm]
      _ = 1 := hpart
  have hu1 : IsUnit g.val.1 := isUnit_of_mul_eq_one_right _ _ (congrArg Prod.fst hunit)
  have hu2 : IsUnit g.val.2.1 := isUnit_of_mul_eq_one_right _ _ (congrArg (fun p => p.2.1) hunit)
  have hu3 : IsUnit g.val.2.2 := isUnit_of_mul_eq_one_right _ _ (congrArg (fun p => p.2.2) hunit)
  rcases Polynomial.isUnit_iff.mp hu1 with ⟨c₁, hc₁ne, hc₁⟩
  rcases Polynomial.isUnit_iff.mp hu2 with ⟨c₂, hc₂ne, hc₂⟩
  rcases Polynomial.isUnit_iff.mp hu3 with ⟨c₃, hc₃ne, hc₃⟩
  have h12 : c₁ = c₂ := by
    have := g.h12; rw [← hc₁, ← hc₂] at this; simpa using this
  have h13 : c₁ = c₃ := by
    have := g.h13; rw [← hc₁, ← hc₃] at this; simpa using this
  have h23 : c₂ = (lam : k) * c₃ := by
    have := g.h23; rw [← hc₂, ← hc₃] at this; simpa using this
  apply Units.ext
  have hc3 : c₃ = (lam : k) * c₃ := calc
    c₃ = c₁ := h13.symm
    _ = c₂ := h12
    _ = (lam : k) * c₃ := h23
  have hc3ne : c₃ ≠ 0 := isUnit_iff_ne_zero.mp hc₃ne
  exact mul_right_cancel₀ hc3ne (by rw [Units.val_one, one_mul]; exact hc3.symm)

/-! ### Part 5: Surjectivity of `phiHom` -/

/-- Exactness of `M ⊗[R] -` when `M ⊗[R] N ≃ₗ[R] R`. -/
private lemma lTensor_injective_of_invertible {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (eMN : M ⊗[R] N ≃ₗ[R] R)
    {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    {f : X →ₗ[R] Y} (hf : Function.Injective f) :
    Function.Injective (f.lTensor M) := by
  let η : ∀ (Z : Type) [AddCommGroup Z] [Module R Z], N ⊗[R] (M ⊗[R] Z) ≃ₗ[R] Z := fun Z _ _ =>
    (TensorProduct.assoc R N M Z).symm.trans
      ((LinearEquiv.rTensor Z ((TensorProduct.comm R N M).trans eMN)).trans (TensorProduct.lid R Z))
  let ε : ∀ (Z : Type) [AddCommGroup Z] [Module R Z], M ⊗[R] (N ⊗[R] Z) ≃ₗ[R] Z := fun Z _ _ =>
    (TensorProduct.assoc R M N Z).symm.trans
      ((LinearEquiv.rTensor Z eMN).trans (TensorProduct.lid R Z))
  have hnat : ∀ t : N ⊗[R] (M ⊗[R] X), f (η X t) = η Y ((f.lTensor M).lTensor N t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul n u =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul m x => simp [η, map_smul]
      | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.tmul_add, map_add, hu₁, hu₂]
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, ht₁, ht₂]
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hnu : ∀ n : N, n ⊗ₜ[R] u = 0 := fun n => by
    apply (η X).injective
    apply hf
    rw [map_zero, map_zero, hnat]
    have : ((f.lTensor M).lTensor N) (n ⊗ₜ[R] u) = n ⊗ₜ[R] (f.lTensor M u) := rfl
    rw [this, hu, TensorProduct.tmul_zero, map_zero]
  -- Write `eMN.symm 1 = ∑ m_i ⊗ n_i`, then `u = ε (M ⊗ X) (∑ m_i ⊗ (n_i ⊗ u)) = 0`
  have hsum : ∀ t : M ⊗[R] N, eMN t • u = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      have : eMN (m ⊗ₜ[R] n) • u = ε (M ⊗[R] X) (m ⊗ₜ[R] (n ⊗ₜ[R] u)) := rfl
      rw [this, hnu n, TensorProduct.tmul_zero, map_zero]
    | add t₁ t₂ h₁ h₂ => rw [map_add, add_smul, h₁, h₂, add_zero]
  have h1 := hsum (eMN.symm 1)
  rwa [eMN.apply_symm_apply, one_smul] at h1

private lemma lTensor_exact_of_invertible {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (eMN : M ⊗[R] N ≃ₗ[R] R)
    {X Y Z : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z]
    {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z} (hex : Function.Exact f g) :
    Function.Exact (f.lTensor M) (g.lTensor M) := by
  let K := LinearMap.ker g
  let Q := Y ⧸ K
  let q : Y →ₗ[R] Q := K.mkQ
  let gbar : Q →ₗ[R] Z := K.liftQ g le_rfl
  have hgbar_inj : Function.Injective gbar := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot K g le_rfl (le_refl K)
  have hfq : Function.Exact f q := by
    intro y
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hex y
  have hright : Function.Exact (f.lTensor M) (q.lTensor M) :=
    lTensor_exact M hfq (Submodule.mkQ_surjective K)
  have hgcomp : g.lTensor M = (gbar.lTensor M).comp (q.lTensor M) := by
    rw [← LinearMap.lTensor_comp]
    rfl
  intro u
  rw [hgcomp, LinearMap.comp_apply,
    map_eq_zero_iff _ (lTensor_injective_of_invertible eMN hgbar_inj)]
  exact hright u

/-- Wrapper type carrying a unique `Algebra A` structure from a ring hom `f : A →+* S`. -/
private structure AlgWrap {A S : Type} [CommRing A] [CommRing S] (f : A →+* S) where
  val : S

private instance {A S : Type} [CommRing A] [CommRing S] (f : A →+* S) : CommRing (AlgWrap f) :=
  { add := fun a b => ⟨a.val + b.val⟩
    zero := ⟨0⟩
    neg := fun a => ⟨-a.val⟩
    sub := fun a b => ⟨a.val - b.val⟩
    mul := fun a b => ⟨a.val * b.val⟩
    one := ⟨1⟩
    nsmul := fun n a => ⟨n • a.val⟩
    zsmul := fun z a => ⟨z • a.val⟩
    npow := fun n a => ⟨a.val ^ n⟩
    natCast := fun n => ⟨(n : S)⟩
    intCast := fun z => ⟨(z : S)⟩
    add_assoc := fun a b c => congrArg AlgWrap.mk (add_assoc _ _ _)
    zero_add := fun a => congrArg AlgWrap.mk (zero_add _)
    add_zero := fun a => congrArg AlgWrap.mk (add_zero _)
    nsmul_zero := fun a => congrArg AlgWrap.mk (zero_nsmul _)
    nsmul_succ := fun n a => congrArg AlgWrap.mk (succ_nsmul _ _)
    zsmul_zero' := fun a => congrArg AlgWrap.mk (zero_zsmul _)
    zsmul_succ' := fun n a => congrArg AlgWrap.mk (by
      change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
      push_cast; rw [add_smul, one_smul])
    zsmul_neg' := fun n a => congrArg AlgWrap.mk (by
      change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
      rw [negSucc_zsmul, natCast_zsmul])
    neg_add_cancel := fun a => congrArg AlgWrap.mk (neg_add_cancel _)
    sub_eq_add_neg := fun a b => congrArg AlgWrap.mk (sub_eq_add_neg _ _)
    add_comm := fun a b => congrArg AlgWrap.mk (add_comm _ _)
    left_distrib := fun a b c => congrArg AlgWrap.mk (left_distrib _ _ _)
    right_distrib := fun a b c => congrArg AlgWrap.mk (right_distrib _ _ _)
    zero_mul := fun a => congrArg AlgWrap.mk (zero_mul _)
    mul_zero := fun a => congrArg AlgWrap.mk (mul_zero _)
    mul_assoc := fun a b c => congrArg AlgWrap.mk (mul_assoc _ _ _)
    one_mul := fun a => congrArg AlgWrap.mk (one_mul _)
    mul_one := fun a => congrArg AlgWrap.mk (mul_one _)
    npow_zero := fun a => congrArg AlgWrap.mk (pow_zero _)
    npow_succ := fun n a => congrArg AlgWrap.mk (pow_succ _ _)
    natCast_zero := congrArg AlgWrap.mk Nat.cast_zero
    natCast_succ := fun n => congrArg AlgWrap.mk (Nat.cast_succ n)
    intCast_ofNat := fun n => congrArg AlgWrap.mk (Int.cast_natCast n)
    intCast_negSucc := fun n => congrArg AlgWrap.mk (Int.cast_negSucc n)
    mul_comm := fun a b => congrArg AlgWrap.mk (mul_comm _ _) }

private def algWrapRingEquiv {A S : Type} [CommRing A] [CommRing S] (f : A →+* S) : AlgWrap f ≃+* S where
  toFun := AlgWrap.val
  invFun := AlgWrap.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private instance {A S : Type} [CommRing A] [CommRing S] (f : A →+* S) : Algebra A (AlgWrap f) :=
  ((algWrapRingEquiv f).symm.toRingHom.comp f).toAlgebra

private instance {A k : Type} [CommRing A] [Field k] (f : A →+* Polynomial k) :
    IsDomain (AlgWrap f) :=
  (algWrapRingEquiv f).toMulEquiv.isDomain (Polynomial k)

private instance {A k : Type} [CommRing A] [Field k] (f : A →+* Polynomial k) :
    IsPrincipalIdealRing (AlgWrap f) :=
  IsPrincipalIdealRing.of_surjective (algWrapRingEquiv f).symm.toRingHom
    (algWrapRingEquiv f).symm.surjective

/-- Base-change of an invertible `A`-module along `f : A →+* Polynomial k` is free of rank 1. -/
private lemma baseChange_poly_free {A k M N : Type} [CommRing A] [Field k]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (eMN : M ⊗[A] N ≃ₗ[A] A) (f : A →+* Polynomial k) :
    Nonempty (AlgWrap f ⊗[A] M ≃ₗ[AlgWrap f] AlgWrap f) := by
  let S := AlgWrap f
  let e₁ : (S ⊗[A] M) ⊗[S] (S ⊗[A] N) ≃ₗ[S] S ⊗[A] (M ⊗[A] N) :=
    (TensorProduct.AlgebraTensorModule.distribBaseChange A S M N).symm
  let e₂ : S ⊗[A] (M ⊗[A] N) ≃ₗ[S] S ⊗[A] A :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) eMN
  let e₃ : S ⊗[A] A ≃ₗ[S] S := TensorProduct.AlgebraTensorModule.rid A S S
  exact invertible_module_free_rank_one_of_pid (e₁.trans (e₂.trans e₃))

/-- Comparison of two rank-1 trivializations at a common evaluation point `ev : A →+* k`. -/
private lemma glue_scalar_at_point {A k M : Type} [CommRing A] [Field k]
    [AddCommGroup M] [Module A M]
    {f₁ f₂ : A →+* Polynomial k} {p₁ p₂ : k}
    (hcompat : (Polynomial.evalRingHom p₁).comp f₁ = (Polynomial.evalRingHom p₂).comp f₂)
    (φ₁ : AlgWrap f₁ ⊗[A] M ≃ₗ[AlgWrap f₁] AlgWrap f₁)
    (φ₂ : AlgWrap f₂ ⊗[A] M ≃ₗ[AlgWrap f₂] AlgWrap f₂) :
    ∃ c : kˣ, ∀ m : M,
      (φ₁ ((1 : AlgWrap f₁) ⊗ₜ[A] m)).val.eval p₁ =
        (c : k) * (φ₂ ((1 : AlgWrap f₂) ⊗ₜ[A] m)).val.eval p₂ := by
  let ev : A →+* k := (Polynomial.evalRingHom p₁).comp f₁
  let K := AlgWrap ev
  have hmk : ∀ (f : A →+* Polynomial k) (p : k)
      (hfp : (Polynomial.evalRingHom p).comp f = ev)
      (φ : AlgWrap f ⊗[A] M ≃ₗ[AlgWrap f] AlgWrap f),
      ∃ η : K ⊗[A] M ≃ₗ[K] K, ∀ m : M,
        (η ((1 : K) ⊗ₜ[A] m)).val = (φ ((1 : AlgWrap f) ⊗ₜ[A] m)).val.eval p := by
    intro f p hfp φ
    let efp : AlgWrap f →+* K :=
      (algWrapRingEquiv ev).symm.toRingHom.comp
        ((Polynomial.evalRingHom p).comp (algWrapRingEquiv f).toRingHom)
    letI : Algebra (AlgWrap f) K := efp.toAlgebra
    haveI : IsScalarTower A (AlgWrap f) K := IsScalarTower.of_algebraMap_eq' (by
      ext a
      exact congrArg AlgWrap.mk (by
        change ev a = ((Polynomial.evalRingHom p).comp f) a
        rw [hfp]))
    let η : K ⊗[A] M ≃ₗ[K] K :=
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A (AlgWrap f) K K M).symm.trans
        ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) φ).trans
          (TensorProduct.AlgebraTensorModule.rid (AlgWrap f) K K))
    refine ⟨η, fun m => ?_⟩
    change (efp (φ ((1 : AlgWrap f) ⊗ₜ[A] m)) * (1 : K)).val = _
    rw [mul_one]; rfl
  obtain ⟨η₁, hη₁⟩ := hmk f₁ p₁ rfl φ₁
  obtain ⟨η₂, hη₂⟩ := hmk f₂ p₂ hcompat.symm φ₂
  let auto : K ≃ₗ[K] K := η₂.symm.trans η₁
  let c0 : K := auto 1
  have hc0_ne : c0.val ≠ 0 := by
    intro h0
    have hc0 : c0 = 0 := (algWrapRingEquiv ev).injective h0
    have h1 : (1 : K) = 0 := auto.injective (by rw [map_zero]; exact hc0)
    exact one_ne_zero (congrArg AlgWrap.val h1)
  refine ⟨Units.mk0 c0.val hc0_ne, fun m => ?_⟩
  have hauto : ∀ r : K, auto r = c0 * r := fun r => by
    have : auto r = auto (r • 1) := by simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have heq : η₁ ((1 : K) ⊗ₜ[A] m) = c0 * η₂ ((1 : K) ⊗ₜ[A] m) := by
    rw [← hauto (η₂ ((1 : K) ⊗ₜ[A] m))]
    exact (congrArg η₁ (η₂.symm_apply_apply _)).symm
  have hval := congrArg AlgWrap.val heq
  rw [hη₁ m] at hval
  change (φ₁ ((1 : AlgWrap f₁) ⊗ₜ[A] m)).val.eval p₁ = c0.val * (η₂ ((1 : K) ⊗ₜ[A] m)).val at hval
  rw [hη₂ m] at hval
  exact hval

private def algWrapMulUnit {A k : Type} [CommRing A] [Field k] (f : A →+* Polynomial k) (c : kˣ) :
    AlgWrap f ≃ₗ[AlgWrap f] AlgWrap f where
  toFun x := ⟨Polynomial.C (c : k) * x.val⟩
  invFun x := ⟨Polynomial.C ((c⁻¹ : kˣ) : k) * x.val⟩
  left_inv x := (algWrapRingEquiv f).injective (by
    change Polynomial.C ((c⁻¹ : kˣ) : k) * (Polynomial.C (c : k) * x.val) = x.val
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul])
  right_inv x := (algWrapRingEquiv f).injective (by
    change Polynomial.C (c : k) * (Polynomial.C ((c⁻¹ : kˣ) : k) * x.val) = x.val
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul])
  map_add' x y := (algWrapRingEquiv f).injective (mul_add _ _ _)
  map_smul' r x := (algWrapRingEquiv f).injective (by
    change Polynomial.C (c : k) * (r.val * x.val) = r.val * (Polynomial.C (c : k) * x.val); ring)

private lemma algWrap_tmul_eq_smul {A S M : Type} [CommRing A] [CommRing S]
    [AddCommGroup M] [Module A M] {f : A →+* S} (b : AlgWrap f) (m : M) :
    b ⊗ₜ[A] m = b • ((1 : AlgWrap f) ⊗ₜ[A] m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma algWrap_eval_add {A S M : Type} [CommRing A] [CommRing S]
    [AddCommGroup M] [Module A M] {f : A →+* S}
    (φ : AlgWrap f ⊗[A] M ≃ₗ[AlgWrap f] AlgWrap f) (m₁ m₂ : M) :
    (φ ((1 : AlgWrap f) ⊗ₜ[A] (m₁ + m₂))).val =
      (φ ((1 : AlgWrap f) ⊗ₜ[A] m₁)).val + (φ ((1 : AlgWrap f) ⊗ₜ[A] m₂)).val := by
  rw [TensorProduct.tmul_add, map_add]; rfl

private lemma algWrap_eval_smul {A S M : Type} [CommRing A] [CommRing S]
    [AddCommGroup M] [Module A M] {f : A →+* S}
    (φ : AlgWrap f ⊗[A] M ≃ₗ[AlgWrap f] AlgWrap f) (a : A) (m : M) :
    (φ ((1 : AlgWrap f) ⊗ₜ[A] (a • m))).val =
      f a * (φ ((1 : AlgWrap f) ⊗ₜ[A] m)).val := by
  have h : (1 : AlgWrap f) ⊗ₜ[A] (a • m) =
      algebraMap A (AlgWrap f) a • ((1 : AlgWrap f) ⊗ₜ[A] m) := by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  rw [h, map_smul]; rfl

private lemma baseChange_eval_point {A k M : Type} [CommRing A] [Field k]
    [AddCommGroup M] [Module A M]
    (f : A →+* Polynomial k) (p : k) (ev : A →+* k)
    (hfp : (Polynomial.evalRingHom p).comp f = ev)
    (ψ : AlgWrap f ⊗[A] M ≃ₗ[AlgWrap f] AlgWrap f) :
    ∃ η : M ⊗[A] AlgWrap ev ≃ₗ[A] AlgWrap ev,
      ∀ (m : M) (r : AlgWrap f),
        η (m ⊗ₜ[A] ⟨r.val.eval p⟩) = ⟨(ψ (r ⊗ₜ[A] m)).val.eval p⟩ := by
  let K := AlgWrap ev
  let efp : AlgWrap f →+* K :=
    (algWrapRingEquiv ev).symm.toRingHom.comp
      ((Polynomial.evalRingHom p).comp (algWrapRingEquiv f).toRingHom)
  letI : Algebra (AlgWrap f) K := efp.toAlgebra
  haveI : IsScalarTower A (AlgWrap f) K := IsScalarTower.of_algebraMap_eq' (by
    ext a
    exact congrArg AlgWrap.mk (by
      change ev a = ((Polynomial.evalRingHom p).comp f) a
      rw [hfp]))
  let ηK : K ⊗[A] M ≃ₗ[K] K :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A (AlgWrap f) K K M).symm.trans
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) ψ).trans
        (TensorProduct.AlgebraTensorModule.rid (AlgWrap f) K K))
  let η : M ⊗[A] K ≃ₗ[A] K :=
    (TensorProduct.comm A M K).trans (ηK.restrictScalars A)
  refine ⟨η, fun m r => ?_⟩
  have hr : r ⊗ₜ[A] m = r • ((1 : AlgWrap f) ⊗ₜ[A] m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hr, ψ.map_smul, smul_eq_mul]
  change efp (ψ ((1 : AlgWrap f) ⊗ₜ[A] m)) * (⟨r.val.eval p⟩ : K) =
    ⟨(r.val * (ψ ((1 : AlgWrap f) ⊗ₜ[A] m)).val).eval p⟩
  apply (algWrapRingEquiv ev).injective
  simp only [efp, algWrapRingEquiv, RingEquiv.symm_mk, RingEquiv.toRingHom_eq_coe,
    RingHom.comp_apply, RingEquiv.coe_mk, Equiv.coe_fn_mk, Polynomial.coe_evalRingHom,
    Polynomial.eval_mul, mul_comm]
  rfl

private def triProj1 (k : Type) [Field k] : TriRing k →+* Polynomial k where
  toFun a := a.val.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def triProj2 (k : Type) [Field k] : TriRing k →+* Polynomial k where
  toFun a := a.val.2.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def triProj3 (k : Type) [Field k] : TriRing k →+* Polynomial k where
  toFun a := a.val.2.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def triEv12 (k : Type) [Field k] : TriRing k →+* k :=
  (Polynomial.evalRingHom 0).comp (triProj1 k)

private def triEv13 (k : Type) [Field k] : TriRing k →+* k :=
  (Polynomial.evalRingHom 1).comp (triProj1 k)

private def triEv23 (k : Type) [Field k] : TriRing k →+* k :=
  (Polynomial.evalRingHom 1).comp (triProj2 k)

private abbrev TriBmod (k : Type) [Field k] :=
  AlgWrap (triProj1 k) × AlgWrap (triProj2 k) × AlgWrap (triProj3 k)

private abbrev TriKmod (k : Type) [Field k] :=
  AlgWrap (triEv12 k) × AlgWrap (triEv13 k) × AlgWrap (triEv23 k)

private def triIotaAB (k : Type) [Field k] : TriRing k →ₗ[TriRing k] TriBmod k where
  toFun a := (⟨a.val.1⟩, ⟨a.val.2.1⟩, ⟨a.val.2.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def triDeltaBK (k : Type) [Field k] : TriBmod k →ₗ[TriRing k] TriKmod k where
  toFun b :=
    (⟨b.1.val.eval 0 - b.2.1.val.eval 0⟩,
     ⟨b.1.val.eval 1 - b.2.2.val.eval 0⟩,
     ⟨b.2.1.val.eval 1 - b.2.2.val.eval 1⟩)
  map_add' b₁ b₂ := by
    refine Prod.ext (congrArg AlgWrap.mk ?_)
      (Prod.ext (congrArg AlgWrap.mk ?_) (congrArg AlgWrap.mk ?_))
    · change (b₁.1.val + b₂.1.val).eval 0 - (b₁.2.1.val + b₂.2.1.val).eval 0 =
        (b₁.1.val.eval 0 - b₁.2.1.val.eval 0) + (b₂.1.val.eval 0 - b₂.2.1.val.eval 0)
      rw [Polynomial.eval_add, Polynomial.eval_add]; ring
    · change (b₁.1.val + b₂.1.val).eval 1 - (b₁.2.2.val + b₂.2.2.val).eval 0 =
        (b₁.1.val.eval 1 - b₁.2.2.val.eval 0) + (b₂.1.val.eval 1 - b₂.2.2.val.eval 0)
      rw [Polynomial.eval_add, Polynomial.eval_add]; ring
    · change (b₁.2.1.val + b₂.2.1.val).eval 1 - (b₁.2.2.val + b₂.2.2.val).eval 1 =
        (b₁.2.1.val.eval 1 - b₁.2.2.val.eval 1) + (b₂.2.1.val.eval 1 - b₂.2.2.val.eval 1)
      rw [Polynomial.eval_add, Polynomial.eval_add]; ring
  map_smul' a b := by
    refine Prod.ext (congrArg AlgWrap.mk ?_)
      (Prod.ext (congrArg AlgWrap.mk ?_) (congrArg AlgWrap.mk ?_))
    · change (a.val.1 * b.1.val).eval 0 - (a.val.2.1 * b.2.1.val).eval 0 =
        a.val.1.eval 0 * (b.1.val.eval 0 - b.2.1.val.eval 0)
      rw [Polynomial.eval_mul, Polynomial.eval_mul, a.h12]; ring
    · change (a.val.1 * b.1.val).eval 1 - (a.val.2.2 * b.2.2.val).eval 0 =
        a.val.1.eval 1 * (b.1.val.eval 1 - b.2.2.val.eval 0)
      rw [Polynomial.eval_mul, Polynomial.eval_mul, a.h13]; ring
    · change (a.val.2.1 * b.2.1.val).eval 1 - (a.val.2.2 * b.2.2.val).eval 1 =
        a.val.2.1.eval 1 * (b.2.1.val.eval 1 - b.2.2.val.eval 1)
      rw [Polynomial.eval_mul, Polynomial.eval_mul, a.h23]; ring

private lemma triIotaAB_inj (k : Type) [Field k] : Function.Injective (triIotaAB k) := fun a₁ a₂ h => by
  apply TriRing.ext
  refine Prod.ext (congrArg (fun x : TriBmod k => x.1.val) h)
    (Prod.ext (congrArg (fun x : TriBmod k => x.2.1.val) h)
      (congrArg (fun x : TriBmod k => x.2.2.val) h))

private lemma triABK_exact (k : Type) [Field k] : Function.Exact (triIotaAB k) (triDeltaBK k) := fun b => by
  constructor
  · intro hb
    have h1 : b.1.val.eval 0 = b.2.1.val.eval 0 :=
      sub_eq_zero.mp (congrArg (fun x : TriKmod k => x.1.val) hb)
    have h2 : b.1.val.eval 1 = b.2.2.val.eval 0 :=
      sub_eq_zero.mp (congrArg (fun x : TriKmod k => x.2.1.val) hb)
    have h3 : b.2.1.val.eval 1 = b.2.2.val.eval 1 :=
      sub_eq_zero.mp (congrArg (fun x : TriKmod k => x.2.2.val) hb)
    exact ⟨⟨(b.1.val, b.2.1.val, b.2.2.val), h1, h2, h3⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    refine Prod.ext (congrArg AlgWrap.mk (sub_eq_zero.mpr a.h12))
      (Prod.ext (congrArg AlgWrap.mk (sub_eq_zero.mpr a.h13))
        (congrArg AlgWrap.mk (sub_eq_zero.mpr a.h23)))

private def tensorTripleEquiv {R M A₁ A₂ A₃ B₁ B₂ B₃ : Type}
    [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂] [AddCommGroup B₃] [Module R B₃]
    (e₁ : M ⊗[R] A₁ ≃ₗ[R] B₁) (e₂ : M ⊗[R] A₂ ≃ₗ[R] B₂) (e₃ : M ⊗[R] A₃ ≃ₗ[R] B₃) :
    M ⊗[R] (A₁ × A₂ × A₃) ≃ₗ[R] B₁ × B₂ × B₃ :=
  (TensorProduct.prodRight R M A₁ (A₂ × A₃)).trans <|
    e₁.prod ((TensorProduct.prodRight R M A₂ A₃).trans (e₂.prod e₃))

private lemma tensorTripleEquiv_tmul {R M A₁ A₂ A₃ B₁ B₂ B₃ : Type}
    [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂] [AddCommGroup B₃] [Module R B₃]
    (e₁ : M ⊗[R] A₁ ≃ₗ[R] B₁) (e₂ : M ⊗[R] A₂ ≃ₗ[R] B₂) (e₃ : M ⊗[R] A₃ ≃ₗ[R] B₃)
    (m : M) (a₁ : A₁) (a₂ : A₂) (a₃ : A₃) :
    tensorTripleEquiv e₁ e₂ e₃ (m ⊗ₜ[R] (a₁, a₂, a₃)) =
      (e₁ (m ⊗ₜ[R] a₁), e₂ (m ⊗ₜ[R] a₂), e₃ (m ⊗ₜ[R] a₃)) := by
  simp only [tensorTripleEquiv, LinearEquiv.trans_apply, TensorProduct.prodRight_tmul,
    LinearEquiv.prod_apply]

private lemma triEvalCross {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module (TriRing k) M]
    {π : TriRing k →+* Polynomial k} {a : k} {ev : TriRing k →+* k}
    (ψ : AlgWrap π ⊗[TriRing k] M ≃ₗ[AlgWrap π] AlgWrap π)
    (η : M ⊗[TriRing k] AlgWrap ev ≃ₗ[TriRing k] AlgWrap ev)
    (hη : ∀ (m : M) (b : AlgWrap π),
      η (m ⊗ₜ[TriRing k] ⟨b.val.eval a⟩) = ⟨(ψ (b ⊗ₜ[TriRing k] m)).val.eval a⟩)
    (m : M) (x : k) :
    η (m ⊗ₜ[TriRing k] ⟨x⟩) = ⟨x * (ψ ((1 : AlgWrap π) ⊗ₜ[TriRing k] m)).val.eval a⟩ := by
  have hsc : (⟨x⟩ : AlgWrap ev) = ⟨(Polynomial.C x).eval a⟩ := by simp
  rw [hsc, hη m ⟨Polynomial.C x⟩, algWrap_tmul_eq_smul (⟨Polynomial.C x⟩ : AlgWrap π) m, ψ.map_smul]
  apply congrArg AlgWrap.mk
  change (Polynomial.C x * (ψ ((1 : AlgWrap π) ⊗ₜ[TriRing k] m)).val).eval a = _
  simp

private lemma triGlue_comm {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module (TriRing k) M]
    (φ₁ : AlgWrap (triProj1 k) ⊗[TriRing k] M ≃ₗ[AlgWrap (triProj1 k)] AlgWrap (triProj1 k))
    (φ₂ : AlgWrap (triProj2 k) ⊗[TriRing k] M ≃ₗ[AlgWrap (triProj2 k)] AlgWrap (triProj2 k))
    (φ₃ : AlgWrap (triProj3 k) ⊗[TriRing k] M ≃ₗ[AlgWrap (triProj3 k)] AlgWrap (triProj3 k))
    (c₁₂ c₁₃ c₂₃ : kˣ)
    (hc₁₂ : ∀ m : M, (φ₁ ((1 : AlgWrap (triProj1 k)) ⊗ₜ[TriRing k] m)).val.eval 0 =
      (c₁₂ : k) * (φ₂ ((1 : AlgWrap (triProj2 k)) ⊗ₜ[TriRing k] m)).val.eval 0)
    (hc₁₃ : ∀ m : M, (φ₁ ((1 : AlgWrap (triProj1 k)) ⊗ₜ[TriRing k] m)).val.eval 1 =
      (c₁₃ : k) * (φ₃ ((1 : AlgWrap (triProj3 k)) ⊗ₜ[TriRing k] m)).val.eval 0)
    (hc₂₃ : ∀ m : M, (φ₂ ((1 : AlgWrap (triProj2 k)) ⊗ₜ[TriRing k] m)).val.eval 1 =
      (c₂₃ : k) * (φ₃ ((1 : AlgWrap (triProj3 k)) ⊗ₜ[TriRing k] m)).val.eval 1)
    (η₁₂ : M ⊗[TriRing k] AlgWrap (triEv12 k) ≃ₗ[TriRing k] AlgWrap (triEv12 k))
    (hη₁₂ : ∀ (m : M) (b : AlgWrap (triProj1 k)),
      η₁₂ (m ⊗ₜ[TriRing k] ⟨b.val.eval 0⟩) = ⟨(φ₁ (b ⊗ₜ[TriRing k] m)).val.eval 0⟩)
    (η₁₃ : M ⊗[TriRing k] AlgWrap (triEv13 k) ≃ₗ[TriRing k] AlgWrap (triEv13 k))
    (hη₁₃ : ∀ (m : M) (b : AlgWrap (triProj1 k)),
      η₁₃ (m ⊗ₜ[TriRing k] ⟨b.val.eval 1⟩) = ⟨(φ₁ (b ⊗ₜ[TriRing k] m)).val.eval 1⟩)
    (η₂₃ : M ⊗[TriRing k] AlgWrap (triEv23 k) ≃ₗ[TriRing k] AlgWrap (triEv23 k))
    (hη₂₃ : ∀ (m : M) (b : AlgWrap (triProj2 k)),
      η₂₃ (m ⊗ₜ[TriRing k] ⟨b.val.eval 1⟩) =
        ⟨((φ₂.trans (algWrapMulUnit (triProj2 k) c₁₂)) (b ⊗ₜ[TriRing k] m)).val.eval 1⟩)
    (eMB : M ⊗[TriRing k] TriBmod k ≃ₗ[TriRing k] TriBmod k)
    (heMB : ∀ (m : M) (b₁ : AlgWrap (triProj1 k)) (b₂ : AlgWrap (triProj2 k)) (b₃ : AlgWrap (triProj3 k)),
      eMB (m ⊗ₜ[TriRing k] (b₁, b₂, b₃)) =
        (φ₁ (b₁ ⊗ₜ[TriRing k] m),
         (φ₂.trans (algWrapMulUnit (triProj2 k) c₁₂)) (b₂ ⊗ₜ[TriRing k] m),
         (φ₃.trans (algWrapMulUnit (triProj3 k) c₁₃)) (b₃ ⊗ₜ[TriRing k] m)))
    (eMK : M ⊗[TriRing k] TriKmod k ≃ₗ[TriRing k] TriKmod k)
    (heMK : ∀ (m : M) (x₁ : AlgWrap (triEv12 k)) (x₂ : AlgWrap (triEv13 k)) (x₃ : AlgWrap (triEv23 k)),
      eMK (m ⊗ₜ[TriRing k] (x₁, x₂, x₃)) =
        (η₁₂ (m ⊗ₜ[TriRing k] x₁), η₁₃ (m ⊗ₜ[TriRing k] x₂), η₂₃ (m ⊗ₜ[TriRing k] x₃))) :
    ∀ u : M ⊗[TriRing k] TriBmod k,
      eMK (((triDeltaBK k).lTensor M) u) =
        (⟨(eMB u).1.val.eval 0 - (eMB u).2.1.val.eval 0⟩,
         ⟨(eMB u).1.val.eval 1 - (eMB u).2.2.val.eval 0⟩,
         ⟨(eMB u).2.1.val.eval 1 - ((c₁₂ * c₂₃ * c₁₃⁻¹ : kˣ) : k) * (eMB u).2.2.val.eval 1⟩) := by
  let ψ₂ := φ₂.trans (algWrapMulUnit (triProj2 k) c₁₂)
  let ψ₃ := φ₃.trans (algWrapMulUnit (triProj3 k) c₁₃)
  intro u
  induction u using TensorProduct.induction_on with
  | zero =>
    rw [LinearMap.map_zero, map_zero, map_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change AlgWrap.mk 0 = _; apply congrArg AlgWrap.mk
      change (0 : k) = Polynomial.eval 0 (0 : Polynomial k) - Polynomial.eval 0 (0 : Polynomial k); simp
    · change AlgWrap.mk 0 = _; apply congrArg AlgWrap.mk
      change (0 : k) = Polynomial.eval 1 (0 : Polynomial k) - Polynomial.eval 0 (0 : Polynomial k); simp
    · change AlgWrap.mk 0 = _; apply congrArg AlgWrap.mk
      change (0 : k) = Polynomial.eval 1 (0 : Polynomial k) -
        ((c₁₂ * c₂₃ * c₁₃⁻¹ : kˣ) : k) * Polynomial.eval 1 (0 : Polynomial k); simp
  | tmul m b =>
    rcases b with ⟨b₁, b₂, b₃⟩
    rw [LinearMap.lTensor_tmul]
    change eMK (m ⊗ₜ[TriRing k] (⟨b₁.val.eval 0 - b₂.val.eval 0⟩,
      ⟨b₁.val.eval 1 - b₃.val.eval 0⟩, ⟨b₂.val.eval 1 - b₃.val.eval 1⟩)) = _
    rw [heMK, heMB]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      have hsub : (⟨b₁.val.eval 0 - b₂.val.eval 0⟩ : AlgWrap (triEv12 k)) =
          ⟨b₁.val.eval 0⟩ - ⟨b₂.val.eval 0⟩ := rfl
      rw [hsub, TensorProduct.tmul_sub, map_sub, hη₁₂ m b₁, triEvalCross φ₁ η₁₂ hη₁₂ m (b₂.val.eval 0)]
      apply congrArg AlgWrap.mk
      change (φ₁ (b₁ ⊗ₜ[TriRing k] m)).val.eval 0 -
          b₂.val.eval 0 * (φ₁ ((1 : AlgWrap (triProj1 k)) ⊗ₜ[TriRing k] m)).val.eval 0 =
        (φ₁ (b₁ ⊗ₜ[TriRing k] m)).val.eval 0 - (ψ₂ (b₂ ⊗ₜ[TriRing k] m)).val.eval 0
      rw [algWrap_tmul_eq_smul b₂ m, ψ₂.map_smul]
      change _ = (φ₁ (b₁ ⊗ₜ[TriRing k] m)).val.eval 0 -
        (b₂.val * (Polynomial.C (c₁₂ : k) * (φ₂ ((1 : AlgWrap (triProj2 k)) ⊗ₜ[TriRing k] m)).val)).eval 0
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hc₁₂ m]
    · dsimp only
      have hsub : (⟨b₁.val.eval 1 - b₃.val.eval 0⟩ : AlgWrap (triEv13 k)) =
          ⟨b₁.val.eval 1⟩ - ⟨b₃.val.eval 0⟩ := rfl
      rw [hsub, TensorProduct.tmul_sub, map_sub, hη₁₃ m b₁, triEvalCross φ₁ η₁₃ hη₁₃ m (b₃.val.eval 0)]
      apply congrArg AlgWrap.mk
      change (φ₁ (b₁ ⊗ₜ[TriRing k] m)).val.eval 1 -
          b₃.val.eval 0 * (φ₁ ((1 : AlgWrap (triProj1 k)) ⊗ₜ[TriRing k] m)).val.eval 1 =
        (φ₁ (b₁ ⊗ₜ[TriRing k] m)).val.eval 1 - (ψ₃ (b₃ ⊗ₜ[TriRing k] m)).val.eval 0
      rw [algWrap_tmul_eq_smul b₃ m, ψ₃.map_smul]
      change _ = (φ₁ (b₁ ⊗ₜ[TriRing k] m)).val.eval 1 -
        (b₃.val * (Polynomial.C (c₁₃ : k) * (φ₃ ((1 : AlgWrap (triProj3 k)) ⊗ₜ[TriRing k] m)).val)).eval 0
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hc₁₃ m]
    · dsimp only
      have hsub : (⟨b₂.val.eval 1 - b₃.val.eval 1⟩ : AlgWrap (triEv23 k)) =
          ⟨b₂.val.eval 1⟩ - ⟨b₃.val.eval 1⟩ := rfl
      rw [hsub, TensorProduct.tmul_sub, map_sub, hη₂₃ m b₂, triEvalCross ψ₂ η₂₃ hη₂₃ m (b₃.val.eval 1)]
      apply congrArg AlgWrap.mk
      change (ψ₂ (b₂ ⊗ₜ[TriRing k] m)).val.eval 1 -
          b₃.val.eval 1 * (ψ₂ ((1 : AlgWrap (triProj2 k)) ⊗ₜ[TriRing k] m)).val.eval 1 =
        (ψ₂ (b₂ ⊗ₜ[TriRing k] m)).val.eval 1 -
          ((c₁₂ * c₂₃ * c₁₃⁻¹ : kˣ) : k) * (ψ₃ (b₃ ⊗ₜ[TriRing k] m)).val.eval 1
      rw [algWrap_tmul_eq_smul b₃ m, ψ₃.map_smul]
      change (ψ₂ (b₂ ⊗ₜ[TriRing k] m)).val.eval 1 -
          b₃.val.eval 1 * (Polynomial.C (c₁₂ : k) * (φ₂ ((1 : AlgWrap (triProj2 k)) ⊗ₜ[TriRing k] m)).val).eval 1 =
        (ψ₂ (b₂ ⊗ₜ[TriRing k] m)).val.eval 1 -
          ((c₁₂ * c₂₃ * c₁₃⁻¹ : kˣ) : k) *
            (b₃.val * (Polynomial.C (c₁₃ : k) * (φ₃ ((1 : AlgWrap (triProj3 k)) ⊗ₜ[TriRing k] m)).val)).eval 1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hc₂₃ m, Units.val_mul]
      have hc13inv : ((c₁₃⁻¹ : kˣ) : k) * (c₁₃ : k) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      linear_combination b₃.val.eval 1 * (c₁₂ : k) * (c₂₃ : k) *
        (φ₃ ((1 : AlgWrap (triProj3 k)) ⊗ₜ[TriRing k] m)).val.eval 1 * hc13inv
  | add u₁ u₂ h₁ h₂ =>
    rw [LinearMap.map_add, map_add, map_add, h₁, h₂]
    refine Prod.ext (congrArg AlgWrap.mk ?_)
      (Prod.ext (congrArg AlgWrap.mk ?_) (congrArg AlgWrap.mk ?_))
    · change _ = ((eMB u₁).1.val + (eMB u₂).1.val).eval 0 - ((eMB u₁).2.1.val + (eMB u₂).2.1.val).eval 0
      simp; ring
    · change _ = ((eMB u₁).1.val + (eMB u₂).1.val).eval 1 - ((eMB u₁).2.2.val + (eMB u₂).2.2.val).eval 0
      simp; ring
    · change _ = ((eMB u₁).2.1.val + (eMB u₂).2.1.val).eval 1 -
        ((c₁₂ * c₂₃ * c₁₃⁻¹ : kˣ) : k) * ((eMB u₁).2.2.val + (eMB u₂).2.2.val).eval 1
      simp; ring

private lemma triIotaAB_one (k : Type) [Field k] :
    triIotaAB k 1 = ((1 : AlgWrap (triProj1 k)), (1 : AlgWrap (triProj2 k)), (1 : AlgWrap (triProj3 k))) := rfl

private def algWrapEvalFun {A S M : Type} [CommRing A] [CommRing S]
    [AddCommGroup M] [Module A M] {f : A →+* S}
    (φ : AlgWrap f ⊗[A] M ≃ₗ[AlgWrap f] AlgWrap f) (c : S) : M → S :=
  fun m => c * (φ ((1 : AlgWrap f) ⊗ₜ[A] m)).val

private lemma algWrapEvalFun_add {A S M : Type} [CommRing A] [CommRing S]
    [AddCommGroup M] [Module A M] {f : A →+* S}
    (φ : AlgWrap f ⊗[A] M ≃ₗ[AlgWrap f] AlgWrap f) (c : S) (m₁ m₂ : M) :
    algWrapEvalFun φ c (m₁ + m₂) = algWrapEvalFun φ c m₁ + algWrapEvalFun φ c m₂ := by
  simp only [algWrapEvalFun, algWrap_eval_add, mul_add]

private lemma algWrapEvalFun_smul {A S M : Type} [CommRing A] [CommRing S]
    [AddCommGroup M] [Module A M] {f : A →+* S}
    (φ : AlgWrap f ⊗[A] M ≃ₗ[AlgWrap f] AlgWrap f) (c : S) (a : A) (m : M) :
    algWrapEvalFun φ c (a • m) = f a * algWrapEvalFun φ c m := by
  simp only [algWrapEvalFun, algWrap_eval_smul]; ring

private def triGlueMapOfFuns {k : Type} [Field k]
    {M : Type} [AddCommGroup M] [Module (TriRing k) M]
    (f₁ f₂ f₃ : M → Polynomial k) (lam : kˣ)
    (h12 : ∀ m, (f₁ m).eval 0 = (f₂ m).eval 0)
    (h13 : ∀ m, (f₁ m).eval 1 = (f₃ m).eval 0)
    (h23 : ∀ m, (f₂ m).eval 1 = (lam : k) * (f₃ m).eval 1)
    (hadd₁ : ∀ m₁ m₂, f₁ (m₁ + m₂) = f₁ m₁ + f₁ m₂)
    (hadd₂ : ∀ m₁ m₂, f₂ (m₁ + m₂) = f₂ m₁ + f₂ m₂)
    (hadd₃ : ∀ m₁ m₂, f₃ (m₁ + m₂) = f₃ m₁ + f₃ m₂)
    (hsmul₁ : ∀ (a : TriRing k) (m : M), f₁ (a • m) = a.val.1 * f₁ m)
    (hsmul₂ : ∀ (a : TriRing k) (m : M), f₂ (a • m) = a.val.2.1 * f₂ m)
    (hsmul₃ : ∀ (a : TriRing k) (m : M), f₃ (a • m) = a.val.2.2 * f₃ m) :
    M →ₗ[TriRing k] MLam lam where
  toFun m := ⟨(f₁ m, f₂ m, f₃ m), h12 m, h13 m, h23 m⟩
  map_add' m₁ m₂ := MLam.ext (Prod.ext (hadd₁ m₁ m₂) (Prod.ext (hadd₂ m₁ m₂) (hadd₃ m₁ m₂)))
  map_smul' a m := MLam.ext (Prod.ext (hsmul₁ a m) (Prod.ext (hsmul₂ a m) (hsmul₃ a m)))

private lemma bijective_of_exact_diagram {R M N B K L : Type}
    [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    [AddCommGroup B] [Module R B]
    [AddCommGroup K] [Module R K]
    [AddCommGroup L] [Module R L]
    (eMN : M ⊗[R] N ≃ₗ[R] R)
    (ι : R →ₗ[R] B) (δ : B →ₗ[R] K)
    (hι_inj : Function.Injective ι) (h_exact : Function.Exact ι δ)
    (eMB : M ⊗[R] B ≃ₗ[R] B) (eMK : M ⊗[R] K ≃ₗ[R] K)
    (Φ : M →ₗ[R] L) (emb : L → B) (δ' : B → K)
    (hemb_zero : emb 0 = 0) (hemb_inj : Function.Injective emb)
    (hcomp : ∀ m : M, eMB ((ι.lTensor M) (m ⊗ₜ[R] (1 : R))) = emb (Φ m))
    (hcomm : ∀ u : M ⊗[R] B, eMK ((δ.lTensor M) u) = δ' (eMB u))
    (hker : ∀ y : L, δ' (emb y) = 0) :
    Function.Bijective Φ := by
  have hιM_inj : Function.Injective (ι.lTensor M) :=
    lTensor_injective_of_invertible eMN hι_inj
  have hM_exact : Function.Exact (ι.lTensor M) (δ.lTensor M) :=
    lTensor_exact_of_invertible eMN h_exact
  constructor
  · rw [injective_iff_map_eq_zero]
    intro m hm
    have h1 : eMB ((ι.lTensor M) (m ⊗ₜ[R] (1 : R))) = 0 := by rw [hcomp m, hm, hemb_zero]
    have h2 : (ι.lTensor M) (m ⊗ₜ[R] (1 : R)) = 0 := eMB.injective (by rw [h1, map_zero])
    have h3 : m ⊗ₜ[R] (1 : R) = 0 := hιM_inj (by rw [h2, map_zero])
    exact (TensorProduct.rid R M).symm.injective (by rw [map_zero]; exact h3)
  · intro y
    let u0 : M ⊗[R] B := eMB.symm (emb y)
    have hδ0 : (δ.lTensor M) u0 = 0 := by
      apply eMK.injective
      rw [map_zero, hcomm u0, eMB.apply_symm_apply, hker y]
    obtain ⟨v, hv⟩ := (hM_exact u0).mp hδ0
    let m : M := TensorProduct.rid R M v
    have hvm : v = m ⊗ₜ[R] (1 : R) := ((TensorProduct.rid R M).symm_apply_apply v).symm
    refine ⟨m, hemb_inj ?_⟩
    rw [← hcomp m, ← hvm, hv, eMB.apply_symm_apply]

private lemma exists_mLam_equiv_of_invertible {k : Type} [Field k]
    {M N : Type} [AddCommGroup M] [Module (TriRing k) M]
    [AddCommGroup N] [Module (TriRing k) N]
    (eMN : M ⊗[TriRing k] N ≃ₗ[TriRing k] TriRing k) :
    ∃ lam : kˣ, Nonempty (M ≃ₗ[TriRing k] MLam lam) := by
  obtain ⟨φ₁⟩ := baseChange_poly_free eMN (triProj1 k)
  obtain ⟨φ₂⟩ := baseChange_poly_free eMN (triProj2 k)
  obtain ⟨φ₃⟩ := baseChange_poly_free eMN (triProj3 k)
  have h12 : (Polynomial.evalRingHom 0).comp (triProj1 k) = (Polynomial.evalRingHom 0).comp (triProj2 k) :=
    RingHom.ext fun a => a.h12
  have h13 : (Polynomial.evalRingHom 1).comp (triProj1 k) = (Polynomial.evalRingHom 0).comp (triProj3 k) :=
    RingHom.ext fun a => a.h13
  have h23 : (Polynomial.evalRingHom 1).comp (triProj2 k) = (Polynomial.evalRingHom 1).comp (triProj3 k) :=
    RingHom.ext fun a => a.h23
  obtain ⟨c₁₂, hc₁₂⟩ := glue_scalar_at_point h12 φ₁ φ₂
  obtain ⟨c₁₃, hc₁₃⟩ := glue_scalar_at_point h13 φ₁ φ₃
  obtain ⟨c₂₃, hc₂₃⟩ := glue_scalar_at_point h23 φ₂ φ₃
  let Φ' : M →ₗ[TriRing k] MLam (c₁₂ * c₂₃ * c₁₃⁻¹) :=
    triGlueMapOfFuns
      (algWrapEvalFun φ₁ 1)
      (algWrapEvalFun φ₂ (Polynomial.C (c₁₂ : k)))
      (algWrapEvalFun φ₃ (Polynomial.C (c₁₃ : k)))
      (c₁₂ * c₂₃ * c₁₃⁻¹)
      (fun m => by simp [algWrapEvalFun, hc₁₂ m])
      (fun m => by simp [algWrapEvalFun, hc₁₃ m])
      (fun m => by
        simp only [algWrapEvalFun, Polynomial.eval_mul, Polynomial.eval_C, hc₂₃ m, Units.val_mul]
        have hc13inv : ((c₁₃⁻¹ : kˣ) : k) * (c₁₃ : k) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        linear_combination -(c₁₂ : k) * (c₂₃ : k) *
          Polynomial.eval 1 (φ₃ (1 ⊗ₜ[TriRing k] m)).val * hc13inv)
      (algWrapEvalFun_add φ₁ 1)
      (algWrapEvalFun_add φ₂ (Polynomial.C (c₁₂ : k)))
      (algWrapEvalFun_add φ₃ (Polynomial.C (c₁₃ : k)))
      (algWrapEvalFun_smul φ₁ 1)
      (algWrapEvalFun_smul φ₂ (Polynomial.C (c₁₂ : k)))
      (algWrapEvalFun_smul φ₃ (Polynomial.C (c₁₃ : k)))
  let ψ₂ := φ₂.trans (algWrapMulUnit (triProj2 k) c₁₂)
  let ψ₃ := φ₃.trans (algWrapMulUnit (triProj3 k) c₁₃)
  let eMB : M ⊗[TriRing k] TriBmod k ≃ₗ[TriRing k] TriBmod k :=
    tensorTripleEquiv
      ((TensorProduct.comm (TriRing k) M (AlgWrap (triProj1 k))).trans (φ₁.restrictScalars (TriRing k)))
      ((TensorProduct.comm (TriRing k) M (AlgWrap (triProj2 k))).trans (ψ₂.restrictScalars (TriRing k)))
      ((TensorProduct.comm (TriRing k) M (AlgWrap (triProj3 k))).trans (ψ₃.restrictScalars (TriRing k)))
  have heMB : ∀ (m : M) (b₁ : AlgWrap (triProj1 k)) (b₂ : AlgWrap (triProj2 k)) (b₃ : AlgWrap (triProj3 k)),
      eMB (m ⊗ₜ[TriRing k] (b₁, b₂, b₃)) =
        (φ₁ (b₁ ⊗ₜ[TriRing k] m), ψ₂ (b₂ ⊗ₜ[TriRing k] m), ψ₃ (b₃ ⊗ₜ[TriRing k] m)) := fun m b₁ b₂ b₃ => by
    rw [tensorTripleEquiv_tmul]
    simp only [LinearEquiv.trans_apply, TensorProduct.comm_tmul, LinearEquiv.restrictScalars_apply]
  obtain ⟨η₁₂, hη₁₂⟩ := baseChange_eval_point (triProj1 k) 0 (triEv12 k) (RingHom.ext fun _ => rfl) φ₁
  obtain ⟨η₁₃, hη₁₃⟩ := baseChange_eval_point (triProj1 k) 1 (triEv13 k) (RingHom.ext fun _ => rfl) φ₁
  obtain ⟨η₂₃, hη₂₃⟩ := baseChange_eval_point (triProj2 k) 1 (triEv23 k) (RingHom.ext fun _ => rfl) ψ₂
  let eMK : M ⊗[TriRing k] TriKmod k ≃ₗ[TriRing k] TriKmod k :=
    tensorTripleEquiv η₁₂ η₁₃ η₂₃
  let emb : MLam (c₁₂ * c₂₃ * c₁₃⁻¹) → TriBmod k :=
    fun y => (⟨y.val.1⟩, ⟨y.val.2.1⟩, ⟨y.val.2.2⟩)
  let δ' : TriBmod k → TriKmod k := fun b =>
    (⟨b.1.val.eval 0 - b.2.1.val.eval 0⟩,
     ⟨b.1.val.eval 1 - b.2.2.val.eval 0⟩,
     ⟨b.2.1.val.eval 1 - ((c₁₂ * c₂₃ * c₁₃⁻¹ : kˣ) : k) * b.2.2.val.eval 1⟩)
  have hΦ'_bij : Function.Bijective Φ' :=
    bijective_of_exact_diagram eMN (triIotaAB k) (triDeltaBK k) (triIotaAB_inj k) (triABK_exact k)
      eMB eMK Φ' emb δ' rfl
      (fun y₁ y₂ h => MLam.ext (Prod.ext (congrArg (fun x : TriBmod k => x.1.val) h)
        (Prod.ext (congrArg (fun x : TriBmod k => x.2.1.val) h)
          (congrArg (fun x : TriBmod k => x.2.2.val) h))))
      (fun m => by
        rw [LinearMap.lTensor_tmul, triIotaAB_one, heMB]
        refine Prod.ext (congrArg AlgWrap.mk (one_mul _).symm)
          (Prod.ext (congrArg AlgWrap.mk rfl) (congrArg AlgWrap.mk rfl)))
      (triGlue_comm φ₁ φ₂ φ₃ c₁₂ c₁₃ c₂₃ hc₁₂ hc₁₃ hc₂₃
        η₁₂ hη₁₂ η₁₃ hη₁₃ η₂₃ hη₂₃ eMB heMB eMK (tensorTripleEquiv_tmul η₁₂ η₁₃ η₂₃))
      (fun y => Prod.ext (congrArg AlgWrap.mk (sub_eq_zero.mpr y.h12))
        (Prod.ext (congrArg AlgWrap.mk (sub_eq_zero.mpr y.h13))
          (congrArg AlgWrap.mk (sub_eq_zero.mpr y.h23))))
  exact ⟨c₁₂ * c₂₃ * c₁₃⁻¹, ⟨LinearEquiv.ofBijective Φ' hΦ'_bij⟩⟩

private lemma phiHom_surjective (k : Type) [Field k] : Function.Surjective (phiHom k) := by
  intro u
  let A := TriRing k
  let M : ModuleCat.{0} A := u.val.out
  let N : ModuleCat.{0} A := u.inv.out
  have hMN_skel : CategoryTheory.toSkeleton (MonoidalCategory.tensorObj M N) =
      CategoryTheory.toSkeleton (ModuleCat.of A A) := by
    rw [Skeleton.toSkeleton_tensorObj]
    have h1 : CategoryTheory.toSkeleton M = u.val := Quotient.out_eq u.val
    have h2 : CategoryTheory.toSkeleton N = u.inv := Quotient.out_eq u.inv
    rw [h1, h2, u.val_inv, Skeleton.one_eq]
    rfl
  rcases Quotient.exact hMN_skel with ⟨isoMN⟩
  let eMN : M ⊗[A] N ≃ₗ[A] A :=
    LinearEquiv.ofLinear isoMN.hom.hom isoMN.inv.hom
      (LinearMap.ext fun x => congrArg (fun f : ModuleCat.of A A ⟶ _ => f.hom x) isoMN.inv_hom_id)
      (LinearMap.ext fun x => congrArg (fun f : MonoidalCategory.tensorObj M N ⟶ _ => f.hom x) isoMN.hom_inv_id)
  obtain ⟨lam, ⟨eΦ⟩⟩ := exists_mLam_equiv_of_invertible eMN
  refine ⟨lam, ?_⟩
  apply Units.ext
  change CategoryTheory.toSkeleton (ModuleCat.of A (MLam lam)) = u.val
  rw [← Quotient.out_eq u.val]
  exact Quotient.sound ⟨eΦ.symm.toModuleIso⟩

private def picTriRingEquiv (k : Type) [Field k] : CommRing.Pic (TriRing k) ≃* kˣ :=
  (MulEquiv.ofBijective (phiHom k) ⟨phiHom_injective k, phiHom_surjective k⟩).symm

end

end FATE_X_91_Helpers

/--
Let $ k $ be a field, $ A := k[x, y]/(xy(x + y - 1)) $, then $ \mathrm{Pic}\ A \cong k^{\\times} $.
-/
theorem pic_three_lines {k : Type} [Field k] : Nonempty <|
    CommRing.Pic (MvPolynomial (Fin 2) k ⧸ Ideal.span ({(X 0) * (X 1) * (X 0 + X 1 - 1)} :
    Set (MvPolynomial (Fin 2) k))) ≃* kˣ := by
  exact ⟨(picEquivOfRingEquiv (triRingEquiv k)).trans (picTriRingEquiv k)⟩
