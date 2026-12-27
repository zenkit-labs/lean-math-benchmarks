import Mathlib

open scoped Polynomial

namespace FateX94

noncomputable section

-- ============================================================
-- Module 1: Unramified Derivations & Jacobian Matrix Identity
-- ============================================================

private structure SqZero (A M : Type) where
  fst : A
  snd : M

@[ext]
private lemma SqZero.ext {A M : Type} {x y : SqZero A M}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp_all

private instance sqZeroZero (A M : Type) [Zero A] [Zero M] : Zero (SqZero A M) := ⟨⟨0, 0⟩⟩
private instance sqZeroOne (A M : Type) [One A] [Zero M] : One (SqZero A M) := ⟨⟨1, 0⟩⟩
private instance sqZeroAdd (A M : Type) [Add A] [Add M] : Add (SqZero A M) :=
  ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private instance sqZeroNeg (A M : Type) [Neg A] [Neg M] : Neg (SqZero A M) :=
  ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
private instance sqZeroSub (A M : Type) [Sub A] [Sub M] : Sub (SqZero A M) :=
  ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private instance sqZeroMul (A M : Type) [Mul A] [Add M] [SMul A M] : Mul (SqZero A M) :=
  ⟨fun x y => ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩⟩

private instance sqZeroCommRing (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] :
    CommRing (SqZero A M) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  add_comm a b := by ext <;> exact add_comm _ _
  left_distrib a b c := by
    ext
    · exact mul_add _ _ _
    · change a.fst • (b.snd + c.snd) + (b.fst + c.fst) • a.snd =
        (a.fst • b.snd + b.fst • a.snd) + (a.fst • c.snd + c.fst • a.snd)
      simp only [smul_add, add_smul]
      abel
  right_distrib a b c := by
    ext
    · exact add_mul _ _ _
    · change (a.fst + b.fst) • c.snd + c.fst • (a.snd + b.snd) =
        (a.fst • c.snd + c.fst • a.snd) + (b.fst • c.snd + c.fst • b.snd)
      simp only [smul_add, add_smul]
      abel
  zero_mul a := by
    ext
    · exact zero_mul _
    · change (0 : A) • a.snd + a.fst • (0 : M) = 0
      simp
  mul_zero a := by
    ext
    · exact mul_zero _
    · change a.fst • (0 : M) + (0 : A) • a.snd = 0
      simp
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · change (a.fst * b.fst) • c.snd + c.fst • (a.fst • b.snd + b.fst • a.snd) =
        a.fst • (b.fst • c.snd + c.fst • b.snd) + (b.fst * c.fst) • a.snd
      simp only [smul_add, smul_smul]
      have hca : c.fst * a.fst = a.fst * c.fst := mul_comm _ _
      have hcb : c.fst * b.fst = b.fst * c.fst := mul_comm _ _
      rw [hca, hcb]
      abel
  one_mul a := by
    ext
    · exact one_mul _
    · change (1 : A) • a.snd + a.fst • (0 : M) = a.snd
      simp
  mul_one a := by
    ext
    · exact mul_one _
    · change a.fst • (0 : M) + (1 : A) • a.snd = a.snd
      simp
  mul_comm a b := by
    ext
    · exact mul_comm _ _
    · change a.fst • b.snd + b.fst • a.snd = b.fst • a.snd + a.fst • b.snd
      exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    ext
    · exact SubNegMonoid.zsmul_succ' n a.fst
    · exact SubNegMonoid.zsmul_succ' n a.snd
  zsmul_neg' n a := by
    ext
    · exact SubNegMonoid.zsmul_neg' n a.fst
    · exact SubNegMonoid.zsmul_neg' n a.snd
  natCast_zero := by
    ext
    · exact Nat.cast_zero
    · rfl
  natCast_succ n := by
    ext
    · exact AddMonoidWithOne.natCast_succ n
    · exact (add_zero 0).symm
  intCast_ofNat n := by
    ext
    · exact AddGroupWithOne.intCast_ofNat n
    · rfl
  intCast_negSucc n := by
    ext
    · exact AddGroupWithOne.intCast_negSucc n
    · exact neg_zero.symm

private lemma unramified_derivation_eq_zero {A : Type} [CommRing A]
    {f : A →+* A} (hf : f.FormallyEtale)
    {M : Type} [AddCommGroup M] [Module A M]
    (D : A → M)
    (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x • D y + y • D x)
    (hfD : ∀ a, D (f a) = 0) :
    ∀ x, D x = 0 := by
  letI algAA : Algebra A A := f.toAlgebra
  haveI hEt : @Algebra.FormallyEtale A _ A _ algAA := hf
  haveI hUnram : @Algebra.FormallyUnramified A A _ _ algAA :=
    @Algebra.FormallyEtale.to_unramified A _ A _ algAA hEt
  let inlSq : A →+* SqZero A M :=
    { toFun := fun x => ⟨x, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by
        ext
        · rfl
        · change (0 : M) = x • (0 : M) + y • (0 : M)
          simp
      map_zero' := rfl
      map_add' := fun x y => by
        ext
        · rfl
        · change (0 : M) = 0 + 0
          simp }
  letI algAB : Algebra A (SqZero A M) := (inlSq.comp f).toAlgebra
  let fstSq : SqZero A M →+* A :=
    { toFun := SqZero.fst
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hnilp : IsNilpotent (RingHom.ker fstSq) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    refine Submodule.smul_induction_on hz ?_ (fun u v hu hv => by rw [hu, hv, add_zero])
    rintro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    ext
    · change x.fst * y.fst = 0
      rw [hx, zero_mul]
    · change x.fst • y.snd + y.fst • x.snd = 0
      rw [hx, hy, zero_smul, zero_smul, add_zero]
  have hD0 : D 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (D 0)).symm)
  have hD1 : D 1 = 0 := by
    rw [← f.map_one]
    exact hfD 1
  let g₁ : @AlgHom A A (SqZero A M) _ _ _ algAA algAB :=
    @AlgHom.mk A A (SqZero A M) _ _ _ algAA algAB inlSq (fun _ => rfl)
  let g₂_ring : A →+* SqZero A M :=
    { toFun := fun x => ⟨x, D x⟩
      map_one' := by ext; rfl; exact hD1
      map_mul' := fun x y => by ext; rfl; exact hmul x y
      map_zero' := by ext; rfl; exact hD0
      map_add' := fun x y => by ext; rfl; exact hadd x y }
  let g₂ : @AlgHom A A (SqZero A M) _ _ _ algAA algAB :=
    @AlgHom.mk A A (SqZero A M) _ _ _ algAA algAB g₂_ring (fun r => by
      change (⟨f r, D (f r)⟩ : SqZero A M) = ⟨f r, 0⟩
      rw [hfD r])
  have heq : g₁ = g₂ :=
    @Algebra.FormallyUnramified.ext' A _ A _ algAA (SqZero A M) _ algAB hUnram A _ fstSq hnilp
      g₁ g₂ (fun _ => rfl)
  intro x
  have hx := congrArg (fun (g : @AlgHom A A (SqZero A M) _ _ _ algAA algAB) => (g x).snd) heq
  exact hx.symm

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

private lemma mem_span_range_fin {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (v : Fin n → M) {x : M} (hx : x ∈ Submodule.span R (Set.range v)) :
    ∃ c : Fin n → R, x = ∑ i : Fin n, c i • v i := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i₀, rfl⟩
    refine ⟨fun i => if i = i₀ then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · exact ⟨fun _ => 0, by simp⟩
  · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨fun i => c₁ i + c₂ i, by simp [add_smul, Finset.sum_add_distrib]⟩
  · rintro a _ _ ⟨c, rfl⟩
    exact ⟨fun i => a * c i, by simp [mul_smul, Finset.smul_sum]⟩

private lemma mem_span_pair_range {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {r s : ℕ} (v₁ : Fin r → M) (v₂ : Fin s → M) {x : M}
    (hx : x ∈ Submodule.span R (Set.range v₁ ∪ Set.range v₂)) :
    ∃ (c₁ : Fin r → R) (c₂ : Fin s → R), x = (∑ i : Fin r, c₁ i • v₁ i) + (∑ j : Fin s, c₂ j • v₂ j) := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ (⟨i₀, rfl⟩ | ⟨j₀, rfl⟩)
    · refine ⟨fun i => if i = i₀ then 1 else 0, fun _ => 0, ?_⟩
      simp only [zero_smul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · refine ⟨fun _ => 0, fun j => if j = j₀ then 1 else 0, ?_⟩
      simp only [zero_smul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
  · exact ⟨fun _ => 0, fun _ => 0, by simp⟩
  · rintro _ _ _ _ ⟨c₁, d₁, rfl⟩ ⟨c₂, d₂, rfl⟩
    refine ⟨fun i => c₁ i + c₂ i, fun j => d₁ j + d₂ j, ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  · rintro a _ _ ⟨c₁, d₁, rfl⟩
    refine ⟨fun i => a * c₁ i, fun j => a * d₁ j, ?_⟩
    simp only [mul_smul, Finset.smul_sum, smul_add]

/-- Clean opaque-parameter helper: if `N ⊆ A^r` contains the gradients of `F i` and of `ker πA`,
then `N` contains every standard basis vector. -/
private lemma unramified_span_grad_mem
    {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {r : ℕ} (πA : MvPolynomial (Fin r) k →+* A) (hπ_surj : Function.Surjective πA)
    (f : A →+* A) (hf : f.FormallyEtale)
    (F : Fin r → MvPolynomial (Fin r) k)
    (hF_comp : ∀ P : MvPolynomial (Fin r) k, πA (MvPolynomial.aeval F P) = f (πA P))
    (N : Submodule A (Fin r → A))
    (hN_F : ∀ i : Fin r, (fun l : Fin r => πA (MvPolynomial.pderiv l (F i))) ∈ N)
    (hN_ker : ∀ P : MvPolynomial (Fin r) k, πA P = 0 →
      (fun l : Fin r => πA (MvPolynomial.pderiv l P)) ∈ N) :
    ∀ m : Fin r, (fun l : Fin r => if m = l then (1 : A) else 0) ∈ N := by
  let Dpoly : MvPolynomial (Fin r) k → ((Fin r → A) ⧸ N) := fun P =>
    Submodule.Quotient.mk (p := N) (fun l => πA (MvPolynomial.pderiv l P))
  have hDpoly_add : ∀ P Q, Dpoly (P + Q) = Dpoly P + Dpoly Q := fun P Q => by
    dsimp only [Dpoly]
    rw [← Submodule.Quotient.mk_add]
    congr 1; ext l
    change πA (MvPolynomial.pderiv l (P + Q)) = πA (MvPolynomial.pderiv l P) + πA (MvPolynomial.pderiv l Q)
    rw [map_add, map_add]
  have hDpoly_mul : ∀ P Q, Dpoly (P * Q) = πA P • Dpoly Q + πA Q • Dpoly P := fun P Q => by
    dsimp only [Dpoly]
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    congr 1; ext l
    change πA (MvPolynomial.pderiv l (P * Q)) =
      πA P * πA (MvPolynomial.pderiv l Q) + πA Q * πA (MvPolynomial.pderiv l P)
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    ring
  have hDpoly_ker : ∀ P, πA P = 0 → Dpoly P = 0 := fun P hP => by
    dsimp only [Dpoly]
    rw [Submodule.Quotient.mk_eq_zero]
    exact hN_ker P hP
  choose σ hσ using hπ_surj
  let D : A → ((Fin r → A) ⧸ N) := fun x => Dpoly (σ x)
  have hD_πA : ∀ P, D (πA P) = Dpoly P := fun P => by
    dsimp only [D]
    have h0 : Dpoly (σ (πA P) - P) = 0 := hDpoly_ker _ (by rw [map_sub, hσ, sub_self])
    have hsplit : σ (πA P) = (σ (πA P) - P) + P := by ring
    rw [hsplit, hDpoly_add, h0, zero_add]
  have hD_add : ∀ x y, D (x + y) = D x + D y := fun x y => by
    conv_lhs => rw [← hσ x, ← hσ y, ← map_add]
    rw [hD_πA, hDpoly_add]
  have hD_mul : ∀ x y, D (x * y) = x • D y + y • D x := fun x y => by
    conv_lhs => rw [← hσ x, ← hσ y, ← map_mul]
    rw [hD_πA, hDpoly_mul, hσ x, hσ y]
  have hD_f : ∀ x, D (f x) = 0 := fun x => by
    rw [← hσ x, ← hF_comp (σ x), hD_πA]
    dsimp only [Dpoly]
    rw [Submodule.Quotient.mk_eq_zero]
    have hvec : (fun l : Fin r => πA (MvPolynomial.pderiv l (MvPolynomial.aeval F (σ x)))) =
        ∑ i : Fin r, πA (MvPolynomial.aeval F (MvPolynomial.pderiv i (σ x))) •
          (fun l : Fin r => πA (MvPolynomial.pderiv l (F i))) := by
      ext l
      rw [pderiv_aeval, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]
      rfl
    rw [hvec]
    exact Submodule.sum_mem N fun i _ => Submodule.smul_mem N _ (hN_F i)
  have hD_zero : ∀ x, D x = 0 :=
    unramified_derivation_eq_zero hf D hD_add hD_mul hD_f
  intro m
  have h0 := hD_zero (πA (MvPolynomial.X m))
  rw [hD_πA] at h0
  dsimp only [Dpoly] at h0
  rw [Submodule.Quotient.mk_eq_zero] at h0
  have hvec_eq : (fun l : Fin r => πA (MvPolynomial.pderiv l (MvPolynomial.X m))) =
      (fun l : Fin r => if m = l then (1 : A) else 0) := by
    ext l
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hlm : l = m
    · subst hlm; simp only [↓reduceIte, map_one]
    · have hml : m ≠ l := Ne.symm hlm
      simp only [hlm, hml, ↓reduceIte, map_zero]
  rwa [← hvec_eq]

/-- Helper to decompose any ideal of `MvPolynomial (Fin r) k` into a `Fin s`-indexed generating family. -/
private lemma exists_fin_ideal_generators {k : Type} [Field k] {r : ℕ}
    (J : Ideal (MvPolynomial (Fin r) k)) :
    ∃ (s : ℕ) (g : Fin s → MvPolynomial (Fin r) k),
      (∀ j : Fin s, g j ∈ J) ∧
      (∀ P ∈ J, ∃ c : Fin s → MvPolynomial (Fin r) k, P = ∑ j : Fin s, c j * g j) := by
  classical
  have hNoeth : IsNoetherianRing (MvPolynomial (Fin r) k) := MvPolynomial.isNoetherianRing
  obtain ⟨SJ, hSJ⟩ := (IsNoetherian.noetherian (R := MvPolynomial (Fin r) k) (M := MvPolynomial (Fin r) k) J)
  let s : ℕ := SJ.card
  let eSJ : Fin s ≃ SJ := (Fintype.equivFinOfCardEq (Fintype.card_coe SJ)).symm
  let g : Fin s → MvPolynomial (Fin r) k := fun j => (eSJ j).1
  have hg_span : Ideal.span (Set.range g) = J := by
    have hrange : Set.range g = (SJ : Set (MvPolynomial (Fin r) k)) := by
      ext P; constructor
      · rintro ⟨j, rfl⟩; exact (eSJ j).2
      · intro hP; exact ⟨eSJ.symm ⟨P, hP⟩, by simp [g]⟩
    rw [hrange]; exact hSJ
  refine ⟨s, g, fun j => ?_, fun P hP => ?_⟩
  · rw [← hg_span]; exact Ideal.subset_span ⟨j, rfl⟩
  · have h1 : P ∈ Submodule.span (MvPolynomial (Fin r) k) (Set.range g) := by
      change P ∈ Ideal.span (Set.range g)
      rw [hg_span]; exact hP
    exact mem_span_range_fin g h1

/-- Extract polynomial presentation and unramified Jacobian Bezout identity over `k`. -/
private lemma extract_jacobian_bezout_identity
    {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {r : ℕ} (a : Fin r → A) (hπ_surj : Function.Surjective (MvPolynomial.aeval (R := k) a))
    (f : A →ₐ[k] A) (hf : f.FormallyEtale)
    (F : Fin r → MvPolynomial (Fin r) k)
    (hF : ∀ i : Fin r, MvPolynomial.aeval a (F i) = f (a i)) :
    ∃ (s : ℕ) (g : Fin s → MvPolynomial (Fin r) k)
      (U : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) k))
      (V : Matrix (Fin r) (Fin s) (MvPolynomial (Fin r) k))
      (C_rem : Fin r → Fin r → Fin s → MvPolynomial (Fin r) k)
      (M_g : Matrix (Fin s) (Fin s) (MvPolynomial (Fin r) k)),
      (∀ j : Fin s, MvPolynomial.aeval a (g j) = 0) ∧
      (∀ j : Fin s, MvPolynomial.aeval F (g j) = ∑ j' : Fin s, M_g j j' * g j') ∧
      (∀ m l : Fin r,
        (∑ i : Fin r, U m i * MvPolynomial.pderiv l (F i)) +
        (∑ j : Fin s, V m j * MvPolynomial.pderiv l (g j)) =
        (if m = l then 1 else 0) + ∑ j : Fin s, C_rem m l j * g j) := by
  classical
  let Jk : Ideal (MvPolynomial (Fin r) k) := RingHom.ker (MvPolynomial.aeval (R := k) a).toRingHom
  obtain ⟨s, g, hg_mem, hmem_Jk⟩ := exists_fin_ideal_generators Jk
  have hg_zero : ∀ j : Fin s, MvPolynomial.aeval a (g j) = 0 := hg_mem
  have hπA_comp : ∀ P : MvPolynomial (Fin r) k,
      MvPolynomial.aeval a (MvPolynomial.aeval F P) = f (MvPolynomial.aeval a P) := by
    intro P
    have heq : (MvPolynomial.aeval a).comp (MvPolynomial.aeval F) = f.comp (MvPolynomial.aeval a) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      exact hF i
    exact AlgHom.congr_fun heq P
  have hgF_mem : ∀ j : Fin s, ∃ c : Fin s → MvPolynomial (Fin r) k,
      MvPolynomial.aeval F (g j) = ∑ j' : Fin s, c j' * g j' := fun j => by
    apply hmem_Jk
    change MvPolynomial.aeval a (MvPolynomial.aeval F (g j)) = 0
    rw [hπA_comp, hg_zero j, map_zero]
  choose M_g hM_g using hgF_mem
  let vF : Fin r → (Fin r → A) := fun i l => MvPolynomial.aeval a (MvPolynomial.pderiv l (F i))
  let vg : Fin s → (Fin r → A) := fun j l => MvPolynomial.aeval a (MvPolynomial.pderiv l (g j))
  let N : Submodule A (Fin r → A) := Submodule.span A (Set.range vF ∪ Set.range vg)
  have hN_F : ∀ i : Fin r, vF i ∈ N := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hN_ker : ∀ P : MvPolynomial (Fin r) k, MvPolynomial.aeval a P = 0 →
      (fun l : Fin r => MvPolynomial.aeval a (MvPolynomial.pderiv l P)) ∈ N := by
    intro P hP
    obtain ⟨c, rfl⟩ := hmem_Jk P hP
    have hvec : (fun l : Fin r => MvPolynomial.aeval a (MvPolynomial.pderiv l (∑ j : Fin s, c j * g j))) =
        ∑ j : Fin s, (MvPolynomial.aeval a (c j)) • vg j := by
      ext l
      rw [map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hg_zero j, mul_zero, zero_add]
      rfl
    rw [hvec]
    exact Submodule.sum_mem N fun j _ => Submodule.smul_mem N _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
  have hbasis := unramified_span_grad_mem (MvPolynomial.aeval a).toRingHom hπ_surj
    f.toRingHom hf F hπA_comp N hN_F hN_ker
  have hdecomp : ∀ m : Fin r, ∃ (c₁ : Fin r → A) (c₂ : Fin s → A),
      (fun l : Fin r => if m = l then (1 : A) else 0) =
        (∑ i : Fin r, c₁ i • vF i) + (∑ j : Fin s, c₂ j • vg j) :=
    fun m => mem_span_pair_range vF vg (hbasis m)
  choose c₁ hdecomp₂ using hdecomp
  choose c₂ hc₁₂ using hdecomp₂
  choose σ hσ using hπ_surj
  let U : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) k) := fun m i => σ (c₁ m i)
  let V : Matrix (Fin r) (Fin s) (MvPolynomial (Fin r) k) := fun m j => σ (c₂ m j)
  have hrem : ∀ m l : Fin r, ∃ c : Fin s → MvPolynomial (Fin r) k,
      ((∑ i : Fin r, U m i * MvPolynomial.pderiv l (F i)) +
       (∑ j : Fin s, V m j * MvPolynomial.pderiv l (g j)) -
       (if m = l then 1 else 0)) = ∑ j : Fin s, c j * g j := by
    intro m l
    apply hmem_Jk
    change MvPolynomial.aeval a _ = 0
    rw [map_sub, map_add, map_sum, map_sum]
    have hsum1 : (∑ i : Fin r, MvPolynomial.aeval a (U m i * MvPolynomial.pderiv l (F i))) =
        ∑ i : Fin r, c₁ m i * vF i l :=
      Finset.sum_congr rfl fun i _ => by rw [map_mul, hσ]
    have hsum2 : (∑ j : Fin s, MvPolynomial.aeval a (V m j * MvPolynomial.pderiv l (g j))) =
        ∑ j : Fin s, c₂ m j * vg j l :=
      Finset.sum_congr rfl fun j _ => by rw [map_mul, hσ]
    rw [hsum1, hsum2]
    have h1 := congrFun (hc₁₂ m) l
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply] at h1
    change (if m = l then (1 : A) else 0) =
      (∑ i : Fin r, c₁ m i * vF i l) + (∑ j : Fin s, c₂ m j * vg j l) at h1
    have hite : MvPolynomial.aeval a (if m = l then (1 : MvPolynomial (Fin r) k) else 0) =
        (if m = l then (1 : A) else 0) := by split_ifs <;> simp
    rw [hite, h1, sub_self]
  choose C_rem hC_rem using hrem
  refine ⟨s, g, U, V, C_rem, M_g, hg_zero, hM_g, fun m l => ?_⟩
  linear_combination hC_rem m l

-- ============================================================
-- Module 2: Schur's Theorem & Cassels's Embedding into ℤ_[p] (p ≥ 3)
-- ============================================================

private lemma schur_prime_divisor (q : ℤ[X]) (hq : 1 ≤ q.natDegree) (B : ℕ) :
    ∃ (p : ℕ), p.Prime ∧ B < p ∧ ∃ m : ℤ, (p : ℤ) ∣ q.eval m := by
  by_cases h0 : q.eval 0 = 0
  · obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
    exact ⟨p, hp, by omega, 0, by simp [h0]⟩
  · let c : ℤ := q.eval 0
    have hc : c ≠ 0 := h0
    let F : ℕ := B.factorial
    have hF_pos : 0 < F := Nat.factorial_pos B
    let N : ℤ := (F : ℤ) * c
    have hN : N ≠ 0 := mul_ne_zero (by exact_mod_cast hF_pos.ne') hc
    have hX_dvd : Polynomial.X ∣ (q - Polynomial.C c) := by
      have h1 : Polynomial.X - Polynomial.C (0 : ℤ) ∣ (q - Polynomial.C c) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C]
        exact sub_self _
      simpa using h1
    rcases hX_dvd with ⟨g, hg⟩
    have hq_eq : ∀ z : ℤ, q.eval z = c + z * g.eval z := by
      intro z
      have h1 := congrArg (Polynomial.eval z) hg
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at h1
      linarith
    let qN : ℤ[X] := q.comp (Polynomial.C N * Polynomial.X)
    have hqN_deg : qN.natDegree = q.natDegree := by
      have hdeg1 : (Polynomial.C N * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul hN, Polynomial.natDegree_X]
      rw [Polynomial.natDegree_comp, hdeg1, mul_one]
    have hex_k : ∃ k : ℤ, q.eval (N * k) ≠ 0 ∧ q.eval (N * k) ≠ c ∧ q.eval (N * k) ≠ -c := by
      let r₁ : ℤ[X] := qN
      let r₂ : ℤ[X] := qN - Polynomial.C c
      let r₃ : ℤ[X] := qN + Polynomial.C c
      have hr₁ : r₁ ≠ 0 := by
        intro h; dsimp only [r₁] at h; rw [h, Polynomial.natDegree_zero] at hqN_deg; omega
      have hr₂ : r₂ ≠ 0 := by
        intro h
        have hdeg : qN.natDegree = (Polynomial.C c).natDegree := by
          rw [show qN = Polynomial.C c from sub_eq_zero.mp h]
        rw [hqN_deg, Polynomial.natDegree_C] at hdeg; omega
      have hr₃ : r₃ ≠ 0 := by
        intro h
        have hdeg : qN.natDegree = (Polynomial.C (-c)).natDegree := by
          rw [show qN = Polynomial.C (-c) from by
            rw [map_neg]; exact eq_neg_of_add_eq_zero_left h]
        rw [hqN_deg, Polynomial.natDegree_C] at hdeg; omega
      let bad : Finset ℤ := r₁.roots.toFinset ∪ r₂.roots.toFinset ∪ r₃.roots.toFinset
      obtain ⟨k, hk⟩ := Infinite.exists_not_mem_finset bad
      refine ⟨k, ?_, ?_, ?_⟩
      · intro h
        apply hk
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hr₁, Polynomial.IsRoot.def]
        simpa [r₁, qN, Polynomial.eval_comp] using h
      · intro h
        apply hk
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hr₂, Polynomial.IsRoot.def]
        simpa [r₂, qN, Polynomial.eval_comp, sub_eq_zero] using h
      · intro h
        apply hk
        refine Finset.mem_union_right _ ?_
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hr₃, Polynomial.IsRoot.def]
        simp only [r₃, qN, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        linarith
    obtain ⟨k, hk0, hkc, hknc⟩ := hex_k
    let h : ℤ := 1 + (F : ℤ) * k * g.eval (N * k)
    have hqNk : q.eval (N * k) = c * h := by
      rw [hq_eq (N * k)]
      dsimp only [N, h]
      ring
    have hh_ne : h ≠ 0 ∧ h ≠ 1 ∧ h ≠ -1 := by
      refine ⟨?_, ?_, ?_⟩
      · intro hh; rw [hh, mul_zero] at hqNk; exact hk0 hqNk
      · intro hh; rw [hh, mul_one] at hqNk; exact hkc hqNk
      · intro hh; rw [hh, mul_neg_one] at hqNk; exact hknc hqNk
    have hnat_ge : 2 ≤ h.natAbs := by
      rcases hh_ne with ⟨h0', h1', hm1'⟩
      omega
    let p : ℕ := h.natAbs.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_nat : p ∣ h.natAbs := Nat.minFac_dvd h.natAbs
    have hp_dvd_h : (p : ℤ) ∣ h := Int.natCast_dvd.mpr hp_dvd_nat
    have hp_gt : B < p := by
      by_contra hnot
      have hle : p ≤ B := not_lt.mp hnot
      have hp_dvd_F : p ∣ F := Nat.dvd_factorial hp_prime.pos hle
      have hp_dvd_F' : (p : ℤ) ∣ (F : ℤ) * k * g.eval (N * k) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp_dvd_F) k) _
      have hp_dvd_1 : (p : ℤ) ∣ 1 := by
        have h1 : (1 : ℤ) = h - (F : ℤ) * k * g.eval (N * k) := by dsimp only [h]; ring
        rw [h1]
        exact dvd_sub hp_dvd_h hp_dvd_F'
      have hp_le_1 : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one (Int.natCast_dvd_natCast.mp hp_dvd_1)
      exact absurd hp_prime.two_le (by omega)
    exact ⟨p, hp_prime, hp_gt, N * k, hqNk ▸ dvd_mul_of_dvd_right hp_dvd_h c⟩

private lemma countable_finsupp {α β : Type} [Countable α] [Countable β] [Zero β] :
    Countable (α →₀ β) := by
  classical
  let f : (α →₀ β) → Finset (α × β) := fun g => g.support.image (fun a => (a, g a))
  have hinj : Function.Injective f := by
    intro g₁ g₂ h
    ext a
    by_cases h1 : a ∈ g₁.support
    · have hmem : (a, g₁ a) ∈ f g₂ := h ▸ Finset.mem_image_of_mem _ h1
      rcases Finset.mem_image.mp hmem with ⟨a', _, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, hg⟩
      exact hg.symm
    · have hg1 : g₁ a = 0 := Finsupp.not_mem_support_iff.mp h1
      by_contra hne
      have h2 : a ∈ g₂.support := Finsupp.mem_support_iff.mpr (by rw [← hg1]; exact Ne.symm hne)
      have hmem : (a, g₂ a) ∈ f g₁ := h.symm ▸ Finset.mem_image_of_mem _ h2
      rcases Finset.mem_image.mp hmem with ⟨a', ha', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, _⟩
      exact h1 ha'
  exact hinj.countable

private lemma countable_polynomial {E : Type} [Semiring E] [Countable E] : Countable E[X] := by
  haveI : Countable (ℕ →₀ E) := countable_finsupp
  let toF : E[X] → (ℕ →₀ E) := fun p => p.toFinsupp
  have hinj : Function.Injective toF := fun _ _ h => Polynomial.toFinsupp_injective h
  exact hinj.countable

private lemma countable_mvPolynomial_fin (m : ℕ) : Countable (MvPolynomial (Fin m) ℚ) := by
  haveI : Countable (Fin m →₀ ℕ) := countable_finsupp
  exact countable_finsupp

private lemma padicInt_norm_sub_le_max {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa only [norm_neg] using PadicInt.nonarchimedean x (-y)

private lemma padicInt_uncountable (p : ℕ) [Fact p.Prime] : Uncountable ℤ_[p] := by
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  let term : (ℕ → Bool) → ℕ → ℤ_[p] := fun b k =>
    if b k then (p : ℤ_[p]) ^ k else 0
  have hnorm_term : ∀ b k, ‖term b k‖ ≤ ((p : ℝ)⁻¹) ^ k := by
    intro b k
    dsimp only [term]
    split_ifs
    · rw [PadicInt.norm_pow, PadicInt.norm_p]
    · rw [norm_zero]; exact pow_nonneg hpinv_pos.le k
  have hsumm : ∀ b : ℕ → Bool, Summable (term b) := fun b =>
    Summable.of_norm_bounded (fun k => ((p : ℝ)⁻¹) ^ k)
      (summable_geometric_of_lt_one hpinv_pos.le hpinv_lt1)
      (hnorm_term b)
  let φ : (ℕ → Bool) → ℤ_[p] := fun b => ∑' k, term b k
  have hinj : Function.Injective φ := by
    intro b₁ b₂ heq
    by_contra hne
    have hex : ∃ k : ℕ, b₁ k ≠ b₂ k := by
      by_contra hnot
      apply hne
      funext k
      by_contra hk
      exact hnot ⟨k, hk⟩
    classical
    let n : ℕ := Nat.find hex
    have hn_ne : b₁ n ≠ b₂ n := Nat.find_spec hex
    have hlt_eq : ∀ k < n, b₁ k = b₂ k := fun k hk => by
      by_contra hk_ne
      exact Nat.find_min hex hk hk_ne
    have hsplit := (hsumm b₁).sub (hsumm b₂)
    have hsub : ∑' k, (term b₁ k - term b₂ k) = 0 := by
      rw [tsum_sub (hsumm b₁) (hsumm b₂), sub_eq_zero]
      exact heq
    have hsum_eq := sum_add_tsum_nat_add (n + 1) hsplit
    rw [hsub] at hsum_eq
    have hhead : ∑ i ∈ Finset.range (n + 1), (term b₁ i - term b₂ i) = term b₁ n - term b₂ n := by
      rw [Finset.sum_range_succ]
      have hprev : ∑ i ∈ Finset.range n, (term b₁ i - term b₂ i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi' : i < n := Finset.mem_range.mp hi
          dsimp only [term]; rw [hlt_eq i hi', sub_self]
      rw [hprev, zero_add]
    rw [hhead] at hsum_eq
    have hnorm_head : ‖term b₁ n - term b₂ n‖ = ((p : ℝ)⁻¹) ^ n := by
      dsimp only [term]
      cases hb1 : b₁ n <;> cases hb2 : b₂ n
      · exact absurd (hb1.trans hb2.symm) hn_ne
      · rw [if_neg (by decide), if_pos rfl, zero_sub, norm_neg, PadicInt.norm_pow, PadicInt.norm_p]
      · rw [if_pos rfl, if_neg (by decide), sub_zero, PadicInt.norm_pow, PadicInt.norm_p]
      · exact absurd (hb1.trans hb2.symm) hn_ne
    have htail_eq : term b₁ n - term b₂ n = -(∑' i, (term b₁ (i + (n + 1)) - term b₂ (i + (n + 1)))) :=
      eq_neg_of_add_eq_zero_left hsum_eq
    have htail_le : ‖∑' i, (term b₁ (i + (n + 1)) - term b₂ (i + (n + 1)))‖ ≤ ((p : ℝ)⁻¹) ^ (n + 1) := by
      have ht_summ : Summable (fun i => term b₁ (i + (n + 1)) - term b₂ (i + (n + 1))) :=
        hsplit.comp_injective (add_left_injective (n + 1))
      have htend : Filter.Tendsto (fun N => ‖∑ i ∈ Finset.range N, (term b₁ (i + (n + 1)) - term b₂ (i + (n + 1)))‖)
          Filter.atTop (nhds ‖∑' i, (term b₁ (i + (n + 1)) - term b₂ (i + (n + 1)))‖) :=
        (continuous_norm.tendsto _).comp ht_summ.hasSum.tendsto_sum_nat
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
      induction N with
      | zero => rw [Finset.range_zero, Finset.sum_empty, norm_zero]; exact pow_nonneg hpinv_pos.le _
      | succ M ih =>
        rw [Finset.sum_range_succ]
        refine le_trans (PadicInt.nonarchimedean _ _) (max_le ih ?_)
        have hstep_b : ∀ b : ℕ → Bool, ‖term b (M + (n + 1))‖ ≤ ((p : ℝ)⁻¹) ^ (n + 1) := fun b =>
          le_trans (hnorm_term b (M + (n + 1)))
            (pow_le_pow_of_le_one hpinv_pos.le hpinv_lt1.le (Nat.le_add_left _ _))
        exact le_trans (padicInt_norm_sub_le_max _ _) (max_le (hstep_b b₁) (hstep_b b₂))
    have hcontr : ((p : ℝ)⁻¹) ^ n ≤ ((p : ℝ)⁻¹) ^ (n + 1) := by
      rw [← hnorm_head, htail_eq, norm_neg]
      exact htail_le
    have hstrict : ((p : ℝ)⁻¹) ^ (n + 1) < ((p : ℝ)⁻¹) ^ n := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hpinv_pos n) hpinv_lt1
    linarith
  haveI : Uncountable (ℕ → Bool) := by
    rw [uncountable_iff_not_countable]
    intro hcnt
    haveI : Countable (ℕ → Bool) := hcnt
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    let g : ℕ → Bool := fun n => !(f n n)
    obtain ⟨n, hn⟩ := hf g
    have h1 := congrFun hn n
    dsimp only [g] at h1
    cases h : f n n <;> simp [h] at h1
  exact hinj.uncountable

private lemma countable_intermediateField_adjoin_fin {L : Type} [Field L] [Algebra ℚ L]
    {m : ℕ} (t : Fin m → L) : Countable (IntermediateField.adjoin ℚ (Set.range t)) := by
  let E := IntermediateField.adjoin ℚ (Set.range t)
  let A := Algebra.adjoin ℚ (Set.range t)
  haveI : Countable (MvPolynomial (Fin m) ℚ) := countable_mvPolynomial_fin m
  have hA_cnt : Countable A := by
    let f : MvPolynomial (Fin m) ℚ → A := fun P =>
      ⟨MvPolynomial.aeval t P, by
        change MvPolynomial.aeval t P ∈ Algebra.adjoin ℚ (Set.range t)
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨P, rfl⟩⟩
    have hf_surj : Function.Surjective f := by
      rintro ⟨x, hx⟩
      change x ∈ Algebra.adjoin ℚ (Set.range t) at hx
      rw [Algebra.adjoin_range_eq_range_aeval] at hx
      rcases hx with ⟨P, rfl⟩
      exact ⟨P, rfl⟩
    exact hf_surj.countable
  let S : Set L := { x | ∃ a b : A, (b : L) ≠ 0 ∧ x = (a : L) / (b : L) }
  have hS_sub : (E : Set L) ⊆ S := by
    let K : IntermediateField ℚ L :=
      { carrier := S
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by push_cast; ring⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
            push_cast; field_simp⟩
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro _ ⟨a, b, hb, rfl⟩
          by_cases ha : (a : L) = 0
          · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
          · exact ⟨b, a, ha, by field_simp⟩
        algebraMap_mem' := fun q =>
          ⟨⟨algebraMap ℚ L q, Subalgebra.algebraMap_mem A q⟩, 1, one_ne_zero, by simp⟩ }
    have hle : E ≤ K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show t i ∈ S
      exact ⟨⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, 1, one_ne_zero, by simp⟩
    exact fun x hx => hle hx
  have hS_cnt : S.Countable := by
    let g : A × A → L := fun p => (p.1 : L) / (p.2 : L)
    have hsub : S ⊆ Set.range g := by
      rintro _ ⟨a, b, _, rfl⟩
      exact ⟨(a, b), rfl⟩
    exact (Set.countable_range g).mono hsub
  exact (hS_cnt.mono hS_sub).to_subtype

private lemma countable_algebraic_over_countable {E L : Type} [Field E] [Field L] [Algebra E L]
    [Countable E] : ({ x : L | IsAlgebraic E x }).Countable := by
  classical
  haveI : Countable E[X] := countable_polynomial
  have hsub : { x : L | IsAlgebraic E x } ⊆
      ⋃ (p : { p : E[X] // p ≠ 0 }), { x : L | Polynomial.aeval x p.1 = 0 } := by
    intro x hx
    rcases hx with ⟨p, hp, hpx⟩
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpx⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun ⟨p, hp⟩ => ?_)
  have hfin : ({ x : L | Polynomial.aeval x p = 0 }).Finite := by
    have hmap : p.map (algebraMap E L) ≠ 0 := Polynomial.map_ne_zero hp
    have hsub' : { x : L | Polynomial.aeval x p = 0 } ⊆ ((p.map (algebraMap E L)).roots.toFinset : Set L) := by
      intro x hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap,
          Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      exact hx
    exact (Finset.finite_toSet _).subset hsub'
  exact hfin.countable

private lemma eval_finSuccEquiv_aeval {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
    {m : ℕ} (x₀ : L) (t₀ : Fin m → L) (S : MvPolynomial (Fin (m + 1)) K) :
    ((MvPolynomial.finSuccEquiv K m S).map (MvPolynomial.aeval t₀).toRingHom).eval x₀ =
      MvPolynomial.aeval (Fin.cons x₀ t₀) S := by
  induction S using MvPolynomial.induction_on with
  | h_C a =>
    have hC : MvPolynomial.finSuccEquiv K m (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m) K),
          Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Algebra.id.map_eq_id, RingHom.id_apply]
    rw [hC, Polynomial.map_C, Polynomial.eval_C]
    simp
  | h_add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
  | h_X p₁ j ih =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, ih]
    congr 1
    refine Fin.cases ?_ ?_ j
    · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
          MvPolynomial.aeval_X, Fin.cons_zero]
    · intro l
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C,
          MvPolynomial.aeval_X, Fin.cons_succ]
      simp

private lemma exists_algIndep_close_fin (p : ℕ) [Fact p.Prime] :
    ∀ (m : ℕ) (c : Fin m → ℤ),
      ∃ t : Fin m → ℤ_[p],
        (∀ i, ‖t i - (c i : ℤ_[p])‖ < 1) ∧
        AlgebraicIndependent ℚ (fun i => (t i : ℚ_[p]))
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, by
      rw [algebraicIndependent_iff_injective_aeval]
      intro P Q hPQ
      have hconst : ∀ R : MvPolynomial (Fin 0) ℚ, R = MvPolynomial.C (MvPolynomial.eval Fin.elim0 R) := by
        intro R
        apply MvPolynomial.ext; intro d
        have hd : d = 0 := by ext i; exact i.elim0
        subst hd
        rw [MvPolynomial.eval_eq', Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; exfalso; apply hb; ext i; exact i.elim0
        · intro h0; simp [MvPolynomial.not_mem_support_iff.mp h0]
      rw [hconst P, hconst Q] at hPQ ⊢
      simp only [MvPolynomial.aeval_C] at hPQ
      exact congrArg MvPolynomial.C ((algebraMap ℚ ℚ_[p]).injective hPQ)⟩
  | m + 1, c => by
    obtain ⟨t₀, ht₀_close, ht₀_ind⟩ := exists_algIndep_close_fin p m (fun i => c i.succ)
    let E := IntermediateField.adjoin ℚ (Set.range (fun i : Fin m => (t₀ i : ℚ_[p])))
    haveI : Countable E := countable_intermediateField_adjoin_fin (fun i : Fin m => (t₀ i : ℚ_[p]))
    have halg_cnt : ({ x : ℚ_[p] | IsAlgebraic E x }).Countable :=
      countable_algebraic_over_countable
    let cosetMap : ℤ_[p] → ℚ_[p] := fun z => ((c 0 : ℤ_[p]) + (p : ℤ_[p]) * z : ℤ_[p])
    have hcoset_inj : Function.Injective cosetMap := by
      intro z₁ z₂ h
      have h' : (c 0 : ℤ_[p]) + (p : ℤ_[p]) * z₁ = (c 0 : ℤ_[p]) + (p : ℤ_[p]) * z₂ :=
        PadicInt.ext h
      have h'' : (p : ℤ_[p]) * z₁ = (p : ℤ_[p]) * z₂ := add_left_cancel h'
      have hp0 : (p : ℤ_[p]) ≠ 0 := by
        intro h0
        have := congrArg norm h0
        rw [PadicInt.norm_p, norm_zero] at this
        have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
        linarith
      exact mul_left_cancel₀ hp0 h''
    haveI hunc : Uncountable ℤ_[p] := padicInt_uncountable p
    have hnot_sub : ¬ Set.range cosetMap ⊆ { x : ℚ_[p] | IsAlgebraic E x } := by
      intro hsub
      have hcnt : (Set.range cosetMap).Countable := halg_cnt.mono hsub
      haveI : Countable (Set.range cosetMap) := hcnt.to_subtype
      let g : ℤ_[p] → Set.range cosetMap := fun z => ⟨cosetMap z, ⟨z, rfl⟩⟩
      have hg_inj : Function.Injective g := fun a b h =>
        hcoset_inj (congrArg (fun x : Set.range cosetMap => (x : ℚ_[p])) h)
      have hcntZ : Countable ℤ_[p] := hg_inj.countable
      exact not_countable hcntZ
    obtain ⟨_, ⟨z, rfl⟩, hz_trans⟩ := Set.not_subset.mp hnot_sub
    let x₀ : ℤ_[p] := (c 0 : ℤ_[p]) + (p : ℤ_[p]) * z
    let t : Fin (m + 1) → ℤ_[p] := Fin.cons x₀ t₀
    refine ⟨t, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [t, Fin.cons_zero, x₀, add_sub_cancel_left, PadicInt.norm_mul, PadicInt.norm_p]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
        exact lt_of_le_of_lt (mul_le_of_le_one_right (inv_nonneg.mpr hp_pos.le) (PadicInt.norm_le_one z)) hp1
      · intro j
        simpa [t] using ht₀_close j
    · rw [algebraicIndependent_iff_injective_aeval]
      intro P Q hPQ
      suffices hzero : ∀ R : MvPolynomial (Fin (m + 1)) ℚ,
          MvPolynomial.aeval (fun i => (t i : ℚ_[p])) R = 0 → R = 0 by
        exact sub_eq_zero.mp (hzero (P - Q) (by rw [map_sub, hPQ, sub_self]))
      intro R hR
      let R' : Polynomial (MvPolynomial (Fin m) ℚ) := MvPolynomial.finSuccEquiv ℚ m R
      have ht_cons : (fun i : Fin (m + 1) => (t i : ℚ_[p])) =
          Fin.cons (x₀ : ℚ_[p]) (fun i : Fin m => (t₀ i : ℚ_[p])) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [t]
      have hR_eval : (R'.map (MvPolynomial.aeval (fun i => (t₀ i : ℚ_[p]))).toRingHom).eval (x₀ : ℚ_[p]) = 0 := by
        rw [eval_finSuccEquiv_aeval, ← ht_cons, hR]
      let evE : MvPolynomial (Fin m) ℚ →+* E :=
        (MvPolynomial.aeval (fun i : Fin m => (⟨(t₀ i : ℚ_[p]),
          IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : E))).toRingHom
      have hevE_val : ∀ S : MvPolynomial (Fin m) ℚ,
          (evE S : ℚ_[p]) = MvPolynomial.aeval (fun i => (t₀ i : ℚ_[p])) S := by
        intro S
        induction S using MvPolynomial.induction_on with
        | h_C a => simp [evE]
        | h_add p₁ p₂ ih₁ ih₂ =>
          rw [map_add, map_add]
          change (evE p₁ : ℚ_[p]) + (evE p₂ : ℚ_[p]) = _
          rw [ih₁, ih₂]
        | h_X p₁ j ih =>
          rw [map_mul, map_mul]
          change (evE p₁ : ℚ_[p]) * (evE (MvPolynomial.X j) : ℚ_[p]) = _
          rw [ih]; simp [evE]
      let RE : E[X] := R'.map evE
      have hRE_eval : Polynomial.aeval (x₀ : ℚ_[p]) RE = 0 := by
        have hmap : RE.map (algebraMap E ℚ_[p]) =
            R'.map (MvPolynomial.aeval (fun i => (t₀ i : ℚ_[p]))).toRingHom := by
          rw [Polynomial.map_map]
          congr 1
          exact RingHom.ext hevE_val
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap]
        exact hR_eval
      have hRE_zero : RE = 0 := by
        by_contra hRE_ne
        exact hz_trans ⟨RE, hRE_ne, hRE_eval⟩
      have hR'_zero : R' = 0 := by
        have hevE_inj : Function.Injective evE := by
          intro a b hab
          have hab' : MvPolynomial.aeval (fun i => (t₀ i : ℚ_[p])) a =
              MvPolynomial.aeval (fun i => (t₀ i : ℚ_[p])) b := by
            rw [← hevE_val a, ← hevE_val b]
            exact congrArg Subtype.val hab
          exact (algebraicIndependent_iff_injective_aeval.mp ht₀_ind) hab'
        apply Polynomial.map_injective evE hevE_inj
        rw [Polynomial.map_zero]
        exact hRE_zero
      apply (MvPolynomial.finSuccEquiv ℚ m).injective
      rw [map_zero]
      exact hR'_zero

private lemma eval_finSuccEquiv_eq {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℤ) (a : ℤ) (c₀ : Fin m → ℤ) :
    MvPolynomial.eval (Fin.cons a c₀) P = ((MvPolynomial.finSuccEquiv ℤ m P).map (MvPolynomial.eval c₀)).eval a := by
  induction P using MvPolynomial.induction_on with
  | h_C r =>
    have hC : MvPolynomial.finSuccEquiv ℤ m (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply ℤ (MvPolynomial (Fin m) ℤ),
          Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Algebra.id.map_eq_id, RingHom.id_apply]
    rw [MvPolynomial.eval_C, hC, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_C]
  | h_add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂]
  | h_X p₁ j ih =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih]
    congr 1
    refine Fin.cases ?_ ?_ j
    · rw [MvPolynomial.eval_X, Fin.cons_zero, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X]
    · intro l
      rw [MvPolynomial.eval_X, Fin.cons_succ, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_X]

private lemma exists_eval_ne_zero_fin :
    ∀ (m : ℕ) (P : MvPolynomial (Fin m) ℤ), P ≠ 0 → ∃ c : Fin m → ℤ, MvPolynomial.eval c P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hP
    apply MvPolynomial.ext; intro d
    have hd : d = 0 := by ext i; exact i.elim0
    subst hd
    have hev : MvPolynomial.eval Fin.elim0 P = MvPolynomial.coeff 0 P := by
      rw [MvPolynomial.eval_eq', Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; exfalso; apply hb; ext i; exact i.elim0
      · intro hns; simp [MvPolynomial.not_mem_support_iff.mp hns]
    simpa [hev] using h0
  | m + 1, P, hP => by
    let Q : Polynomial (MvPolynomial (Fin m) ℤ) := MvPolynomial.finSuccEquiv ℤ m P
    have hQ : Q ≠ 0 := fun h => hP <| by
      apply (MvPolynomial.finSuccEquiv ℤ m).injective
      rw [map_zero]; exact h
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    obtain ⟨c₀, hc₀⟩ := exists_eval_ne_zero_fin m Q.leadingCoeff hlc
    let q : ℤ[X] := Q.map (MvPolynomial.eval c₀)
    have hq_ne : q ≠ 0 := by
      intro h0
      have := congrArg (fun r : ℤ[X] => r.coeff Q.natDegree) h0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hc₀ this
    obtain ⟨a, ha⟩ := Infinite.exists_not_mem_finset q.roots.toFinset
    have hqa : q.eval a ≠ 0 := by
      intro h0
      apply ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
      exact h0
    refine ⟨Fin.cons a c₀, ?_⟩
    rw [eval_finSuccEquiv_eq]
    exact hqa

private lemma mvPoly_rat_clear_den {m : ℕ} (P : MvPolynomial (Fin m) ℚ) :
    ∃ (d : ℕ) (P' : MvPolynomial (Fin m) ℤ), d ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) P' = MvPolynomial.C (d : ℚ) * P := by
  classical
  let d : ℕ := ∏ s ∈ P.support, (P.coeff s).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => (P.coeff s).den_nz
  let P' : MvPolynomial (Fin m) ℤ :=
    ∑ s ∈ P.support, MvPolynomial.monomial s
      ((P.coeff s).num * ((∏ t ∈ P.support.erase s, (P.coeff t).den : ℕ) : ℤ))
  refine ⟨d, P', hd, ?_⟩
  apply MvPolynomial.ext; intro s
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  dsimp only [P']
  rw [MvPolynomial.coeff_sum]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single_of_mem s hs]
    · simp only [MvPolynomial.coeff_monomial, if_pos rfl]
      change (((P.coeff s).num * ((∏ t ∈ P.support.erase s, (P.coeff t).den : ℕ) : ℤ) : ℤ) : ℚ) =
        (d : ℚ) * P.coeff s
      have hd_eq : d = (P.coeff s).den * ∏ t ∈ P.support.erase s, (P.coeff t).den :=
        (Finset.mul_prod_erase P.support (fun t => (P.coeff t).den) hs).symm
      rw [hd_eq]
      push_cast
      have hmul : P.coeff s * ((P.coeff s).den : ℚ) = ((P.coeff s).num : ℚ) := Rat.mul_den_eq_num (P.coeff s)
      linear_combination -(∏ t ∈ P.support.erase s, ((P.coeff t).den : ℚ)) * hmul
    · intro t _ hts
      simp [MvPolynomial.coeff_monomial, hts]
  · rw [Finset.sum_eq_zero]
    · simp [MvPolynomial.not_mem_support_iff.mp hs]
    · intro t ht
      have hts : t ≠ s := fun h => hs (h ▸ ht)
      simp [MvPolynomial.coeff_monomial, hts]

private lemma exists_int_frac_of_algIndep {L : Type} [Field L] [Algebra ℚ L]
    {m : ℕ} {t : Fin m → L} (ht : AlgebraicIndependent ℚ t)
    (a : IntermediateField.adjoin ℚ (Set.range t)) :
    ∃ num den : MvPolynomial (Fin m) ℤ, den ≠ 0 ∧
      (a : L) * MvPolynomial.eval₂ (Int.castRingHom L) t den =
        MvPolynomial.eval₂ (Int.castRingHom L) t num := by
  let x : FractionRing (MvPolynomial (Fin m) ℚ) := ht.reprField a
  obtain ⟨p, q, hx⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin m) ℚ)) x
  obtain ⟨dp, p', hdp, hp'⟩ := mvPoly_rat_clear_den p
  obtain ⟨dq, q', hdq, hq'⟩ := mvPoly_rat_clear_den q.1
  have hq0 : q.1 ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hq'0 : q' ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hq'
    have hC0 : MvPolynomial.C (dq : ℚ) ≠ (0 : MvPolynomial (Fin m) ℚ) := by simp [hdq]
    exact (mul_ne_zero hC0 hq0) hq'.symm
  let num : MvPolynomial (Fin m) ℤ := MvPolynomial.C (dq : ℤ) * p'
  let den : MvPolynomial (Fin m) ℤ := MvPolynomial.C (dp : ℤ) * q'
  have hden0 : den ≠ 0 := mul_ne_zero (by simp [hdp]) hq'0
  refine ⟨num, den, hden0, ?_⟩
  have hlift : IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.2 ht) x = a :=
    ht.lift_reprField a
  have hmul : x * algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) q.1 =
      algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) p := by
    rw [← hx, mul_comm]
    exact IsLocalization.mk'_spec' (FractionRing (MvPolynomial (Fin m) ℚ)) p q
  have hmulL := congrArg (IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.2 ht)) hmul
  rw [map_mul, hlift, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at hmulL
  change (a : L) * MvPolynomial.aeval t q.1 = MvPolynomial.aeval t p at hmulL
  have hev_map : ∀ R : MvPolynomial (Fin m) ℤ,
      MvPolynomial.aeval t (MvPolynomial.map (Int.castRingHom ℚ) R) =
      MvPolynomial.eval₂ (Int.castRingHom L) t R := by
    intro R
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1; ext n; simp
  have hdenL : MvPolynomial.eval₂ (Int.castRingHom L) t den =
      (dp : L) * ((dq : L) * MvPolynomial.aeval t q.1) := by
    rw [← hev_map, show den = MvPolynomial.C (dp : ℤ) * q' from rfl, map_mul, map_mul,
        MvPolynomial.map_C, hq', map_mul]
    simp
  have hnumL : MvPolynomial.eval₂ (Int.castRingHom L) t num =
      (dq : L) * ((dp : L) * MvPolynomial.aeval t p) := by
    rw [← hev_map, show num = MvPolynomial.C (dq : ℤ) * p' from rfl, map_mul, map_mul,
        MvPolynomial.map_C, hp', map_mul]
    simp
  rw [hdenL, hnumL]
  have : (a : L) * ((dp : L) * ((dq : L) * MvPolynomial.aeval t q.1)) =
      (dq : L) * ((dp : L) * ((a : L) * MvPolynomial.aeval t q.1)) := by ring
  rw [this, hmulL]

private lemma padicInt_eval_close {p : ℕ} [Fact p.Prime] {m : ℕ}
    {c : Fin m → ℤ} {t : Fin m → ℤ_[p]} (ht : ∀ i, ‖t i - (c i : ℤ_[p])‖ < 1)
    (Q : MvPolynomial (Fin m) ℤ) :
    ‖MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t Q - (MvPolynomial.eval c Q : ℤ_[p])‖ < 1 := by
  induction Q using MvPolynomial.induction_on with
  | h_C a =>
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
    simp
  | h_add P₁ P₂ ih₁ ih₂ =>
    rw [MvPolynomial.eval₂_add, map_add, Int.cast_add]
    have hsub : (MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t P₁ +
        MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t P₂) -
        ((MvPolynomial.eval c P₁ : ℤ_[p]) + (MvPolynomial.eval c P₂ : ℤ_[p])) =
        (MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t P₁ - (MvPolynomial.eval c P₁ : ℤ_[p])) +
        (MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t P₂ - (MvPolynomial.eval c P₂ : ℤ_[p])) := by ring
    rw [hsub]
    exact PadicInt.norm_lt_one_add ih₁ ih₂
  | h_X P i ih =>
    rw [MvPolynomial.eval₂_mul, map_mul, MvPolynomial.eval₂_X, MvPolynomial.eval_X, Int.cast_mul]
    set A := MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t P
    set B := (MvPolynomial.eval c P : ℤ_[p])
    have hsub : A * t i - B * (c i : ℤ_[p]) = (A - B) * t i + B * (t i - (c i : ℤ_[p])) := by ring
    rw [hsub]
    apply PadicInt.norm_lt_one_add
    · rw [mul_comm]; exact PadicInt.norm_lt_one_mul ih
    · exact PadicInt.norm_lt_one_mul (ht i)

private lemma padicInt_poly_eval_close {p : ℕ} [Fact p.Prime] {m : ℕ}
    {c : Fin m → ℤ} {t : Fin m → ℤ_[p]} (ht : ∀ i, ‖t i - (c i : ℤ_[p])‖ < 1)
    (P : (MvPolynomial (Fin m) ℤ)[X]) (a : ℤ) :
    ‖(P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) t)).eval (a : ℤ_[p]) -
      (((P.map (MvPolynomial.eval c)).eval a : ℤ) : ℤ_[p])‖ < 1 := by
  let evT : MvPolynomial (Fin m) ℤ →+* ℤ_[p] := MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) t
  let evC : MvPolynomial (Fin m) ℤ →+* ℤ := MvPolynomial.eval c
  change ‖(P.map evT).eval (a : ℤ_[p]) - (((P.map evC).eval a : ℤ) : ℤ_[p])‖ < 1
  induction P using Polynomial.induction_on' with
  | h_add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, Int.cast_add]
    have hsub : ((P₁.map evT).eval (a : ℤ_[p]) + (P₂.map evT).eval (a : ℤ_[p])) -
        ((((P₁.map evC).eval a : ℤ) : ℤ_[p]) + (((P₂.map evC).eval a : ℤ) : ℤ_[p])) =
        ((P₁.map evT).eval (a : ℤ_[p]) - (((P₁.map evC).eval a : ℤ) : ℤ_[p])) +
        ((P₂.map evT).eval (a : ℤ_[p]) - (((P₂.map evC).eval a : ℤ) : ℤ_[p])) := by ring
    rw [hsub]
    exact PadicInt.norm_lt_one_add ih₁ ih₂
  | h_monomial n r =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Int.cast_mul, Int.cast_pow]
    change ‖MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t r * (a : ℤ_[p]) ^ n -
        (MvPolynomial.eval c r : ℤ_[p]) * (a : ℤ_[p]) ^ n‖ < 1
    rw [← sub_mul, mul_comm]
    exact PadicInt.norm_lt_one_mul (padicInt_eval_close ht r)

private lemma poly_eval_map_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X]) (x : R) :
    (p.map f).eval (f x) = f (p.eval x) := by
  induction p using Polynomial.induction_on' with
  | h_add p₁ p₂ ih₁ ih₂ => simp [Polynomial.map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
  | h_monomial n r => simp [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow]

private lemma mvPoly_hom_eval₂ {σ R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (x : σ → S) (p : MvPolynomial σ R) :
    g (MvPolynomial.eval₂ f x p) = MvPolynomial.eval₂ (g.comp f) (fun i => g (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | h_C a => simp [MvPolynomial.eval₂_C]
  | h_add p₁ p₂ ih₁ ih₂ => simp [MvPolynomial.eval₂_add, map_add, ih₁, ih₂]
  | h_X p₁ i ih => simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, ih]

private lemma cassels_embedding {L : Type} [Field L] [CharZero L] [Algebra ℚ L]
    {m : ℕ} {t : Fin m → L} (ht : AlgebraicIndependent ℚ t)
    (θ : L) (hθ_int : IsIntegral (IntermediateField.adjoin ℚ (Set.range t)) θ)
    (hθ_top : IntermediateField.adjoin (IntermediateField.adjoin ℚ (Set.range t)) {θ} = ⊤)
    (S_L : Finset L) (B : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), B < p ∧
      ∃ φ : L →+* ℚ_[p], ∀ z ∈ S_L, ‖φ z‖ ≤ 1 := by
  classical
  let F : IntermediateField ℚ L := IntermediateField.adjoin ℚ (Set.range t)
  let μ : F[X] := minpoly F θ
  have hμ_monic : μ.Monic := minpoly.monic hθ_int
  have hμ_irred : Irreducible μ := minpoly.irreducible hθ_int
  have hμ_deg : 1 ≤ μ.natDegree := by have := hμ_irred.natDegree_pos; omega
  have hμ_sep : μ.Separable := hμ_irred.separable
  have hcop : IsCoprime μ μ.derivative := hμ_sep
  rcases hcop with ⟨U, V, hUV⟩
  have hex_rz : ∀ z ∈ S_L, ∃ r : F[X], Polynomial.aeval θ r = z := by
    intro z _
    have hz_mem : z ∈ (IntermediateField.adjoin F ({θ} : Set L)).toSubalgebra := by
      show z ∈ IntermediateField.adjoin F ({θ} : Set L)
      rw [hθ_top]; exact IntermediateField.mem_top
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_integral hθ_int,
        Algebra.adjoin_singleton_eq_range_aeval] at hz_mem
    exact hz_mem
  let rOf : L → F[X] := fun z => if h : z ∈ S_L then (hex_rz z h).choose else 0
  let polys : Finset F[X] := {μ, U, V} ∪ S_L.image rOf
  let coeffs : Finset F := polys.biUnion (fun f => f.support.image f.coeff)
  have hfrac : ∀ a : F, ∃ num den : MvPolynomial (Fin m) ℤ, den ≠ 0 ∧
      (a : L) * MvPolynomial.eval₂ (Int.castRingHom L) t den =
        MvPolynomial.eval₂ (Int.castRingHom L) t num :=
    fun a => exists_int_frac_of_algIndep ht a
  let numOf : F → MvPolynomial (Fin m) ℤ := fun a => (hfrac a).choose
  let denOf : F → MvPolynomial (Fin m) ℤ := fun a => (hfrac a).choose_spec.choose
  have hdenOf_ne : ∀ a : F, denOf a ≠ 0 := fun a => (hfrac a).choose_spec.choose_spec.1
  have hfrac_eq : ∀ a : F, (a : L) * MvPolynomial.eval₂ (Int.castRingHom L) t (denOf a) =
      MvPolynomial.eval₂ (Int.castRingHom L) t (numOf a) :=
    fun a => (hfrac a).choose_spec.choose_spec.2
  let D₀ : MvPolynomial (Fin m) ℤ := ∏ a ∈ coeffs, denOf a
  have hD₀_ne : D₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hdenOf_ne a
  let cleared : F → MvPolynomial (Fin m) ℤ := fun a =>
    if h : a ∈ coeffs then numOf a * ∏ b ∈ coeffs.erase a, denOf b else 0
  have hcleared_eq : ∀ a ∈ coeffs,
      MvPolynomial.eval₂ (Int.castRingHom L) t (cleared a) =
        MvPolynomial.eval₂ (Int.castRingHom L) t D₀ * (a : L) := by
    intro a ha
    dsimp only [cleared]
    rw [dif_pos ha, MvPolynomial.eval₂_mul]
    have hD₀_split : D₀ = denOf a * ∏ b ∈ coeffs.erase a, denOf b :=
      (Finset.mul_prod_erase coeffs denOf ha).symm
    rw [hD₀_split, MvPolynomial.eval₂_mul, ← hfrac_eq a]
    ring
  let liftPoly : F[X] → (MvPolynomial (Fin m) ℤ)[X] := fun f =>
    ∑ i ∈ f.support, Polynomial.monomial i (cleared (f.coeff i))
  have hlift_coeff : ∀ f ∈ polys, ∀ i,
      MvPolynomial.eval₂ (Int.castRingHom L) t ((liftPoly f).coeff i) =
        MvPolynomial.eval₂ (Int.castRingHom L) t D₀ * ((f.coeff i : F) : L) := by
    intro f hf i
    dsimp only [liftPoly]
    rw [Polynomial.finset_sum_coeff]
    by_cases hi : i ∈ f.support
    · rw [Finset.sum_eq_single_of_mem i hi]
      · rw [Polynomial.coeff_monomial_same]
        exact hcleared_eq (f.coeff i) (Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image_of_mem _ hi⟩)
      · intro j _ hji; rw [Polynomial.coeff_monomial, if_neg hji]
    · rw [Finset.sum_eq_zero, MvPolynomial.eval₂_zero, Polynomial.not_mem_support_iff.mp hi]
      · simp
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [Polynomial.coeff_monomial, if_neg hji]
  let P : (MvPolynomial (Fin m) ℤ)[X] := liftPoly μ
  let U₀ : (MvPolynomial (Fin m) ℤ)[X] := liftPoly U
  let V₀ : (MvPolynomial (Fin m) ℤ)[X] := liftPoly V
  have hμ_mem : μ ∈ polys := Finset.mem_union_left _ (by simp)
  have hU_mem : U ∈ polys := Finset.mem_union_left _ (by simp)
  have hV_mem : V ∈ polys := Finset.mem_union_left _ (by simp)
  have hevL_inj : Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom L) t) := by
    intro A B hAB
    have hmap : ∀ R : MvPolynomial (Fin m) ℤ,
        MvPolynomial.eval₂Hom (Int.castRingHom L) t R =
        MvPolynomial.aeval t (MvPolynomial.map (Int.castRingHom ℚ) R) := by
      intro R
      change MvPolynomial.eval₂ (Int.castRingHom L) t R = _
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      congr 1; ext n; simp
    rw [hmap A, hmap B] at hAB
    have hQ := (algebraicIndependent_iff_injective_aeval.mp ht) hAB
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hQ
  have hP_deg : P.natDegree = μ.natDegree := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      apply hevL_inj
      rw [map_zero]
      change MvPolynomial.eval₂ (Int.castRingHom L) t (P.coeff i) = 0
      rw [hlift_coeff μ hμ_mem i, Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      simp
    · apply Polynomial.le_natDegree_of_ne_zero
      intro h0
      have h1 := hlift_coeff μ hμ_mem μ.natDegree
      rw [h0, MvPolynomial.eval₂_zero, hμ_monic.coeff_natDegree] at h1
      simp only [OneMemClass.coe_one, mul_one] at h1
      exact hD₀_ne (hevL_inj (by rw [map_zero]; exact h1.symm))
  have hP_lc : P.leadingCoeff = D₀ := by
    apply hevL_inj
    change MvPolynomial.eval₂ (Int.castRingHom L) t (P.coeff P.natDegree) =
      MvPolynomial.eval₂ (Int.castRingHom L) t D₀
    rw [hP_deg, hlift_coeff μ hμ_mem μ.natDegree, hμ_monic.coeff_natDegree]
    simp
  have hBezout : U₀ * P + V₀ * P.derivative = Polynomial.C (D₀ ^ 2) := by
    have hmapL : (U₀ * P + V₀ * P.derivative).map (MvPolynomial.eval₂Hom (Int.castRingHom L) t) =
        (Polynomial.C (D₀ ^ 2)).map (MvPolynomial.eval₂Hom (Int.castRingHom L) t) := by
      have hlift_map : ∀ f ∈ polys,
          (liftPoly f).map (MvPolynomial.eval₂Hom (Int.castRingHom L) t) =
            Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) * f.map (algebraMap F L) := by
        intro f hf
        ext i
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map]
        exact hlift_coeff f hf i
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
          hlift_map U hU_mem, hlift_map μ hμ_mem, hlift_map V hV_mem, Polynomial.map_C]
      have hderiv : (Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) *
          μ.map (algebraMap F L)).derivative =
          Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) *
            (μ.derivative).map (algebraMap F L) := by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_map]
      rw [hderiv]
      have hUVL := congrArg (Polynomial.map (algebraMap F L)) hUV
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one] at hUVL
      have hfactor :
          Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) * U.map (algebraMap F L) *
            (Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) * μ.map (algebraMap F L)) +
          Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) * V.map (algebraMap F L) *
            (Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) * μ.derivative.map (algebraMap F L)) =
          Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) ^ 2 *
            (U.map (algebraMap F L) * μ.map (algebraMap F L) +
             V.map (algebraMap F L) * μ.derivative.map (algebraMap F L)) := by ring
      rw [hfactor, hUVL, mul_one, ← Polynomial.C_pow]
      change Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀ ^ 2) =
        Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t (D₀ ^ 2))
      rw [MvPolynomial.eval₂_pow]
    exact Polynomial.map_injective _ hevL_inj hmapL
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_fin m D₀ hD₀_ne
  let q : ℤ[X] := P.map (MvPolynomial.eval c)
  have hq_deg : q.natDegree = μ.natDegree := by
    have hlc_ne : MvPolynomial.eval c P.leadingCoeff ≠ 0 := by rw [hP_lc]; exact hc
    have h1 : q.natDegree = P.natDegree := by
      apply le_antisymm Polynomial.natDegree_map_le
      apply Polynomial.le_natDegree_of_ne_zero
      dsimp only [q]
      rw [Polynomial.coeff_map]
      exact hlc_ne
    rw [h1, hP_deg]
  have hq_deg1 : 1 ≤ q.natDegree := hq_deg ▸ hμ_deg
  let B' : ℕ := max B (MvPolynomial.eval c D₀).natAbs
  obtain ⟨p, hp_prime, hp_gt, m₀, hm₀_dvd⟩ := schur_prime_divisor q hq_deg1 B'
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_gt_B : B < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_ndvd_D : ¬ ((p : ℤ) ∣ MvPolynomial.eval c D₀) := by
    intro hdvd
    have hle : p ≤ (MvPolynomial.eval c D₀).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natCast_dvd.mp hdvd)
    have hgt : (MvPolynomial.eval c D₀).natAbs < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
    omega
  have hp_ndvd_q' : ¬ ((p : ℤ) ∣ q.derivative.eval m₀) := by
    intro hdvd
    have hB_c := congrArg (Polynomial.map (MvPolynomial.eval c)) hBezout
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
        Polynomial.map_C] at hB_c
    have hB_ev := congrArg (Polynomial.eval m₀) hB_c
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, map_pow] at hB_ev
    have hdvd_sq : (p : ℤ) ∣ (MvPolynomial.eval c D₀) ^ 2 := by
      have hB_ev' : (U₀.map (MvPolynomial.eval c)).eval m₀ * q.eval m₀ +
          (V₀.map (MvPolynomial.eval c)).eval m₀ * q.derivative.eval m₀ = (MvPolynomial.eval c D₀) ^ 2 := hB_ev
      rw [← hB_ev']
      exact dvd_add (dvd_mul_of_dvd_right hm₀_dvd _) (dvd_mul_of_dvd_right hdvd _)
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp_prime
    exact hp_ndvd_D (hp_int.dvd_of_dvd_pow hdvd_sq)
  obtain ⟨tStar, htStar_close, htStar_ind⟩ := exists_algIndep_close_fin p m c
  let evZ : MvPolynomial (Fin m) ℤ →+* ℤ_[p] := MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) tStar
  let PStar : ℤ_[p][X] := P.map evZ
  have hPStar_eval : ‖PStar.eval (m₀ : ℤ_[p])‖ < 1 := by
    have hclose := padicInt_poly_eval_close htStar_close P m₀
    have hqm : ‖((q.eval m₀ : ℤ) : ℤ_[p])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).mpr hm₀_dvd
    have heq : PStar.eval (m₀ : ℤ_[p]) =
        (PStar.eval (m₀ : ℤ_[p]) - ((q.eval m₀ : ℤ) : ℤ_[p])) + ((q.eval m₀ : ℤ) : ℤ_[p]) := by ring
    rw [heq]
    exact PadicInt.norm_lt_one_add hclose hqm
  have hPStar_deriv : ‖PStar.derivative.eval (m₀ : ℤ_[p])‖ = 1 := by
    have hclose := padicInt_poly_eval_close htStar_close P.derivative m₀
    have hq'm : ‖((q.derivative.eval m₀ : ℤ) : ℤ_[p])‖ = 1 := by
      have h1 : ¬ ‖((q.derivative.eval m₀ : ℤ) : ℤ_[p])‖ < 1 :=
        mt (PadicInt.norm_int_lt_one_iff_dvd _).mp hp_ndvd_q'
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h1)
    have hder_eq : PStar.derivative = P.derivative.map evZ := Polynomial.derivative_map P evZ
    have hqder_eq : q.derivative = P.derivative.map (MvPolynomial.eval c) :=
      Polynomial.derivative_map P (MvPolynomial.eval c)
    rw [hder_eq]
    rw [hqder_eq] at hq'm
    have hlt : ‖(P.derivative.map evZ).eval (m₀ : ℤ_[p]) -
        (((P.derivative.map (MvPolynomial.eval c)).eval m₀ : ℤ) : ℤ_[p])‖ <
        ‖(((P.derivative.map (MvPolynomial.eval c)).eval m₀ : ℤ) : ℤ_[p])‖ := by
      rw [hq'm]; exact hclose
    have hadd_eq : (P.derivative.map evZ).eval (m₀ : ℤ_[p]) =
        ((P.derivative.map evZ).eval (m₀ : ℤ_[p]) -
          (((P.derivative.map (MvPolynomial.eval c)).eval m₀ : ℤ) : ℤ_[p])) +
        (((P.derivative.map (MvPolynomial.eval c)).eval m₀ : ℤ) : ℤ_[p]) := by ring
    rw [hadd_eq, PadicInt.norm_add_eq_max_of_ne (ne_of_lt hlt), max_eq_right hlt.le, hq'm]
  have hhensel_cond : ‖PStar.eval (m₀ : ℤ_[p])‖ < ‖PStar.derivative.eval (m₀ : ℤ_[p])‖ ^ 2 := by
    rw [hPStar_deriv, one_pow]; exact hPStar_eval
  obtain ⟨θStar, hθStar_root, _, _, _⟩ := hensels_lemma hhensel_cond
  have hD₀_norm : ‖evZ D₀‖ = 1 := by
    have hclose := padicInt_eval_close htStar_close D₀
    have hDc : ‖(MvPolynomial.eval c D₀ : ℤ_[p])‖ = 1 := by
      have h1 : ¬ ‖(MvPolynomial.eval c D₀ : ℤ_[p])‖ < 1 :=
        mt (PadicInt.norm_int_lt_one_iff_dvd _).mp hp_ndvd_D
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h1)
    have hlt : ‖evZ D₀ - (MvPolynomial.eval c D₀ : ℤ_[p])‖ < ‖(MvPolynomial.eval c D₀ : ℤ_[p])‖ := by
      rw [hDc]; exact hclose
    have heq : evZ D₀ = (evZ D₀ - (MvPolynomial.eval c D₀ : ℤ_[p])) + (MvPolynomial.eval c D₀ : ℤ_[p]) := by ring
    rw [heq, PadicInt.norm_add_eq_max_of_ne (ne_of_lt hlt), max_eq_right hlt.le, hDc]
  have hD₀_Qp_ne : ((evZ D₀ : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [norm_zero] at this
    change ‖evZ D₀‖ = 0 at this
    linarith [hD₀_norm]
  let ψ_frac : FractionRing (MvPolynomial (Fin m) ℚ) →ₐ[ℚ] ℚ_[p] :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.2 htStar_ind)
  let reprF : F →+* FractionRing (MvPolynomial (Fin m) ℚ) :=
    { toFun := ht.reprField
      map_one' := map_one ht.reprField
      map_mul' := map_mul ht.reprField
      map_zero' := map_zero ht.reprField
      map_add' := map_add ht.reprField }
  let φ_F : F →+* ℚ_[p] := ψ_frac.toRingHom.comp reprF
  have hmem_F : ∀ R : MvPolynomial (Fin m) ℤ, MvPolynomial.eval₂ (Int.castRingHom L) t R ∈ F := by
    intro R
    have h1 : MvPolynomial.eval₂ (Int.castRingHom L) t R =
        MvPolynomial.aeval t (MvPolynomial.map (Int.castRingHom ℚ) R) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      have hring : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L := RingHom.ext fun n => by simp
      rw [hring]
    rw [h1]
    have hmem : MvPolynomial.aeval t (MvPolynomial.map (Int.castRingHom ℚ) R) ∈ Algebra.adjoin ℚ (Set.range t) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨MvPolynomial.map (Int.castRingHom ℚ) R, rfl⟩
    exact IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range t) hmem
  have hφ_F_eval : ∀ R : MvPolynomial (Fin m) ℤ,
      φ_F ⟨MvPolynomial.eval₂ (Int.castRingHom L) t R, hmem_F R⟩ = ((evZ R : ℤ_[p]) : ℚ_[p]) := by
    intro R
    let RQ : MvPolynomial (Fin m) ℚ := MvPolynomial.map (Int.castRingHom ℚ) R
    let xF : F := ⟨MvPolynomial.eval₂ (Int.castRingHom L) t R, hmem_F R⟩
    have hrepr : ht.reprField xF =
        algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) RQ := by
      apply (IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.2 ht)).injective
      rw [ht.lift_reprField xF, IsFractionRing.lift_algebraMap]
      change MvPolynomial.eval₂ (Int.castRingHom L) t R = MvPolynomial.aeval t RQ
      dsimp only [RQ]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      have hring : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L := RingHom.ext fun n => by simp
      rw [hring]
    dsimp only [φ_F, reprF]
    rw [RingHom.comp_apply]
    change ψ_frac (ht.reprField xF) = _
    rw [hrepr]
    change IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.2 htStar_ind) (algebraMap _ _ RQ) = _
    rw [IsFractionRing.lift_algebraMap]
    dsimp only [RQ, evZ]
    change MvPolynomial.aeval (fun i => (tStar i : ℚ_[p])) (MvPolynomial.map (Int.castRingHom ℚ) R) = _
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    change MvPolynomial.eval₂ _ _ R =
      algebraMap ℤ_[p] ℚ_[p] (MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) tStar R)
    rw [mvPoly_hom_eval₂]
    have hring : (algebraMap ℚ ℚ_[p]).comp (Int.castRingHom ℚ) =
        (algebraMap ℤ_[p] ℚ_[p]).comp (Int.castRingHom ℤ_[p]) := RingHom.ext fun n => by simp
    rw [hring]
    rfl
  have hlift_φF : ∀ f ∈ polys,
      ((liftPoly f).map evZ).map (algebraMap ℤ_[p] ℚ_[p]) =
        Polynomial.C ((evZ D₀ : ℤ_[p]) : ℚ_[p]) * f.map φ_F := by
    intro f hf
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h1 := hlift_coeff f hf i
    have hF_eq : (⟨MvPolynomial.eval₂ (Int.castRingHom L) t ((liftPoly f).coeff i),
        hmem_F ((liftPoly f).coeff i)⟩ : F) =
        ⟨MvPolynomial.eval₂ (Int.castRingHom L) t D₀, hmem_F D₀⟩ * f.coeff i := Subtype.ext h1
    have hφ_eq := congrArg φ_F hF_eq
    rw [map_mul, hφ_F_eval, hφ_F_eval] at hφ_eq
    exact hφ_eq
  have hμ_root : μ.eval₂ φ_F (θStar : ℚ_[p]) = 0 := by
    have hP_Qp := hlift_φF μ hμ_mem
    have hev := congrArg (Polynomial.eval (θStar : ℚ_[p])) hP_Qp
    rw [Polynomial.eval_mul, Polynomial.eval_C] at hev
    have hLHS : (PStar.map (algebraMap ℤ_[p] ℚ_[p])).eval (θStar : ℚ_[p]) = 0 := by
      change (PStar.map (algebraMap ℤ_[p] ℚ_[p])).eval (algebraMap ℤ_[p] ℚ_[p] θStar) = 0
      rw [poly_eval_map_hom, hθStar_root, map_zero]
    have hev' : (((liftPoly μ).map evZ).map (algebraMap ℤ_[p] ℚ_[p])).eval (θStar : ℚ_[p]) =
        ((evZ D₀ : ℤ_[p]) : ℚ_[p]) * (μ.map φ_F).eval (θStar : ℚ_[p]) := hev
    rw [show (liftPoly μ).map evZ = PStar from rfl, hLHS] at hev'
    rw [Polynomial.eval₂_eq_eval_map]
    exact (mul_eq_zero.mp hev'.symm).resolve_left hD₀_Qp_ne
  let eq1 : IntermediateField.adjoin F ({θ} : Set L) ≃ₐ[F] AdjoinRoot μ :=
    (IntermediateField.adjoinRootEquivAdjoin F hθ_int).symm
  let eq2 : L ≃ₐ[F] IntermediateField.adjoin F ({θ} : Set L) :=
    (IntermediateField.topEquiv.symm).trans (IntermediateField.equivOfEq hθ_top.symm)
  let φ : L →+* ℚ_[p] := (AdjoinRoot.lift φ_F (θStar : ℚ_[p]) hμ_root).comp
    (eq1.toRingHom.comp eq2.toRingHom)
  have hφ_F_compat : ∀ a : F, φ (a : L) = φ_F a := by
    intro a
    change AdjoinRoot.lift φ_F (θStar : ℚ_[p]) hμ_root (eq1 (eq2 (algebraMap F L a))) = φ_F a
    rw [AlgEquiv.commutes eq2, AlgEquiv.commutes eq1]
    exact AdjoinRoot.lift_of _
  have hφ_θ : φ θ = (θStar : ℚ_[p]) := by
    change AdjoinRoot.lift φ_F (θStar : ℚ_[p]) hμ_root (eq1 (eq2 θ)) = (θStar : ℚ_[p])
    have heq2 : eq2 θ = IntermediateField.AdjoinSimple.gen F θ := rfl
    rw [heq2]
    have heq1 : eq1 (IntermediateField.AdjoinSimple.gen F θ) = AdjoinRoot.root μ :=
      IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen F hθ_int
    rw [heq1]
    exact AdjoinRoot.lift_root _
  refine ⟨p, ⟨hp_prime⟩, hp_gt_B, φ, ?_⟩
  intro z hz
  have hz_mem : rOf z ∈ polys := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  have hrz_eval : Polynomial.aeval θ (rOf z) = z := by
    dsimp only [rOf]; rw [dif_pos hz]; exact (hex_rz z hz).choose_spec
  have hrz_φ : φ z = ((rOf z).map φ_F).eval (θStar : ℚ_[p]) := by
    conv_lhs => rw [← hrz_eval]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hφ_θ, Polynomial.eval₂_eq_eval_map]
    have hcomp : φ.comp (algebraMap F L) = φ_F := RingHom.ext hφ_F_compat
    rw [hcomp]
  have hR_Qp := hlift_φF (rOf z) hz_mem
  have hev := congrArg (Polynomial.eval (θStar : ℚ_[p])) hR_Qp
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← hrz_φ] at hev
  have hLHS_le : ‖(((liftPoly (rOf z)).map evZ).map (algebraMap ℤ_[p] ℚ_[p])).eval (θStar : ℚ_[p])‖ ≤ 1 := by
    change ‖(((liftPoly (rOf z)).map evZ).map (algebraMap ℤ_[p] ℚ_[p])).eval (algebraMap ℤ_[p] ℚ_[p] θStar)‖ ≤ 1
    rw [poly_eval_map_hom]
    exact PadicInt.norm_le_one (((liftPoly (rOf z)).map evZ).eval θStar)
  rw [hev, norm_mul] at hLHS_le
  have hD₀_Qp_norm : ‖((evZ D₀ : ℤ_[p]) : ℚ_[p])‖ = 1 := hD₀_norm
  rw [hD₀_Qp_norm, one_mul] at hLHS_le
  exact hLHS_le

/-- For an abstract field `L` generated over `ℚ` by a finite set `S_L`, there exists an odd prime
`p ≥ 3` and a field embedding `φL : L →+* ℚ_[p]` mapping all of `S_L` into the unit disc. -/
private lemma exists_padic_hom_for_fg_field {L : Type} [Field L] [CharZero L] [Algebra ℚ L]
    (S_L : Finset L) (hgen : IntermediateField.adjoin ℚ (S_L : Set L) = ⊤) :
    ∃ (p : ℕ) (_ : Fact p.Prime), 3 ≤ p ∧
      ∃ φL : L →+* ℚ_[p], ∀ z ∈ S_L, ‖φL z‖ ≤ 1 := by
  classical
  let indSets : Finset (Finset L) :=
    S_L.powerset.filter (fun T => AlgebraicIndependent ℚ (fun x : T => (x : L)))
  have hind_ne : indSets.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    rw [algebraicIndependent_iff_injective_aeval]
    intro P Q hPQ
    have hconst : ∀ R : MvPolynomial (∅ : Finset L) ℚ,
        R = MvPolynomial.C (MvPolynomial.eval (fun x => absurd x.2 (Finset.not_mem_empty _)) R) := by
      intro R
      apply MvPolynomial.ext; intro d
      have hd : d = 0 := by ext ⟨_, hx⟩; exact absurd hx (Finset.not_mem_empty _)
      subst hd
      rw [MvPolynomial.eval_eq', Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; exfalso; apply hb; ext ⟨_, hx⟩; exact absurd hx (Finset.not_mem_empty _)
      · intro h0; simp [MvPolynomial.not_mem_support_iff.mp h0]
    rw [hconst P, hconst Q] at hPQ ⊢
    simp only [MvPolynomial.aeval_C] at hPQ
    exact congrArg MvPolynomial.C ((algebraMap ℚ L).injective hPQ)
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image indSets Finset.card hind_ne
  have hT_sub : T ⊆ S_L := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
  have hT_ind : AlgebraicIndependent ℚ (fun x : T => (x : L)) := (Finset.mem_filter.mp hT_mem).2
  let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let t : Fin T.card → L := fun i => (eT i : L)
  have ht_ind : AlgebraicIndependent ℚ t := hT_ind.comp eT eT.injective
  let F : IntermediateField ℚ L := IntermediateField.adjoin ℚ (Set.range t)
  have hS_alg : ∀ x ∈ S_L, IsAlgebraic F x := by
    intro x hx
    by_cases hxT : x ∈ T
    · have hxF : x ∈ F := IntermediateField.subset_adjoin ℚ (Set.range t)
        ⟨eT.symm ⟨x, hxT⟩, by simp [t]⟩
      exact isAlgebraic_algebraMap (R := F) (⟨x, hxF⟩ : F)
    · let T' : Finset L := insert x T
      have hnot_ind : ¬ AlgebraicIndependent ℚ (fun y : T' => (y : L)) := by
        intro hind
        have hmem : T' ∈ indSets :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hT_sub), hind⟩
        have hle := hT_max T' hmem
        have hcard : T'.card = T.card + 1 := Finset.card_insert_of_not_mem hxT
        omega
      let eOpt : Option (Fin T.card) ≃ T' :=
        { toFun := fun o => match o with
            | none => ⟨x, Finset.mem_insert_self x T⟩
            | some i => ⟨t i, Finset.mem_insert_of_mem (eT i).2⟩
          invFun := fun y => if h : y.1 = x then none
            else some (eT.symm ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left h⟩)
          left_inv := fun o => by
            cases o with
            | none => simp
            | some i =>
              have hne : t i ≠ x := fun h => hxT (h ▸ (eT i).2)
              simp [hne, t]
          right_inv := fun y => by
            by_cases h : y.1 = x
            · apply Subtype.ext; simp [h]
            · apply Subtype.ext; simp [h, t] }
      have hnot_opt : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin T.card) => (eOpt o : L)) := by
        intro hind
        have hcomp := hind.comp eOpt.symm eOpt.symm.injective
        exact hnot_ind (by convert hcomp using 1; ext y; simp)
      rw [algebraicIndependent_iff] at hnot_opt
      push_neg at hnot_opt
      obtain ⟨P, hP_eval, hP_ne⟩ := hnot_opt
      let Q : Polynomial (MvPolynomial (Fin T.card) ℚ) := MvPolynomial.optionEquivLeft ℚ (Fin T.card) P
      have hQ_ne : Q ≠ 0 := fun h => hP_ne ((MvPolynomial.optionEquivLeft ℚ _).injective (by rw [map_zero]; exact h))
      let evF : MvPolynomial (Fin T.card) ℚ →+* F :=
        (MvPolynomial.aeval (fun i : Fin T.card => (⟨t i,
          IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F))).toRingHom
      have hevF_val : ∀ R : MvPolynomial (Fin T.card) ℚ, (evF R : L) = MvPolynomial.aeval t R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | h_C a => simp [evF]
        | h_add p₁ p₂ ih₁ ih₂ =>
          rw [map_add, map_add]
          change (evF p₁ : L) + (evF p₂ : L) = _
          rw [ih₁, ih₂]
        | h_X p₁ j ih =>
          rw [map_mul, map_mul]
          change (evF p₁ : L) * (evF (MvPolynomial.X j) : L) = _
          rw [ih]; simp [evF]
      have hevF_inj : Function.Injective evF := by
        intro a b hab
        have := congrArg Subtype.val hab
        rw [hevF_val a, hevF_val b] at this
        exact (algebraicIndependent_iff_injective_aeval.mp ht_ind) this
      let QF : F[X] := Q.map evF
      have hQF_ne : QF ≠ 0 := fun h => hQ_ne (Polynomial.map_injective evF hevF_inj (by rw [Polynomial.map_zero]; exact h))
      have hQF_eval : Polynomial.aeval x QF = 0 := by
        have hcomp : ∀ R : MvPolynomial (Option (Fin T.card)) ℚ,
            Polynomial.aeval x ((MvPolynomial.optionEquivLeft ℚ (Fin T.card) R).map evF) =
            MvPolynomial.aeval (fun o : Option (Fin T.card) => (eOpt o : L)) R := by
          intro R
          induction R using MvPolynomial.induction_on with
          | h_C a =>
            rw [MvPolynomial.optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.aeval_C]
            change (evF (MvPolynomial.C a) : L) = _
            rw [hevF_val]; simp
          | h_add p₁ p₂ ih₁ ih₂ =>
            rw [map_add (MvPolynomial.optionEquivLeft ℚ (Fin T.card)), Polynomial.map_add,
                Polynomial.aeval_add, map_add, ih₁, ih₂]
          | h_X p₁ o ih =>
            rw [map_mul (MvPolynomial.optionEquivLeft ℚ (Fin T.card)), Polynomial.map_mul,
                Polynomial.aeval_mul, map_mul, ih]
            congr 1
            cases o with
            | none =>
              rw [MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X, Polynomial.aeval_X, MvPolynomial.aeval_X]
              rfl
            | some i =>
              rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.aeval_X]
              change (evF (MvPolynomial.X i) : L) = t i
              rw [hevF_val]; simp
        rw [hcomp P, hP_eval]
      exact ⟨QF, hQF_ne, hQF_eval⟩
  haveI hFL_fin : FiniteDimensional F L := by
    let FK : IntermediateField F L := IntermediateField.adjoin F (S_L : Set L)
    haveI : FiniteDimensional F FK :=
      IntermediateField.finiteDimensional_adjoin (fun x hx => (hS_alg x hx).isIntegral)
    have hFK_top : FK = ⊤ := by
      rw [eq_top_iff]
      intro z _
      let FK_Q : IntermediateField ℚ L := FK.restrictScalars ℚ
      have hQ_le : IntermediateField.adjoin ℚ (S_L : Set L) ≤ FK_Q := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        exact IntermediateField.subset_adjoin F (S_L : Set L) hy
      rw [hgen] at hQ_le
      exact hQ_le IntermediateField.mem_top
    exact (LinearEquiv.ofBijective FK.val.toLinearMap
      ⟨fun _ _ h => Subtype.ext h, fun z => ⟨⟨z, hFK_top.symm ▸ IntermediateField.mem_top⟩, rfl⟩⟩).finiteDimensional
  haveI : Algebra.IsSeparable F L := inferInstance
  obtain ⟨θ, hθ_top⟩ := Field.exists_primitive_element F L
  have hθ_int : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  obtain ⟨p, hp_fact, hp_gt, φL, hφL⟩ := cassels_embedding ht_ind θ hθ_int hθ_top S_L 2
  exact ⟨p, hp_fact, by omega, φL, hφL⟩

/-- Embed a finite subset `S ⊆ k` into an integral subring `R_S ≤ k` carrying an injective
ring homomorphism `ψ : R_S →+* ℤ_[p]` for an odd prime `p ≥ 3`. -/
private lemma exists_subring_padicInt_embedding {k : Type} [Field k] [CharZero k] (S : Finset k) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (R_S : Subring k),
      3 ≤ p ∧ (∀ x ∈ S, x ∈ R_S) ∧
      ∃ ψ : R_S →+* ℤ_[p], Function.Injective ψ := by
  classical
  let L := IntermediateField.adjoin ℚ (S : Set k)
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  let S_L : Finset L := S.attach.image (fun x => ⟨x.1, IntermediateField.subset_adjoin ℚ (S : Set k) x.2⟩)
  have hL_gen : IntermediateField.adjoin ℚ (S_L : Set L) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    let E₀ : IntermediateField ℚ L := IntermediateField.adjoin ℚ (S_L : Set L)
    let L' : IntermediateField ℚ k :=
      { carrier := { y : k | ∃ hy : y ∈ L, (⟨y, hy⟩ : L) ∈ E₀ }
        mul_mem' := by rintro a b ⟨ha, haE⟩ ⟨hb, hbE⟩; exact ⟨L.mul_mem ha hb, E₀.mul_mem haE hbE⟩
        one_mem' := ⟨L.one_mem, E₀.one_mem⟩
        add_mem' := by rintro a b ⟨ha, haE⟩ ⟨hb, hbE⟩; exact ⟨L.add_mem ha hb, E₀.add_mem haE hbE⟩
        zero_mem' := ⟨L.zero_mem, E₀.zero_mem⟩
        inv_mem' := by rintro a ⟨ha, haE⟩; exact ⟨L.inv_mem ha, E₀.inv_mem haE⟩
        algebraMap_mem' := fun q => ⟨L.algebraMap_mem q, E₀.algebraMap_mem q⟩ }
    have hle : L ≤ L' := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      refine ⟨IntermediateField.subset_adjoin ℚ _ hy, IntermediateField.subset_adjoin ℚ _ ?_⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
    obtain ⟨_, hmem⟩ := hle hz
    exact hmem
  obtain ⟨p, hp_fact, hp3, φL, hφL⟩ := exists_padic_hom_for_fg_field S_L hL_gen
  haveI : Fact p.Prime := hp_fact
  let R_int : Subring k :=
    { carrier := { x : k | ∃ hx : x ∈ L, ‖φL ⟨x, hx⟩‖ ≤ 1 }
      mul_mem' := by
        rintro a b ⟨ha, ha_le⟩ ⟨hb, hb_le⟩
        refine ⟨L.mul_mem ha hb, ?_⟩
        have : (⟨a * b, L.mul_mem ha hb⟩ : L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
        rw [this, map_mul, norm_mul]
        exact mul_le_one₀ ha_le (norm_nonneg _) hb_le
      one_mem' := ⟨L.one_mem, by
        have : (⟨1, L.one_mem⟩ : L) = 1 := rfl
        rw [this, map_one, norm_one]⟩
      add_mem' := by
        rintro a b ⟨ha, ha_le⟩ ⟨hb, hb_le⟩
        refine ⟨L.add_mem ha hb, ?_⟩
        have : (⟨a + b, L.add_mem ha hb⟩ : L) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [this, map_add]
        exact le_trans (padicNormE.nonarchimedean _ _) (max_le ha_le hb_le)
      zero_mem' := ⟨L.zero_mem, by
        have : (⟨0, L.zero_mem⟩ : L) = 0 := rfl
        rw [this, map_zero, norm_zero]; exact zero_le_one⟩
      neg_mem' := by
        rintro a ⟨ha, ha_le⟩
        refine ⟨L.neg_mem ha, ?_⟩
        have : (⟨-a, L.neg_mem ha⟩ : L) = -⟨a, ha⟩ := rfl
        rw [this, map_neg, norm_neg]; exact ha_le }
  have hS_mem : ∀ x ∈ S, x ∈ R_int := by
    intro x hx
    show ∃ hxL : x ∈ L, ‖φL ⟨x, hxL⟩‖ ≤ 1
    have hxL : x ∈ L := IntermediateField.subset_adjoin ℚ (S : Set k) hx
    refine ⟨hxL, hφL ⟨x, hxL⟩ ?_⟩
    exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
  let ψ : R_int →+* ℤ_[p] :=
    { toFun := fun x => ⟨φL ⟨x.1, x.2.choose⟩, x.2.choose_spec⟩
      map_one' := by
        apply PadicInt.ext
        change φL ⟨(1 : R_int).1, (1 : R_int).2.choose⟩ = 1
        exact map_one φL
      map_mul' := fun x y => by
        apply PadicInt.ext
        change φL ⟨(x * y).1, (x * y).2.choose⟩ = φL ⟨x.1, x.2.choose⟩ * φL ⟨y.1, y.2.choose⟩
        exact map_mul φL ⟨x.1, x.2.choose⟩ ⟨y.1, y.2.choose⟩
      map_zero' := by
        apply PadicInt.ext
        change φL ⟨(0 : R_int).1, (0 : R_int).2.choose⟩ = 0
        exact map_zero φL
      map_add' := fun x y => by
        apply PadicInt.ext
        change φL ⟨(x + y).1, (x + y).2.choose⟩ = φL ⟨x.1, x.2.choose⟩ + φL ⟨y.1, y.2.choose⟩
        exact map_add φL ⟨x.1, x.2.choose⟩ ⟨y.1, y.2.choose⟩ }
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    have h1 : φL ⟨x.1, x.2.choose⟩ = φL ⟨y.1, y.2.choose⟩ :=
      congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hxy
    have h2 := φL.injective h1
    exact Subtype.ext (congrArg (Subtype.val : L → k) h2)
  exact ⟨p, hp_fact, R_int, hp3, hS_mem, ψ, hψ_inj⟩

-- ============================================================
-- Module 3: Linear Algebra Perturbation & Mod-p Periodic Lift
-- ============================================================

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

private lemma jacG_compG {L : Type} [CommRing L] {r : ℕ}
    (G₁ G₂ : Fin r → MvPolynomial (Fin r) L) (x : Fin r → L) :
    jacG (compG G₁ G₂) x = jacG G₁ (evalG G₂ x) * jacG G₂ x := by
  ext i j
  simp only [jacG, compG, pderiv_aeval, map_sum, map_mul, Matrix.mul_apply, eval_aeval_eq]

private lemma map_aeval_mvPoly {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    (G : Fin r → MvPolynomial (Fin r) R) (Q : MvPolynomial (Fin r) R) :
    MvPolynomial.map φ (MvPolynomial.aeval G Q) =
      MvPolynomial.aeval (fun j => MvPolynomial.map φ (G j)) (MvPolynomial.map φ Q) := by
  induction Q using MvPolynomial.induction_on with
  | h_C a => simp
  | h_add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | h_X p j hp =>
    calc MvPolynomial.map φ (MvPolynomial.aeval G (p * MvPolynomial.X j))
        = MvPolynomial.map φ (MvPolynomial.aeval G p) * MvPolynomial.map φ (G j) := by
          rw [map_mul, MvPolynomial.aeval_X, map_mul]
      _ = MvPolynomial.aeval (fun l => MvPolynomial.map φ (G l)) (MvPolynomial.map φ p) *
            MvPolynomial.map φ (G j) := by rw [hp]
      _ = MvPolynomial.aeval (fun l => MvPolynomial.map φ (G l)) (MvPolynomial.map φ (p * MvPolynomial.X j)) := by
          rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.aeval_X]

private lemma map_compG {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    (G₁ G₂ : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial.map φ (compG G₁ G₂ i) =
      compG (fun j => MvPolynomial.map φ (G₁ j)) (fun j => MvPolynomial.map φ (G₂ j)) i :=
  map_aeval_mvPoly φ G₂ (G₁ i)

private lemma map_iterG {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    (G : Fin r → MvPolynomial (Fin r) R) (n : ℕ) (i : Fin r) :
    MvPolynomial.map φ (iterG G n i) = iterG (fun j => MvPolynomial.map φ (G j)) n i := by
  induction n generalizing i with
  | zero => simp [iterG]
  | succ n ih =>
    dsimp only [iterG]
    rw [map_compG]
    have hfun : (fun j => MvPolynomial.map φ (iterG G n j)) =
        iterG (fun j => MvPolynomial.map φ (G j)) n := funext ih
    rw [hfun]

private lemma map_eval_mvPoly {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    (P : MvPolynomial (Fin r) R) (x : Fin r → R) :
    φ (MvPolynomial.eval x P) = MvPolynomial.eval (fun j => φ (x j)) (MvPolynomial.map φ P) := by
  have h1 := mvPoly_hom_eval₂ (RingHom.id R) φ x P
  change φ (MvPolynomial.eval x P) = MvPolynomial.eval₂ (φ.comp (RingHom.id R)) (fun j => φ (x j)) P at h1
  rw [RingHom.comp_id] at h1
  rw [h1, MvPolynomial.eval_map]

private lemma map_evalG {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    (G : Fin r → MvPolynomial (Fin r) R) (x : Fin r → R) (i : Fin r) :
    φ (evalG G x i) = evalG (fun j => MvPolynomial.map φ (G j)) (fun j => φ (x j)) i :=
  map_eval_mvPoly φ (G i) x

private lemma map_jacG {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    (G : Fin r → MvPolynomial (Fin r) R) (x : Fin r → R) :
    (jacG G x).map φ = jacG (fun j => MvPolynomial.map φ (G j)) (fun j => φ (x j)) := by
  ext i j
  simp only [Matrix.map_apply, jacG]
  rw [MvPolynomial.pderiv_map]
  exact map_eval_mvPoly φ (MvPolynomial.pderiv j (G i)) x

/-- Over a field `𝔽`, if `A₀` preserves `ker C₀` and is injective on `ker C₀`,
then there exists `B` such that `A₀ + B * C₀` has a right inverse! -/
private lemma exists_right_invertible_add_mul {𝔽 : Type} [Field 𝔽] {r s : ℕ}
    (A₀ : Matrix (Fin r) (Fin r) 𝔽) (C₀ : Matrix (Fin s) (Fin r) 𝔽)
    (hpres : ∀ v : Fin r → 𝔽, C₀.mulVec v = 0 → C₀.mulVec (A₀.mulVec v) = 0)
    (hinjK : ∀ v : Fin r → 𝔽, C₀.mulVec v = 0 → A₀.mulVec v = 0 → v = 0) :
    ∃ (B : Matrix (Fin r) (Fin s) 𝔽) (M_inv : Matrix (Fin r) (Fin r) 𝔽),
      (A₀ + B * C₀) * M_inv = 1 := by
  classical
  let fA : (Fin r → 𝔽) →ₗ[𝔽] (Fin r → 𝔽) := Matrix.toLin' A₀
  let fC : (Fin r → 𝔽) →ₗ[𝔽] (Fin s → 𝔽) := Matrix.toLin' C₀
  let K : Submodule 𝔽 (Fin r → 𝔽) := LinearMap.ker fC
  obtain ⟨U, hKU⟩ := Submodule.exists_isCompl K
  let W : Submodule 𝔽 (Fin s → 𝔽) := LinearMap.range fC
  let fCU : U →ₗ[𝔽] W :=
    LinearMap.codRestrict W (fC.comp U.subtype) (fun u => ⟨u.1, rfl⟩)
  have hfCU_inj : Function.Injective fCU := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 : fC u.1 = 0 := congrArg Subtype.val hu
    have hmem : u.1 ∈ K ⊓ U := ⟨h1, u.2⟩
    rw [hKU.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hfCU_surj : Function.Surjective fCU := by
    rintro ⟨_, ⟨v, rfl⟩⟩
    have hv_top : v ∈ K ⊔ U := by rw [hKU.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv_top with ⟨k₀, hk₀, u₀, hu₀, rfl⟩
    refine ⟨⟨u₀, hu₀⟩, Subtype.ext ?_⟩
    change fC u₀ = fC (k₀ + u₀)
    have hk0 : fC k₀ = 0 := hk₀
    rw [map_add, hk0, zero_add]
  let eUW : U ≃ₗ[𝔽] W := LinearEquiv.ofBijective fCU ⟨hfCU_inj, hfCU_surj⟩
  let L₀ : W →ₗ[𝔽] (Fin r → 𝔽) :=
    U.subtype.comp eUW.symm.toLinearMap - (fA.comp U.subtype).comp eUW.symm.toLinearMap
  obtain ⟨Wc, hWWc⟩ := Submodule.exists_isCompl W
  let L : (Fin s → 𝔽) →ₗ[𝔽] (Fin r → 𝔽) :=
    (L₀.coprod (0 : Wc →ₗ[𝔽] (Fin r → 𝔽))).comp (Submodule.prodEquivOfIsCompl W Wc hWWc).symm.toLinearMap
  have hL_on_W : ∀ w : W, L w.1 = L₀ w := fun w => by
    dsimp only [L]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Submodule.prodEquivOfIsCompl_symm_apply_left, LinearMap.coprod_apply, map_zero, add_zero]
  let B : Matrix (Fin r) (Fin s) 𝔽 := LinearMap.toMatrix' L
  have hBC_apply : ∀ v : Fin r → 𝔽, ((A₀ + B * C₀).mulVec v) = fA v + L (fC v) := fun v => by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    change fA v + (Matrix.toLin' B) (fC v) = fA v + L (fC v)
    rw [Matrix.toLin'_toMatrix']
  have hM_inj : Function.Injective (Matrix.toLin' (A₀ + B * C₀)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    change (A₀ + B * C₀).mulVec v = 0 at hv
    rw [hBC_apply] at hv
    have hv_top : v ∈ K ⊔ U := by rw [hKU.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv_top with ⟨k₀, hk₀, u₀, hu₀, rfl⟩
    have hk0 : fC k₀ = 0 := hk₀
    have hfC_sum : fC (k₀ + u₀) = fC u₀ := by rw [map_add, hk0, zero_add]
    have hw_eq : (⟨fC u₀, ⟨u₀, rfl⟩⟩ : W) = eUW ⟨u₀, hu₀⟩ := rfl
    have hL_val : L (fC (k₀ + u₀)) = u₀ - fA u₀ := by
      rw [hfC_sum]
      change L (⟨fC u₀, ⟨u₀, rfl⟩⟩ : W).1 = _
      rw [hL_on_W, hw_eq]
      dsimp only [L₀]
      simp [eUW.symm_apply_apply]
    rw [map_add, hL_val] at hv
    have hsum0 : fA k₀ + u₀ = 0 := by
      have : fA k₀ + fA u₀ + (u₀ - fA u₀) = fA k₀ + u₀ := by abel
      rwa [this] at hv
    have hfAk_mem : fA k₀ ∈ K := hpres k₀ hk₀
    have hu0_mem_K : u₀ ∈ K := by
      have : u₀ = -fA k₀ := eq_neg_of_add_eq_zero_right hsum0
      rw [this]; exact K.neg_mem hfAk_mem
    have hu0_zero : u₀ = 0 := by
      have : u₀ ∈ K ⊓ U := ⟨hu0_mem_K, hu₀⟩
      rwa [hKU.inf_eq_bot, Submodule.mem_bot] at this
    rw [hu0_zero, add_zero] at hsum0 ⊢
    exact hinjK k₀ hk₀ hsum0
  have hM_surj : Function.Surjective (Matrix.toLin' (A₀ + B * C₀)) :=
    LinearMap.surjective_of_injective hM_inj
  choose col hcol using fun j : Fin r => hM_surj (fun i => if i = j then (1 : 𝔽) else 0)
  let M_inv : Matrix (Fin r) (Fin r) 𝔽 := fun i j => col j i
  refine ⟨B, M_inv, ?_⟩
  ext i j
  have hj := congrFun (hcol j) i
  change ((A₀ + B * C₀).mulVec (col j)) i = (if i = j then (1 : 𝔽) else 0) at hj
  have hmul_eq : ((A₀ + B * C₀) * M_inv) i j = ((A₀ + B * C₀).mulVec (col j)) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, M_inv]
  rw [hmul_eq, hj, Matrix.one_apply]

/-- Any matrix over `ZMod p` admitting a right inverse has its `(p^(r*r))!`-th power equal to `1`. -/
private lemma matrix_pow_univ_eq_one {p r : ℕ} [Fact p.Prime]
    (M M_inv : Matrix (Fin r) (Fin r) (ZMod p)) (hinv : M * M_inv = 1) :
    M ^ ((p ^ (r * r)).factorial) = 1 := by
  have hpow_cancel : ∀ k : ℕ, M ^ k * M_inv ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : M ^ (k + 1) * M_inv ^ (k + 1) = M ^ k * (M * M_inv) * M_inv ^ k := by
        rw [pow_succ, pow_succ']
        simp only [Matrix.mul_assoc]
      rw [this, hinv, Matrix.mul_one, ih]
  have hcard : Fintype.card (Matrix (Fin r) (Fin r) (ZMod p)) <
      Fintype.card (Fin (p ^ (r * r) + 1)) := by
    simp only [Matrix, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    exact Nat.lt_succ_self _
  obtain ⟨u₁, u₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun u : Fin (p ^ (r * r) + 1) => M ^ u.1) hcard
  obtain ⟨k₁, k₂, hk_lt, hk_le, hkeq⟩ :
      ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ k₂ ≤ p ^ (r * r) ∧ M ^ k₁ = M ^ k₂ := by
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨u₁.1, u₂.1, h, Nat.lt_succ_iff.mp u₂.2, heq⟩
    · exact ⟨u₂.1, u₁.1, h, Nat.lt_succ_iff.mp u₁.2, heq.symm⟩
  let δ : ℕ := k₂ - k₁
  have hδ_pos : 1 ≤ δ := by omega
  have hδ_le : δ ≤ p ^ (r * r) := by omega
  have hMδ : M ^ δ = 1 := by
    have hk₂_eq : k₂ = δ + k₁ := by omega
    rw [hk₂_eq, pow_add] at hkeq
    calc M ^ δ = M ^ δ * (M ^ k₁ * M_inv ^ k₁) := by rw [hpow_cancel k₁, Matrix.mul_one]
      _ = (M ^ δ * M ^ k₁) * M_inv ^ k₁ := by rw [Matrix.mul_assoc]
      _ = M ^ k₁ * M_inv ^ k₁ := by rw [← hkeq]
      _ = 1 := hpow_cancel k₁
  obtain ⟨t, ht⟩ := Nat.dvd_factorial hδ_pos hδ_le
  rw [ht, pow_mul, hMδ, one_pow]

private lemma toZMod_eq_zero_iff_p_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ∃ y : ℤ_[p], x = (p : ℤ_[p]) * y := by
  have h1 : PadicInt.toZMod x = 0 ↔ x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := Iff.rfl
  rw [h1, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hy⟩⟩

private lemma toZMod_p {p : ℕ} [Fact p.Prime] : PadicInt.toZMod (p : ℤ_[p]) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

private lemma toZMod_natCast_val {p : ℕ} [Fact p.Prime] (u : ZMod p) :
    PadicInt.toZMod (u.val : ℤ_[p]) = u := by
  rw [map_natCast, ZMod.natCast_zmod_val]

-- ============================================================
-- Module 4: Poonen's Residue-Disc Blowup & Difference Operator
-- ============================================================

/-- Order-2 polynomial Taylor decomposition around `z_a` in `ℤ_[p][X_1, ..., X_r]`. -/
private lemma mvPoly_taylor_blowup {p : ℕ} [Fact p.Prime] {r : ℕ}
    (z_a : Fin r → ℤ_[p]) (P : MvPolynomial (Fin r) ℤ_[p]) :
    ∃ R_P : MvPolynomial (Fin r) ℤ_[p],
      MvPolynomial.aeval (fun j : Fin r => MvPolynomial.C (z_a j) + MvPolynomial.C (p : ℤ_[p]) * MvPolynomial.X j) P =
        MvPolynomial.C (MvPolynomial.eval z_a P) +
        MvPolynomial.C (p : ℤ_[p]) *
          (∑ j : Fin r, MvPolynomial.C (MvPolynomial.eval z_a (MvPolynomial.pderiv j P)) * MvPolynomial.X j) +
        MvPolynomial.C ((p : ℤ_[p]) ^ 2) * R_P := by
  induction P using MvPolynomial.induction_on with
  | h_C c =>
    refine ⟨0, ?_⟩
    simp
  | h_add P₁ P₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨R₁, hR₁⟩
    rcases ih₂ with ⟨R₂, hR₂⟩
    refine ⟨R₁ + R₂, ?_⟩
    rw [map_add, hR₁, hR₂]
    simp only [map_add, add_mul, Finset.sum_add_distrib, mul_add]
    ring
  | h_X P₁ k ih =>
    rcases ih with ⟨R₁, hR₁⟩
    set L₁ : MvPolynomial (Fin r) ℤ_[p] :=
      ∑ j : Fin r, MvPolynomial.C (MvPolynomial.eval z_a (MvPolynomial.pderiv j P₁)) * MvPolynomial.X j
    refine ⟨L₁ * MvPolynomial.X k +
      R₁ * (MvPolynomial.C (z_a k) + MvPolynomial.C (p : ℤ_[p]) * MvPolynomial.X k), ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, hR₁]
    have hL_prod :
        (∑ j : Fin r, MvPolynomial.C (MvPolynomial.eval z_a (MvPolynomial.pderiv j (P₁ * MvPolynomial.X k))) *
          MvPolynomial.X j) =
        MvPolynomial.C (z_a k) * L₁ + MvPolynomial.C (MvPolynomial.eval z_a P₁) * MvPolynomial.X k := by
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X,
        add_mul, Finset.sum_add_distrib, MvPolynomial.pderiv_X, Pi.single_apply]
      congr 1
      · dsimp only [L₁]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hL_prod, map_mul, MvPolynomial.eval_X, MvPolynomial.C_mul, MvPolynomial.C_pow]
    ring

/-- Given `G₂ : Fin r → MvPolynomial (Fin r) ℤ_[p]` fixing `z_a` mod `p` with `jacG G₂ z_a ≡ I_r (mod p)`,
and any polynomial `H : MvPolynomial (Fin r) ℤ_[p]`, there exists a sequence `b : ℕ → ℤ_[p]` such that
for all `n : ℕ`, `eval ((evalG G₂)^[p * n] z_a) H = ∑ m ∈ range (n + 1), (n.choose m : ℤ_[p]) * p^m * b m`. -/
private lemma poonen_binomial_expansion {p r : ℕ} [Fact p.Prime]
    (z_a : Fin r → ℤ_[p])
    (G₂ : Fin r → MvPolynomial (Fin r) ℤ_[p])
    (hfix : ∀ i : Fin r, PadicInt.toZMod (evalG G₂ z_a i - z_a i) = 0)
    (hjac : ∀ i j : Fin r, PadicInt.toZMod (jacG G₂ z_a i j - (if i = j then 1 else 0)) = 0)
    (H : MvPolynomial (Fin r) ℤ_[p]) :
    ∃ b : ℕ → ℤ_[p], ∀ n : ℕ,
      MvPolynomial.eval ((evalG G₂)^[p * n] z_a) H =
        ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℤ_[p]) * (p : ℤ_[p]) ^ m * b m := by
  classical
  choose v₀ hv₀ using fun i => (toZMod_eq_zero_iff_p_dvd _).mp (hfix i)
  choose B_mat hB_mat using fun i j => (toZMod_eq_zero_iff_p_dvd _).mp (hjac i j)
  choose R_G hR_G using fun i => mvPoly_taylor_blowup z_a (G₂ i)
  let G_tilde : Fin r → MvPolynomial (Fin r) ℤ_[p] := fun i =>
    MvPolynomial.C (v₀ i) + MvPolynomial.X i +
      MvPolynomial.C (p : ℤ_[p]) *
        ((∑ j : Fin r, MvPolynomial.C (B_mat i j) * MvPolynomial.X j) + R_G i)
  have hG_tilde_eval : ∀ (w : Fin r → ℤ_[p]) (i : Fin r),
      evalG G₂ (fun j => z_a j + (p : ℤ_[p]) * w j) i = z_a i + (p : ℤ_[p]) * evalG G_tilde w i := by
    intro w i
    dsimp only [evalG]
    have h1 : MvPolynomial.eval (fun j => z_a j + (p : ℤ_[p]) * w j) (G₂ i) =
        MvPolynomial.eval w
          (MvPolynomial.aeval (fun j => MvPolynomial.C (z_a j) + MvPolynomial.C (p : ℤ_[p]) * MvPolynomial.X j)
            (G₂ i)) := by
      have := eval_aeval_eq
        (fun j : Fin r => MvPolynomial.C (z_a j) + MvPolynomial.C (p : ℤ_[p]) * MvPolynomial.X j) w (G₂ i)
      rw [this]
      have hpt : (evalG (fun j : Fin r => MvPolynomial.C (z_a j) + MvPolynomial.C (p : ℤ_[p]) * MvPolynomial.X j) w) =
          (fun j => z_a j + (p : ℤ_[p]) * w j) := by ext j; simp [evalG]
      rw [hpt]
    rw [h1, hR_G i]
    have hv₀_eq : MvPolynomial.eval z_a (G₂ i) = z_a i + (p : ℤ_[p]) * v₀ i :=
      eq_add_of_sub_eq' (hv₀ i)
    have hB_eq : ∀ j : Fin r, MvPolynomial.eval z_a (MvPolynomial.pderiv j (G₂ i)) =
        (if i = j then 1 else 0) + (p : ℤ_[p]) * B_mat i j :=
      fun j => eq_add_of_sub_eq' (hB_mat i j)
    simp only [G_tilde, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      map_sum, hv₀_eq, hB_eq]
    have hdelta : (∑ x : Fin r, ((if i = x then (1 : ℤ_[p]) else 0) + (p : ℤ_[p]) * B_mat i x) * w x) =
        w i + (p : ℤ_[p]) * ∑ x : Fin r, B_mat i x * w x := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdelta]
    ring
  have hG_tilde_iter : ∀ (k : ℕ) (w : Fin r → ℤ_[p]),
      (evalG G₂)^[k] (fun j => z_a j + (p : ℤ_[p]) * w j) =
        fun j => z_a j + (p : ℤ_[p]) * ((evalG G_tilde)^[k] w j) := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      ext i
      exact hG_tilde_eval _ i
  have hG_tilde_mod : ∀ i : Fin r,
      MvPolynomial.map PadicInt.toZMod (G_tilde i) =
        MvPolynomial.C (PadicInt.toZMod (v₀ i)) + MvPolynomial.X i := by
    intro i
    dsimp only [G_tilde]
    simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, toZMod_p, map_zero, zero_mul, add_zero]
  have hiter_mod : ∀ (k : ℕ) (i : Fin r),
      MvPolynomial.map PadicInt.toZMod (iterG G_tilde k i) =
        MvPolynomial.C ((k : ZMod p) * PadicInt.toZMod (v₀ i)) + MvPolynomial.X i := by
    intro k
    induction k with
    | zero => intro i; simp [iterG]
    | succ k ih =>
      intro i
      dsimp only [iterG]
      rw [map_compG, compG, hG_tilde_mod i]
      simp only [map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ih i]
      rw [MvPolynomial.algebraMap_eq, ← add_assoc, ← MvPolynomial.C_add]
      congr 2
      push_cast
      ring
  let Ψ : Fin r → MvPolynomial (Fin r) ℤ_[p] := iterG G_tilde p
  have hΨ_mod : ∀ i : Fin r, MvPolynomial.map PadicInt.toZMod (Ψ i) = MvPolynomial.X i := by
    intro i
    dsimp only [Ψ]
    rw [hiter_mod p i, ZMod.natCast_self, zero_mul, map_zero, zero_add]
  let Φ : MvPolynomial (Fin r) ℤ_[p] →ₐ[ℤ_[p]] MvPolynomial (Fin r) ℤ_[p] := MvPolynomial.aeval Ψ
  have hΦ_iter_eval : ∀ (n : ℕ) (w : Fin r → ℤ_[p]) (Q : MvPolynomial (Fin r) ℤ_[p]),
      MvPolynomial.eval w (((Φ.toLinearMap ^ n) Q)) = MvPolynomial.eval ((evalG Ψ)^[n] w) Q := by
    intro n
    induction n with
    | zero => intro w Q; rfl
    | succ n ih =>
      intro w Q
      have hpow : (Φ.toLinearMap ^ (n + 1)) Q = (Φ.toLinearMap ^ n) (Φ Q) := by
        rw [pow_succ]; rfl
      rw [hpow, ih, Function.iterate_succ_apply']
      exact eval_aeval_eq Ψ _ Q
  let Δ : MvPolynomial (Fin r) ℤ_[p] →ₗ[ℤ_[p]] MvPolynomial (Fin r) ℤ_[p] :=
    Φ.toLinearMap - LinearMap.id
  have hΔ_mod : ∀ Q : MvPolynomial (Fin r) ℤ_[p],
      MvPolynomial.map PadicInt.toZMod (Δ Q) = 0 := by
    intro Q
    change MvPolynomial.map PadicInt.toZMod (Φ Q - Q) = 0
    rw [map_sub, sub_eq_zero]
    have hcomp : (MvPolynomial.map PadicInt.toZMod).comp Φ.toRingHom =
        MvPolynomial.map PadicInt.toZMod := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [Φ]
      · intro i
        change MvPolynomial.map PadicInt.toZMod (MvPolynomial.aeval Ψ (MvPolynomial.X i)) =
          MvPolynomial.map PadicInt.toZMod (MvPolynomial.X i)
        rw [MvPolynomial.aeval_X, hΨ_mod i, MvPolynomial.map_X]
    exact RingHom.congr_fun hcomp Q
  have hdiv_p : ∀ Q : MvPolynomial (Fin r) ℤ_[p],
      MvPolynomial.map PadicInt.toZMod Q = 0 →
      ∃ Q' : MvPolynomial (Fin r) ℤ_[p], Q = (p : ℤ_[p]) • Q' := by
    intro Q hQ
    have hcoeff : ∀ d : Fin r →₀ ℕ, ∃ c : ℤ_[p], Q.coeff d = (p : ℤ_[p]) * c := fun d => by
      have hd0 : PadicInt.toZMod (Q.coeff d) = 0 := by
        have := congrArg (MvPolynomial.coeff d) hQ
        simpa [MvPolynomial.coeff_map] using this
      exact (toZMod_eq_zero_iff_p_dvd _).mp hd0
    choose c hc using hcoeff
    refine ⟨∑ d ∈ Q.support, MvPolynomial.monomial d (c d), ?_⟩
    rw [Finset.smul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, hc d]
  let stepDiv : MvPolynomial (Fin r) ℤ_[p] → MvPolynomial (Fin r) ℤ_[p] :=
    fun Q => (hdiv_p (Δ Q) (hΔ_mod Q)).choose
  have hstepDiv : ∀ Q, Δ Q = (p : ℤ_[p]) • stepDiv Q :=
    fun Q => (hdiv_p (Δ Q) (hΔ_mod Q)).choose_spec
  let Q₀ : MvPolynomial (Fin r) ℤ_[p] :=
    MvPolynomial.aeval (fun j => MvPolynomial.C (z_a j) + MvPolynomial.C (p : ℤ_[p]) * MvPolynomial.X j) H
  let R_seq : ℕ → MvPolynomial (Fin r) ℤ_[p] := fun m => stepDiv^[m] Q₀
  have hΔ_pow : ∀ m : ℕ, (Δ ^ m) Q₀ = ((p : ℤ_[p]) ^ m) • R_seq m := by
    intro m
    induction m with
    | zero => simp [R_seq]
    | succ m ih =>
      have h1 : (Δ ^ (m + 1)) Q₀ = Δ ((Δ ^ m) Q₀) := by rw [pow_succ']; rfl
      have hR_succ : stepDiv (R_seq m) = R_seq (m + 1) :=
        (Function.iterate_succ_apply' stepDiv m Q₀).symm
      rw [h1, ih, LinearMap.map_smul, hstepDiv, smul_smul, hR_succ, pow_succ]
  refine ⟨fun m => MvPolynomial.eval 0 (R_seq m), fun n => ?_⟩
  have hpoint : (evalG G₂)^[p * n] z_a =
      fun j => z_a j + (p : ℤ_[p]) * ((evalG Ψ)^[n] 0 j) := by
    have hz0 : z_a = fun j => z_a j + (p : ℤ_[p]) * (0 : Fin r → ℤ_[p]) j := by ext j; simp
    conv_lhs => rw [hz0]
    rw [hG_tilde_iter (p * n) 0]
    have hΨ_eq : evalG Ψ = (evalG G_tilde)^[p] := funext (evalG_iterG G_tilde p)
    rw [hΨ_eq, ← Function.iterate_mul]
  rw [hpoint]
  have hQ₀_eval : MvPolynomial.eval (fun j => z_a j + (p : ℤ_[p]) * ((evalG Ψ)^[n] 0 j)) H =
      MvPolynomial.eval ((evalG Ψ)^[n] 0) Q₀ := by
    dsimp only [Q₀]
    rw [eval_aeval_eq]
    have hpt : (evalG (fun j => MvPolynomial.C (z_a j) + MvPolynomial.C (p : ℤ_[p]) * MvPolynomial.X j)
        ((evalG Ψ)^[n] 0)) = (fun j => z_a j + (p : ℤ_[p]) * ((evalG Ψ)^[n] 0 j)) := by
      ext j; simp [evalG]
    rw [hpt]
  rw [hQ₀_eval, ← hΦ_iter_eval n 0 Q₀]
  have hΦ_eq : Φ.toLinearMap = Δ + LinearMap.id := by dsimp only [Δ]; abel
  have hcomm : Commute Δ (LinearMap.id : MvPolynomial (Fin r) ℤ_[p] →ₗ[ℤ_[p]] MvPolynomial (Fin r) ℤ_[p]) :=
    Commute.one_right Δ
  have hbinom := hcomm.add_pow n
  rw [hΦ_eq, hbinom]
  simp only [LinearMap.one_eq_id]
  have hid_pow : ∀ k : ℕ, (LinearMap.id : MvPolynomial (Fin r) ℤ_[p] →ₗ[ℤ_[p]] MvPolynomial (Fin r) ℤ_[p]) ^ k = 1 :=
    fun k => one_pow k
  simp_rw [hid_pow, mul_one]
  have hnsmul_apply : ∀ (k : ℕ) (L : MvPolynomial (Fin r) ℤ_[p] →ₗ[ℤ_[p]] MvPolynomial (Fin r) ℤ_[p])
      (Q : MvPolynomial (Fin r) ℤ_[p]), (k • L) Q = k • (L Q) := by
    intro k L Q
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, succ_nsmul, LinearMap.add_apply, ih]
  rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hmul_nat :
      (Δ ^ m) * (n.choose m : MvPolynomial (Fin r) ℤ_[p] →ₗ[ℤ_[p]] MvPolynomial (Fin r) ℤ_[p]) =
        n.choose m • (Δ ^ m) := by
    rw [← Nat.cast_comm, ← nsmul_eq_mul]
  rw [hmul_nat, hnsmul_apply, hΔ_pow m, map_nsmul, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.eval_C, nsmul_eq_mul, ← mul_assoc]

-- ============================================================
-- Module 5: Power Series Interpolation & Strassmann's Theorem
-- ============================================================

private lemma padic_tsum_norm_le {p : ℕ} [Fact p.Prime] {f : ℕ → ℚ_[p]} (hf : Summable f)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k : ℕ, ‖f k‖ ≤ B) :
    ‖∑' k : ℕ, f k‖ ≤ B := by
  have htend : Filter.Tendsto (fun N => ‖∑ k ∈ Finset.range N, f k‖)
      Filter.atTop (nhds ‖∑' k : ℕ, f k‖) :=
    (continuous_norm.tendsto _).comp hf.hasSum.tendsto_sum_nat
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
  induction N with
  | zero => rw [Finset.range_zero, Finset.sum_empty, norm_zero]; exact hB0
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact le_trans (padicNormE.nonarchimedean _ _) (max_le ih (hB N))

private lemma padic_finset_sum_norm_le {p : ℕ} [Fact p.Prime] {ι : Type}
    (s : Finset ι) (f : ι → ℚ_[p]) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, norm_zero]; exact hB0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (padicNormE.nonarchimedean _ _)
      (max_le (hB a (Finset.mem_insert_self a s))
        (ih fun i hi => hB i (Finset.mem_insert_of_mem hi)))

/-- Helper: given `c : ℕ → ℚ_[p]` with `‖c k‖ ≤ C * r^k` (`0 < r < 1`) and `∀ k > N, ‖c k‖ < M` (`0 < M`),
there is a uniform bound `M₁ < M` (`0 ≤ M₁`) with `∀ k > N, ‖c k‖ ≤ M₁`. -/
private lemma exists_strict_subbound_tail {p : ℕ} [Fact p.Prime]
    {c : ℕ → ℚ_[p]} {C r M : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hM : 0 < M)
    (hdec : ∀ k, ‖c k‖ ≤ C * r ^ k) (htail : ∀ k > N, ‖c k‖ < M) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ M₁ < M ∧ ∀ k > N, ‖c k‖ ≤ M₁ := by
  have htend : Filter.Tendsto (fun k : ℕ => C * r ^ k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using Filter.Tendsto.const_mul C (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
  have hev : ∀ᶠ k in Filter.atTop, C * r ^ k < M / 2 :=
    htend.eventually (gt_mem_nhds (half_pos hM))
  rcases Filter.eventually_atTop.mp hev with ⟨K₀, hK₀⟩
  let K₁ : ℕ := max (N + 1) K₀
  let S : Finset ℕ := Finset.Ico (N + 1) K₁
  by_cases hSne : S.Nonempty
  · let mS : ℝ := S.sup' hSne (fun k => ‖c k‖)
    have hmS_lt : mS < M :=
      (Finset.sup'_lt_iff hSne).mpr fun k hk => htail k (by have := (Finset.mem_Ico.mp hk).1; omega)
    refine ⟨max (M / 2) mS, le_trans (by linarith) (le_max_left _ _), max_lt (by linarith) hmS_lt, ?_⟩
    intro k hk
    by_cases hkK : k < K₁
    · have hmem : k ∈ S := Finset.mem_Ico.mpr ⟨by omega, hkK⟩
      exact le_trans (Finset.le_sup' (fun j => ‖c j‖) hmem) (le_max_right _ _)
    · have hge : K₀ ≤ k := le_trans (le_max_right _ _) (not_lt.mp hkK)
      exact le_trans (hdec k) (le_trans (hK₀ k hge).le (le_max_left _ _))
  · refine ⟨M / 2, by linarith, by linarith, ?_⟩
    intro k hk
    have hkK : K₁ ≤ k := by
      by_contra hlt
      exact hSne ⟨k, Finset.mem_Ico.mpr ⟨by omega, not_le.mp hlt⟩⟩
    exact le_trans (hdec k) (hK₀ k (le_trans (le_max_right _ _) hkK)).le

/-- **Strassmann's Theorem** for exponentially decaying `p`-adic power series on the unit disc. -/
private lemma strassmann_finite_roots {p : ℕ} [Fact p.Prime] :
    ∀ (N : ℕ) {c : ℕ → ℚ_[p]} {C r M : ℝ},
      0 < r → r < 1 → 0 < M → 0 ≤ C →
      (∀ k : ℕ, ‖c k‖ ≤ C * r ^ k) →
      ‖c N‖ = M →
      (∀ k : ℕ, ‖c k‖ ≤ M) →
      (∀ k > N, ‖c k‖ < M) →
      { z : ℚ_[p] | ‖z‖ ≤ 1 ∧ (∑' k : ℕ, c k * z ^ k) = 0 }.Finite
  | 0, c, C, r, M, hr0, hr1, hM, hC, hdec, hc0, _, htail => by
    have hempty : { z : ℚ_[p] | ‖z‖ ≤ 1 ∧ (∑' k : ℕ, c k * z ^ k) = 0 } = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz1 hsum0
      obtain ⟨M₁, hM₁_nonneg, hM₁_lt, hM₁_bound⟩ :=
        exists_strict_subbound_tail (N := 0) hr0 hr1 hM hdec htail
      have hsumm : Summable (fun k : ℕ => c k * z ^ k) :=
        Summable.of_norm_bounded (fun k => C * r ^ k)
          ((summable_geometric_of_lt_one hr0.le hr1).mul_left C)
          (fun k => by
            rw [norm_mul, norm_pow]
            exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)) (hdec k))
      have hsplit := sum_add_tsum_nat_add 1 hsumm
      rw [hsum0, Finset.sum_range_one, pow_zero, mul_one] at hsplit
      have hc0_eq : c 0 = -(∑' k : ℕ, c (k + 1) * z ^ (k + 1)) := eq_neg_of_add_eq_zero_left hsplit
      have htsumm : Summable (fun k : ℕ => c (k + 1) * z ^ (k + 1)) :=
        hsumm.comp_injective (add_left_injective 1)
      have htail_le : ‖∑' k : ℕ, c (k + 1) * z ^ (k + 1)‖ ≤ M₁ :=
        padic_tsum_norm_le htsumm hM₁_nonneg fun k => by
          rw [norm_mul, norm_pow]
          exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1))
            (hM₁_bound (k + 1) (by omega))
      have hcontr : M ≤ M₁ := by
        rw [← hc0, hc0_eq, norm_neg]
        exact htail_le
      linarith
    rw [hempty]
    exact Set.finite_empty
  | D + 1, c, C, r, M, hr0, hr1, hM, hC, hdec, hcN, hall_le, htail => by
    by_cases hne : { z : ℚ_[p] | ‖z‖ ≤ 1 ∧ (∑' k : ℕ, c k * z ^ k) = 0 }.Nonempty
    · obtain ⟨z₀, hz₀_le, hz₀_root⟩ := hne
      obtain ⟨M₁, hM₁_nonneg, hM₁_lt, hM₁_bound⟩ :=
        exists_strict_subbound_tail (N := D + 1) hr0 hr1 hM hdec htail
      have h1mr : 0 < 1 - r := sub_pos.mpr hr1
      let C' : ℝ := C * r / (1 - r)
      have hC'_nonneg : 0 ≤ C' := div_nonneg (mul_nonneg hC hr0.le) h1mr.le
      have hsumm_d : ∀ j : ℕ, Summable (fun m : ℕ => c (j + 1 + m) * z₀ ^ m) := fun j =>
        Summable.of_norm_bounded (fun m => (C * r ^ (j + 1)) * r ^ m)
          ((summable_geometric_of_lt_one hr0.le hr1).mul_left _)
          (fun m => by
            rw [norm_mul, norm_pow]
            calc ‖c (j + 1 + m)‖ * ‖z₀‖ ^ m ≤ ‖c (j + 1 + m)‖ :=
                  mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz₀_le)
              _ ≤ C * r ^ (j + 1 + m) := hdec (j + 1 + m)
              _ = (C * r ^ (j + 1)) * r ^ m := by rw [pow_add]; ring)
      let d : ℕ → ℚ_[p] := fun j => ∑' m : ℕ, c (j + 1 + m) * z₀ ^ m
      have hd_dec : ∀ j : ℕ, ‖d j‖ ≤ C' * r ^ j := fun j => by
        refine padic_tsum_norm_le (hsumm_d j) (mul_nonneg hC'_nonneg (pow_nonneg hr0.le j)) fun m => ?_
        rw [norm_mul, norm_pow]
        calc ‖c (j + 1 + m)‖ * ‖z₀‖ ^ m ≤ C * r ^ (j + 1 + m) :=
              le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz₀_le)) (hdec _)
          _ ≤ C * r ^ (j + 1) := by
              rw [pow_add, ← mul_assoc]
              exact mul_le_of_le_one_right (mul_nonneg hC (pow_nonneg hr0.le _))
                (pow_le_one₀ hr0.le hr1.le)
          _ ≤ C' * r ^ j := by
              dsimp only [C']
              rw [pow_succ, div_mul_eq_mul_div, le_div_iff₀ h1mr]
              have hr_le1 : 1 - r ≤ 1 := by linarith
              calc (C * (r ^ j * r)) * (1 - r) ≤ (C * (r ^ j * r)) * 1 :=
                    mul_le_mul_of_nonneg_left hr_le1 (by positivity)
                _ = C * r * r ^ j := by ring
      have hd_all : ∀ j : ℕ, ‖d j‖ ≤ M := fun j =>
        padic_tsum_norm_le (hsumm_d j) hM.le fun m => by
          rw [norm_mul, norm_pow]
          exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz₀_le))
            (hall_le _)
      have hd_tail : ∀ j > D, ‖d j‖ < M := fun j hj =>
        lt_of_le_of_lt
          (padic_tsum_norm_le (hsumm_d j) hM₁_nonneg fun m => by
            rw [norm_mul, norm_pow]
            exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz₀_le))
              (hM₁_bound (j + 1 + m) (by omega)))
          hM₁_lt
      have hd_rec : ∀ j : ℕ, d j - z₀ * d (j + 1) = c (j + 1) := fun j => by
        have hsplit := sum_add_tsum_nat_add 1 (hsumm_d j)
        rw [Finset.sum_range_one, add_zero, pow_zero, mul_one] at hsplit
        have htail_eq : (∑' m : ℕ, c (j + 1 + (m + 1)) * z₀ ^ (m + 1)) = z₀ * d (j + 1) := by
          dsimp only [d]
          rw [← tsum_mul_left]
          congr 1; ext m
          have hidx : j + 1 + (m + 1) = j + 1 + 1 + m := by omega
          rw [hidx, pow_succ]
          ring
        rw [htail_eq] at hsplit
        dsimp only [d] at hsplit ⊢
        linear_combination -hsplit
      have hd_D : ‖d D‖ = M := by
        have heq : d D = c (D + 1) + z₀ * d (D + 1) := by linear_combination hd_rec D
        have hlt_M : ‖z₀ * d (D + 1)‖ < M := by
          rw [norm_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hz₀_le) (hd_tail (D + 1) (by omega))
        have hlt : ‖z₀ * d (D + 1)‖ < ‖c (D + 1)‖ := by rwa [hcN]
        rw [heq, padicNormE.add_eq_max_of_ne (ne_of_gt hlt), hcN, max_eq_left hlt_M.le]
      have hd0_z0 : c 0 + z₀ * d 0 = 0 := by
        have hsumm0 : Summable (fun k : ℕ => c k * z₀ ^ k) :=
          Summable.of_norm_bounded (fun k => C * r ^ k)
            ((summable_geometric_of_lt_one hr0.le hr1).mul_left C)
            (fun k => by
              rw [norm_mul, norm_pow]
              exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz₀_le)) (hdec k))
        have hsplit := sum_add_tsum_nat_add 1 hsumm0
        rw [hz₀_root, Finset.sum_range_one, pow_zero, mul_one] at hsplit
        have htail_eq : (∑' k : ℕ, c (k + 1) * z₀ ^ (k + 1)) = z₀ * d 0 := by
          dsimp only [d]
          rw [← tsum_mul_left]
          congr 1; ext m
          rw [pow_succ, show m + 1 = 0 + 1 + m by omega]
          ring
        rwa [htail_eq] at hsplit
      have hfactor : ∀ z : ℚ_[p], ‖z‖ ≤ 1 →
          (∑' k : ℕ, c k * z ^ k) = (z - z₀) * (∑' j : ℕ, d j * z ^ j) := by
        intro z hz1
        have hpart : ∀ K : ℕ,
            (z - z₀) * (∑ j ∈ Finset.range (K + 1), d j * z ^ j) =
              (∑ k ∈ Finset.range (K + 1), c k * z ^ k) + d K * z ^ (K + 1) := by
          intro K
          induction K with
          | zero =>
            simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one]
            linear_combination -hd0_z0
          | succ K ihK =>
            calc (z - z₀) * (∑ j ∈ Finset.range (K + 1 + 1), d j * z ^ j)
                = (z - z₀) * (∑ j ∈ Finset.range (K + 1), d j * z ^ j) +
                    (z - z₀) * (d (K + 1) * z ^ (K + 1)) := by
                  rw [Finset.sum_range_succ, mul_add]
              _ = ((∑ k ∈ Finset.range (K + 1), c k * z ^ k) + d K * z ^ (K + 1)) +
                    (z - z₀) * (d (K + 1) * z ^ (K + 1)) := by
                  rw [ihK]
              _ = ((∑ k ∈ Finset.range (K + 1), c k * z ^ k) + c (K + 1) * z ^ (K + 1)) +
                    d (K + 1) * (z ^ (K + 1) * z) := by
                  linear_combination (z ^ (K + 1)) * (hd_rec K)
              _ = (∑ k ∈ Finset.range (K + 1 + 1), c k * z ^ k) + d (K + 1) * z ^ (K + 1 + 1) := by
                  rw [← Finset.sum_range_succ (fun k => c k * z ^ k) (K + 1), ← pow_succ]
        have hsumm_cz : Summable (fun k : ℕ => c k * z ^ k) :=
          Summable.of_norm_bounded (fun k => C * r ^ k)
            ((summable_geometric_of_lt_one hr0.le hr1).mul_left C)
            (fun k => by
              rw [norm_mul, norm_pow]
              exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)) (hdec k))
        have hsumm_dz : Summable (fun j : ℕ => d j * z ^ j) :=
          Summable.of_norm_bounded (fun j => C' * r ^ j)
            ((summable_geometric_of_lt_one hr0.le hr1).mul_left C')
            (fun j => by
              rw [norm_mul, norm_pow]
              exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)) (hd_dec j))
        have ht1 : Filter.Tendsto (fun K : ℕ => (z - z₀) * (∑ j ∈ Finset.range (K + 1), d j * z ^ j))
            Filter.atTop (nhds ((z - z₀) * (∑' j : ℕ, d j * z ^ j))) :=
          Filter.Tendsto.const_mul (z - z₀) (hsumm_dz.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
        have ht_rem : Filter.Tendsto (fun K : ℕ => d K * z ^ (K + 1)) Filter.atTop (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun K => norm_nonneg _) (fun K => ?_)
            (by simpa only [mul_zero] using Filter.Tendsto.const_mul C' (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1))
          rw [norm_mul, norm_pow]
          exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)) (hd_dec K)
        have ht2 : Filter.Tendsto (fun K : ℕ => (∑ k ∈ Finset.range (K + 1), c k * z ^ k) + d K * z ^ (K + 1))
            Filter.atTop (nhds ((∑' k : ℕ, c k * z ^ k) + 0)) :=
          Filter.Tendsto.add (hsumm_cz.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)) ht_rem
        rw [add_zero] at ht2
        have heq_seq : (fun K : ℕ => (z - z₀) * (∑ j ∈ Finset.range (K + 1), d j * z ^ j)) =
            (fun K : ℕ => (∑ k ∈ Finset.range (K + 1), c k * z ^ k) + d K * z ^ (K + 1)) :=
          funext hpart
        rw [heq_seq] at ht1
        exact tendsto_nhds_unique ht2 ht1
      have hfin_d := strassmann_finite_roots D hr0 hr1 hM hC'_nonneg hd_dec hd_D hd_all hd_tail
      refine (hfin_d.insert z₀).subset ?_
      rintro z ⟨hz1, hz_root⟩
      by_cases hzz₀ : z = z₀
      · subst hzz₀; exact Set.mem_insert z _
      · refine Set.mem_insert_of_mem z₀ ⟨hz1, ?_⟩
        rw [hfactor z hz1] at hz_root
        exact (mul_eq_zero.mp hz_root).resolve_left (sub_ne_zero.mpr hzz₀)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact Set.finite_empty

/-- Corollary: if `‖c k‖ ≤ C * r^k` (`0 < r < 1`) and `∑' k, c k * z^k = 0` for infinitely many
`z` in `{ z : ℚ_[p] | ‖z‖ ≤ 1 }`, then `c k = 0` for all `k`. -/
private lemma strassmann_identically_zero {p : ℕ} [Fact p.Prime]
    {c : ℕ → ℚ_[p]} {C r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hdec : ∀ k : ℕ, ‖c k‖ ≤ C * r ^ k)
    (hinf : { z : ℚ_[p] | ‖z‖ ≤ 1 ∧ (∑' k : ℕ, c k * z ^ k) = 0 }.Infinite) :
    ∀ k : ℕ, c k = 0 := by
  by_contra hnot
  push_neg at hnot
  obtain ⟨k₀, hk₀⟩ := hnot
  let M₀ : ℝ := ‖c k₀‖
  have hM₀_pos : 0 < M₀ := norm_pos_iff.mpr hk₀
  have htend : Filter.Tendsto (fun k : ℕ => C * r ^ k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using Filter.Tendsto.const_mul C (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
  rcases Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hM₀_pos)) with ⟨K₀, hK₀⟩
  let K_bnd : ℕ := max (k₀ + 1) K₀
  have hk₀_mem : k₀ ∈ Finset.range K_bnd := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k₀) (le_max_left _ _))
  let M : ℝ := (Finset.range K_bnd).sup' ⟨k₀, hk₀_mem⟩ (fun k => ‖c k‖)
  have hM₀_le_M : M₀ ≤ M := Finset.le_sup' (fun k => ‖c k‖) hk₀_mem
  have hM_pos : 0 < M := lt_of_lt_of_le hM₀_pos hM₀_le_M
  have hall_le : ∀ k : ℕ, ‖c k‖ ≤ M := fun k => by
    by_cases hk : k < K_bnd
    · exact Finset.le_sup' (fun j => ‖c j‖) (Finset.mem_range.mpr hk)
    · exact le_trans (hdec k) (le_trans (hK₀ k (le_trans (le_max_right _ _) (not_lt.mp hk))).le hM₀_le_M)
  have hex_max : ∃ k ∈ Finset.range K_bnd, ‖c k‖ = M := by
    obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup' ⟨k₀, hk₀_mem⟩ (fun j => ‖c j‖)
    exact ⟨k, hk_mem, hk_eq.symm⟩
  obtain ⟨k_m, hk_m_mem, hk_m_eq⟩ := hex_max
  let S_max : Finset ℕ := (Finset.range K_bnd).filter (fun k => ‖c k‖ = M)
  have hS_ne : S_max.Nonempty := ⟨k_m, Finset.mem_filter.mpr ⟨hk_m_mem, hk_m_eq⟩⟩
  let N : ℕ := S_max.max' hS_ne
  have hN_mem : N ∈ S_max := Finset.max'_mem S_max hS_ne
  have hcN : ‖c N‖ = M := (Finset.mem_filter.mp hN_mem).2
  have htail : ∀ k > N, ‖c k‖ < M := fun k hk => by
    refine lt_of_le_of_ne (hall_le k) fun heq => ?_
    by_cases hkB : k < K_bnd
    · have hmem : k ∈ S_max := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkB, heq⟩
      have hle := Finset.le_max' S_max k hmem
      omega
    · have hlt : ‖c k‖ < M₀ := lt_of_le_of_lt (hdec k) (hK₀ k (le_trans (le_max_right _ _) (not_lt.mp hkB)))
      linarith
  exact hinf (strassmann_finite_roots N hr0 hr1 hM_pos hC hdec hcN hall_le htail)

private def fallPoly : ℕ → ℤ[X]
  | 0 => 1
  | m + 1 => fallPoly m * (Polynomial.X - Polynomial.C (m : ℤ))

private lemma fallPoly_natDegree_le : ∀ m : ℕ, (fallPoly m).natDegree ≤ m
  | 0 => by simp [fallPoly]
  | m + 1 => by
    dsimp only [fallPoly]
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have h1 : (Polynomial.X - Polynomial.C (m : ℤ)).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_X_sub_C]
    have ih := fallPoly_natDegree_le m
    omega

private lemma fallPoly_eval_nat : ∀ (m n : ℕ),
    (fallPoly m).eval (n : ℤ) = (m.factorial : ℤ) * (n.choose m : ℤ)
  | 0, n => by simp [fallPoly]
  | m + 1, n => by
    dsimp only [fallPoly]
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        fallPoly_eval_nat m n]
    have hchoose : (n.choose m : ℤ) * ((n : ℤ) - (m : ℤ)) =
        (n.choose (m + 1) : ℤ) * ((m + 1 : ℕ) : ℤ) := by
      by_cases hmn : m ≤ n
      · have hnat := Nat.choose_succ_right_eq n m
        have hsub : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := Int.ofNat_sub hmn
        have hcast := congrArg (Nat.cast : ℕ → ℤ) hnat
        simpa only [Nat.cast_mul, hsub] using hcast.symm
      · have hlt : n < m := not_le.mp hmn
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    rw [Nat.factorial_succ]
    push_cast at hchoose ⊢
    linear_combination (m.factorial : ℤ) * hchoose

private lemma norm_pow_p_div_factorial_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (m : ℕ) :
    ‖((p : ℚ_[p]) ^ m) / (m.factorial : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ ((m + 1) / 2) := by
  let v : ℕ := padicValNat p m.factorial
  obtain ⟨u, hu⟩ := (pow_padicValNat_dvd : p ^ v ∣ m.factorial)
  have hu_ndvd : ¬ p ∣ u := by
    intro hdvd
    rcases hdvd with ⟨w, rfl⟩
    have hdvd_succ : p ^ (v + 1) ∣ m.factorial := ⟨w, by rw [hu, pow_succ]; ring⟩
    exact pow_succ_padicValNat_not_dvd (Nat.factorial_ne_zero m) hdvd_succ
  have hu_norm : ‖(u : ℚ_[p])‖ = 1 := by
    have h1 : ¬ ‖((u : ℤ) : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]
      exact fun h => hu_ndvd (Int.natCast_dvd_natCast.mp h)
    have h2 : ‖((u : ℤ) : ℤ_[p])‖ = 1 := le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h1)
    simpa [PadicInt.norm_def] using h2
  have hfac_norm : ‖(m.factorial : ℚ_[p])‖ = ((p : ℝ)⁻¹) ^ v := by
    rw [hu]
    push_cast
    rw [norm_mul, norm_pow, padicNormE.norm_p, hu_norm, mul_one]
  have hleg := sub_one_mul_padicValNat_factorial (p := p) m
  have h2v_le : 2 * v ≤ m := by
    have h1 : 2 * v ≤ (p - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (p - 1) * v ≤ m := by rw [hleg]; exact Nat.sub_le _ _
    omega
  have hv_le_m : v ≤ m := by omega
  have hsub_ge : (m + 1) / 2 ≤ m - v := by omega
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  rw [norm_div, norm_pow, padicNormE.norm_p, hfac_norm]
  have hdiv_pow : ((p : ℝ)⁻¹) ^ m / ((p : ℝ)⁻¹) ^ v = ((p : ℝ)⁻¹) ^ (m - v) := by
    have hsplit : m = (m - v) + v := (Nat.sub_add_cancel hv_le_m).symm
    conv_lhs => rw [hsplit, pow_add]
    exact mul_div_cancel_right₀ _ (pow_ne_zero v hpinv_pos.ne')
  rw [hdiv_pow]
  exact pow_le_pow_of_le_one hpinv_pos.le hpinv_lt1.le hsub_ge

/-- If a Mahler series `n ↦ ∑ m ≤ n, n.choose m * p^m * b_m` (`p ≥ 3`, `b_m ∈ ℤ_[p]`) vanishes
for infinitely many `n : ℕ`, then it vanishes for ALL `n : ℕ`. -/
private lemma mahler_zero_on_infinite_implies_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (b : ℕ → ℤ_[p])
    (hinf : { n : ℕ | ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℤ_[p]) * (p : ℤ_[p]) ^ m * b m = 0 }.Infinite) :
    ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℤ_[p]) * (p : ℤ_[p]) ^ m * b m = 0 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  let r : ℝ := Real.sqrt ((p : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpinv_pos
  have hr_sq : r ^ 2 = (p : ℝ)⁻¹ := Real.sq_sqrt hpinv_pos.le
  have hr_lt1 : r < 1 := by
    by_contra hge
    have h1 : 1 ≤ r := not_lt.mp hge
    have h2 : 1 ≤ r ^ 2 := by nlinarith
    linarith
  have hpinv_half_le_r : ∀ k : ℕ, ((p : ℝ)⁻¹) ^ ((k + 1) / 2) ≤ r ^ k := fun k => by
    rw [← hr_sq, ← pow_mul]
    exact pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)
  let α : ℕ → ℚ_[p] := fun m => (((p : ℚ_[p]) ^ m) / (m.factorial : ℚ_[p])) * (b m : ℚ_[p])
  have hα_norm : ∀ m : ℕ, ‖α m‖ ≤ ((p : ℝ)⁻¹) ^ ((m + 1) / 2) := fun m => by
    dsimp only [α]
    rw [norm_mul]
    exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one (b m)))
      (norm_pow_p_div_factorial_le hp3 m)
  have hα_r : ∀ m : ℕ, ‖α m‖ ≤ 1 * r ^ m := fun m => by
    rw [one_mul]
    exact le_trans (hα_norm m) (hpinv_half_le_r m)
  have hnorm_int_le1 : ∀ z : ℤ, ‖(z : ℚ_[p])‖ ≤ 1 := fun z => by
    simpa only [PadicInt.norm_def, PadicInt.coe_intCast] using PadicInt.norm_le_one (z : ℤ_[p])
  have hnorm_nat_le1 : ∀ n : ℕ, ‖(n : ℚ_[p])‖ ≤ 1 := fun n => by
    simpa only [PadicInt.norm_def, PadicInt.coe_natCast] using PadicInt.norm_le_one (n : ℤ_[p])
  have hsumm_ck : ∀ k : ℕ, Summable (fun m : ℕ => α m * (((fallPoly m).coeff k : ℤ) : ℚ_[p])) := fun k =>
    Summable.of_norm_bounded (fun m => 1 * r ^ m)
      ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left 1)
      (fun m => by
        rw [norm_mul]
        exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (hnorm_int_le1 _)) (hα_r m))
  let c : ℕ → ℚ_[p] := fun k => ∑' m : ℕ, α m * (((fallPoly m).coeff k : ℤ) : ℚ_[p])
  have hc_dec : ∀ k : ℕ, ‖c k‖ ≤ 1 * r ^ k := fun k => by
    rw [one_mul]
    refine le_trans (padic_tsum_norm_le (hsumm_ck k) (pow_nonneg hpinv_pos.le _) fun m => ?_)
      (hpinv_half_le_r k)
    by_cases hmk : m < k
    · have h0 : (fallPoly m).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (fallPoly_natDegree_le m) hmk)
      rw [h0, Int.cast_zero, mul_zero, norm_zero]
      exact pow_nonneg hpinv_pos.le _
    · rw [norm_mul]
      have hge : (k + 1) / 2 ≤ (m + 1) / 2 := Nat.div_le_div_right (by omega)
      exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (hnorm_int_le1 _))
        (le_trans (hα_norm m) (pow_le_pow_of_le_one hpinv_pos.le hpinv_lt1.le hge))
  -- Prove that for every `n : ℕ`, `∑' k, c k * (n : ℚ_[p]) ^ k` equals the Mahler sum!
  have heval_nat : ∀ n : ℕ,
      (∑' k : ℕ, c k * (n : ℚ_[p]) ^ k) =
        ((∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℤ_[p]) * (p : ℤ_[p]) ^ m * b m : ℤ_[p]) : ℚ_[p]) := by
    intro n
    have hn_le1 : ‖(n : ℚ_[p])‖ ≤ 1 := hnorm_nat_le1 n
    have hsumm_cn : Summable (fun k : ℕ => c k * (n : ℚ_[p]) ^ k) :=
      Summable.of_norm_bounded (fun k => 1 * r ^ k)
        ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left 1)
        (fun k => by
          rw [norm_mul, norm_pow]
          exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hn_le1)) (hc_dec k))
    have hmahler_term : ∀ m : ℕ,
        α m * (((fallPoly m).eval (n : ℤ) : ℤ) : ℚ_[p]) =
          (((Nat.choose n m : ℤ_[p]) * (p : ℤ_[p]) ^ m * b m : ℤ_[p]) : ℚ_[p]) := fun m => by
      rw [fallPoly_eval_nat m n]
      dsimp only [α]
      have hfac_ne : (m.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      push_cast
      field_simp [hfac_ne]
      ring
    have hpartial_diff : ∀ N : ℕ, n + 1 ≤ N →
        ‖(∑ k ∈ Finset.range N, c k * (n : ℚ_[p]) ^ k) -
          ((∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℤ_[p]) * (p : ℤ_[p]) ^ m * b m : ℤ_[p]) : ℚ_[p])‖ ≤
          1 * r ^ N := by
      intro N hN
      have hsum_m_eq : (∑ m ∈ Finset.range N, α m * (((fallPoly m).eval (n : ℤ) : ℤ) : ℚ_[p])) =
          ((∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℤ_[p]) * (p : ℤ_[p]) ^ m * b m : ℤ_[p]) : ℚ_[p]) := by
        have hsubZ : (∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℤ_[p]) * (p : ℤ_[p]) ^ m * b m) =
            (∑ m ∈ Finset.range N, (Nat.choose n m : ℤ_[p]) * (p : ℤ_[p]) ^ m * b m) := by
          refine Finset.sum_subset (Finset.range_mono hN) fun m _ hmn => ?_
          have hgt : n < m := by
            have := not_lt.mp (mt Finset.mem_range.mpr hmn)
            omega
          rw [Nat.choose_eq_zero_of_lt hgt]
          simp
        have hcoe_sum : ∀ (s : Finset ℕ) (f : ℕ → ℤ_[p]),
            ((∑ m ∈ s, f m : ℤ_[p]) : ℚ_[p]) = ∑ m ∈ s, (f m : ℚ_[p]) := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PadicInt.coe_add, ih]
        rw [hsubZ, hcoe_sum]
        exact Finset.sum_congr rfl fun m _ => hmahler_term m
      rw [← hsum_m_eq]
      have hpoly_sum : ∀ m < N,
          (∑ k ∈ Finset.range N, (((fallPoly m).coeff k : ℤ) : ℚ_[p]) * (n : ℚ_[p]) ^ k) =
            (((fallPoly m).eval (n : ℤ) : ℤ) : ℚ_[p]) := by
        intro m hm
        have hdeg : (fallPoly m).natDegree < N := lt_of_le_of_lt (fallPoly_natDegree_le m) hm
        rw [Polynomial.eval_eq_sum_range' hdeg]
        push_cast
        rfl
      have hswap : (∑ m ∈ Finset.range N, α m * (((fallPoly m).eval (n : ℤ) : ℤ) : ℚ_[p])) =
          ∑ k ∈ Finset.range N, (∑ m ∈ Finset.range N, α m * (((fallPoly m).coeff k : ℤ) : ℚ_[p])) * (n : ℚ_[p]) ^ k := by
        calc (∑ m ∈ Finset.range N, α m * (((fallPoly m).eval (n : ℤ) : ℤ) : ℚ_[p]))
            = ∑ m ∈ Finset.range N, α m * (∑ k ∈ Finset.range N, (((fallPoly m).coeff k : ℤ) : ℚ_[p]) * (n : ℚ_[p]) ^ k) :=
              Finset.sum_congr rfl fun m hm => by rw [hpoly_sum m (Finset.mem_range.mp hm)]
          _ = ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, (α m * (((fallPoly m).coeff k : ℤ) : ℚ_[p])) * (n : ℚ_[p]) ^ k :=
              Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N, (α m * (((fallPoly m).coeff k : ℤ) : ℚ_[p])) * (n : ℚ_[p]) ^ k :=
              Finset.sum_comm
          _ = ∑ k ∈ Finset.range N, (∑ m ∈ Finset.range N, α m * (((fallPoly m).coeff k : ℤ) : ℚ_[p])) * (n : ℚ_[p]) ^ k :=
              Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      rw [hswap, ← Finset.sum_sub_distrib]
      refine padic_finset_sum_norm_le (Finset.range N) _ (by positivity) fun k _ => ?_
      rw [← sub_mul, norm_mul, norm_pow]
      refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hn_le1)) ?_
      have hsplit_ck := sum_add_tsum_nat_add N (hsumm_ck k)
      have hsub_ck : c k - (∑ m ∈ Finset.range N, α m * (((fallPoly m).coeff k : ℤ) : ℚ_[p])) =
          ∑' m : ℕ, α (m + N) * (((fallPoly (m + N)).coeff k : ℤ) : ℚ_[p]) := by
        dsimp only [c]
        linear_combination -hsplit_ck
      rw [hsub_ck]
      have htsumm : Summable (fun m : ℕ => α (m + N) * (((fallPoly (m + N)).coeff k : ℤ) : ℚ_[p])) :=
        (hsumm_ck k).comp_injective (add_left_injective N)
      refine padic_tsum_norm_le htsumm (by positivity) fun m => ?_
      rw [norm_mul]
      refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (hnorm_int_le1 _)) ?_
      exact le_trans (hα_r (m + N))
        (by rw [one_mul, one_mul]; exact pow_le_pow_of_le_one hr_pos.le hr_lt1.le (Nat.le_add_left N m))
    set target := ((∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℤ_[p]) * (p : ℤ_[p]) ^ m * b m : ℤ_[p]) : ℚ_[p])
    have htend_diff : Filter.Tendsto (fun M : ℕ => ‖(∑ k ∈ Finset.range (M + (n + 1)), c k * (n : ℚ_[p]) ^ k) - target‖)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun M => hpartial_diff (M + (n + 1)) (Nat.le_add_left _ _)) ?_
      have ht0 : Filter.Tendsto (fun k : ℕ => 1 * r ^ k) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using Filter.Tendsto.const_mul (1 : ℝ)
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1)
      exact ht0.comp (Filter.tendsto_add_atTop_nat (n + 1))
    have htend_seq : Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + (n + 1)), c k * (n : ℚ_[p]) ^ k)
        Filter.atTop (nhds target) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact htend_diff
    have htend_tsum : Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + (n + 1)), c k * (n : ℚ_[p]) ^ k)
        Filter.atTop (nhds (∑' k : ℕ, c k * (n : ℚ_[p]) ^ k)) :=
      hsumm_cn.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat (n + 1))
    exact tendsto_nhds_unique htend_tsum htend_seq
  have hroots_inf : { z : ℚ_[p] | ‖z‖ ≤ 1 ∧ (∑' k : ℕ, c k * z ^ k) = 0 }.Infinite := by
    refine (hinf.image ((Nat.cast_injective (R := ℚ_[p])).injOn)).mono ?_
    rintro _ ⟨n, hn_mem, rfl⟩
    refine ⟨hnorm_nat_le1 n, ?_⟩
    rw [heval_nat n]
    dsimp only [Set.mem_setOf_eq] at hn_mem
    rw [hn_mem, PadicInt.coe_zero]
  have hc_zero : ∀ k : ℕ, c k = 0 :=
    strassmann_identically_zero hr_pos hr_lt1 zero_le_one hc_dec hroots_inf
  intro n
  apply PadicInt.ext
  rw [PadicInt.coe_zero, ← heval_nat n]
  simp [hc_zero]

-- ============================================================
-- Module 6: Subring Lifting & BGT Main Assembly
-- ============================================================

private lemma coeff_mem_subring_of_subset {k : Type} [Field k] {r : ℕ}
    {R_S : Subring k} {S : Finset k} (hS : ∀ x ∈ S, x ∈ R_S)
    (P : MvPolynomial (Fin r) k)
    (hsub : ∀ d ∈ P.support, P.coeff d ∈ S) (d : Fin r →₀ ℕ) :
    P.coeff d ∈ R_S := by
  by_cases hd : d ∈ P.support
  · exact hS (P.coeff d) (hsub d hd)
  · rw [MvPolynomial.not_mem_support_iff.mp hd]
    exact R_S.zero_mem

private def liftToSubringPoly {k : Type} [Field k] {r : ℕ}
    (R_S : Subring k) (P : MvPolynomial (Fin r) k) (hP : ∀ d, P.coeff d ∈ R_S) :
    MvPolynomial (Fin r) R_S :=
  ∑ d ∈ P.support, MvPolynomial.monomial d ⟨P.coeff d, hP d⟩

private lemma map_subtype_liftToSubringPoly {k : Type} [Field k] {r : ℕ}
    (R_S : Subring k) (P : MvPolynomial (Fin r) k) (hP : ∀ d, P.coeff d ∈ R_S) :
    MvPolynomial.map R_S.subtype (liftToSubringPoly R_S P hP) = P := by
  classical
  ext d
  rw [MvPolynomial.coeff_map]
  dsimp only [liftToSubringPoly]
  rw [MvPolynomial.coeff_sum]
  by_cases hd : d ∈ P.support
  · rw [Finset.sum_eq_single_of_mem d hd]
    · simp
    · intro d' _ hne; simp [MvPolynomial.coeff_monomial, hne]
  · rw [Finset.sum_eq_zero]
    · simp [MvPolynomial.not_mem_support_iff.mp hd]
    · intro d' hd'
      have hne : d' ≠ d := fun h => hd (h ▸ hd')
      simp [MvPolynomial.coeff_monomial, hne]

private def polyCoeffs {k : Type} [DecidableEq k] [CommSemiring k] {r : ℕ}
    (P : MvPolynomial (Fin r) k) : Finset k :=
  P.support.image P.coeff

private lemma mem_polyCoeffs {k : Type} [DecidableEq k] [CommSemiring k] {r : ℕ}
    (P : MvPolynomial (Fin r) k) {d : Fin r →₀ ℕ} (hd : d ∈ P.support) :
    P.coeff d ∈ polyCoeffs P :=
  Finset.mem_image_of_mem P.coeff hd

private lemma algHom_pow_succ_apply {k A : Type} [CommSemiring k] [Semiring A] [Algebra k A]
    (f : A →ₐ[k] A) (n : ℕ) (x : A) :
    (f ^ (n + 1)) x = (f ^ n) (f x) := by
  rw [pow_succ]; rfl

private lemma matrix_map_add {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) :
    (A + B).map φ = A.map φ + B.map φ := by
  ext i j; simp

private lemma matrix_map_mul {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin l) R) :
    (A * B).map φ = A.map φ * B.map φ := by
  ext i k; simp [Matrix.mul_apply]

private lemma matrix_add_mulVec {R : Type} [CommRing R] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
    (A + B).mulVec v = A.mulVec v + B.mulVec v := by
  ext i; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- Opaque-parameter `p`-adic dynamical dichotomy on `ℤ_[p]^r`:
given a polynomial dynamical system `(F_Zp, g_Zp)` satisfying the unramified Jacobian Bezout identity
and preserving `(g_Zp)`, if the orbit `z_orb` hits `V(HI_Zp)` infinitely often, it hits `V(HI_Zp)`
along an entire arithmetic progression with positive common difference. -/
private lemma padic_system_dichotomy {p r s t : ℕ} [hp_fact : Fact p.Prime] (hp3 : 3 ≤ p)
    (F_Zp : Fin r → MvPolynomial (Fin r) ℤ_[p])
    (g_Zp : Fin s → MvPolynomial (Fin r) ℤ_[p])
    (U_Zp : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) ℤ_[p]))
    (V_Zp : Matrix (Fin r) (Fin s) (MvPolynomial (Fin r) ℤ_[p]))
    (C_Zp : Fin r → Fin r → Fin s → MvPolynomial (Fin r) ℤ_[p])
    (Mg_Zp : Matrix (Fin s) (Fin s) (MvPolynomial (Fin r) ℤ_[p]))
    (HI_Zp : Fin t → MvPolynomial (Fin r) ℤ_[p])
    (z_orb : ℕ → Fin r → ℤ_[p])
    (hz_step : ∀ n : ℕ, z_orb (n + 1) = evalG F_Zp (z_orb n))
    (hg_orb_zero : ∀ (n : ℕ) (j : Fin s), MvPolynomial.eval (z_orb n) (g_Zp j) = 0)
    (hBez_Zp : ∀ m l : Fin r,
      (∑ i : Fin r, U_Zp m i * MvPolynomial.pderiv l (F_Zp i)) +
      (∑ j : Fin s, V_Zp m j * MvPolynomial.pderiv l (g_Zp j)) =
      (if m = l then 1 else 0) + ∑ j : Fin s, C_Zp m l j * g_Zp j)
    (hMg_Zp : ∀ j : Fin s, MvPolynomial.aeval F_Zp (g_Zp j) = ∑ j' : Fin s, Mg_Zp j j' * g_Zp j')
    (hinf : { n : ℕ | ∀ q : Fin t, MvPolynomial.eval (z_orb n) (HI_Zp q) = 0 }.Infinite) :
    ∃ (d : ℕ+) (a : ℕ), ∀ (m : ℕ) (q : Fin t),
      MvPolynomial.eval (z_orb (a + d * m)) (HI_Zp q) = 0 := by
  classical
  have hz_iter : ∀ (n m : ℕ), (evalG F_Zp)^[m] (z_orb n) = z_orb (n + m) := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, ← hz_step (n + m)]
  let z_bar : ℕ → Fin r → ZMod p := fun n i => PadicInt.toZMod (z_orb n i)
  have hz_bar_step : ∀ n : ℕ,
      z_bar (n + 1) = evalG (fun i => MvPolynomial.map PadicInt.toZMod (F_Zp i)) (z_bar n) := by
    intro n; ext i
    dsimp only [z_bar]
    rw [hz_step n]
    exact map_evalG PadicInt.toZMod F_Zp (z_orb n) i
  have hcard_zbar : Fintype.card (Fin r → ZMod p) < Fintype.card (Fin (p ^ r + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.lt_succ_self _
  obtain ⟨u₁, u₂, hune, hueq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun u : Fin (p ^ r + 1) => z_bar u.1) hcard_zbar
  obtain ⟨a₀, n₂, ha₀_lt, hzbar_eq₀⟩ :
      ∃ a₀ n₂ : ℕ, a₀ < n₂ ∧ z_bar a₀ = z_bar n₂ := by
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hune) with h | h
    · exact ⟨u₁.1, u₂.1, h, hueq⟩
    · exact ⟨u₂.1, u₁.1, h, hueq.symm⟩
  let d₀ : ℕ := n₂ - a₀
  have hd₀_pos : 0 < d₀ := by omega
  have hzbar_per : ∀ c : ℕ, z_bar (a₀ + c + d₀) = z_bar (a₀ + c) := by
    intro c
    induction c with
    | zero =>
      have : a₀ + 0 + d₀ = n₂ := by omega
      rw [this, add_zero]; exact hzbar_eq₀.symm
    | succ c ih =>
      have h1 : a₀ + (c + 1) + d₀ = (a₀ + c + d₀) + 1 := by omega
      have h2 : a₀ + (c + 1) = (a₀ + c) + 1 := by omega
      rw [h1, h2, hz_bar_step, hz_bar_step, ih]
  let S_univ : ℕ := (p ^ (r * r)).factorial
  let d_nat : ℕ := d₀ * S_univ * p
  have hd_pos : 0 < d_nat :=
    Nat.mul_pos (Nat.mul_pos hd₀_pos (Nat.factorial_pos _)) hp_fact.out.pos
  let Z_set : Set ℕ := { n : ℕ | ∀ q : Fin t, MvPolynomial.eval (z_orb n) (HI_Zp q) = 0 }
  have hZ_ge_inf : (Z_set \ Set.Iio a₀).Infinite := hinf.diff (Set.finite_lt_nat a₀)
  have hex_res : ∃ c : Fin d_nat, { m : ℕ | (a₀ + c.1) + d_nat * m ∈ Z_set }.Infinite := by
    by_contra hall_fin
    push_neg at hall_fin
    letI : Fintype (Fin d_nat) := Fin.fintype d_nat
    have hunion_fin : (⋃ c : Fin d_nat, (fun m : ℕ => (a₀ + c.1) + d_nat * m) ''
        { m : ℕ | (a₀ + c.1) + d_nat * m ∈ Z_set }).Finite :=
      Set.finite_iUnion fun c => (Set.not_infinite.mp (hall_fin c)).image _
    have hsub : Z_set \ Set.Iio a₀ ⊆
        ⋃ c : Fin d_nat, (fun m : ℕ => (a₀ + c.1) + d_nat * m) ''
          { m : ℕ | (a₀ + c.1) + d_nat * m ∈ Z_set } := by
      rintro n ⟨hnZ, hnge⟩
      have ha₀_le : a₀ ≤ n := not_lt.mp hnge
      let rem : ℕ := (n - a₀) % d_nat
      let quot : ℕ := (n - a₀) / d_nat
      have hrem_lt : rem < d_nat := Nat.mod_lt _ hd_pos
      have hn_eq : (a₀ + rem) + d_nat * quot = n := by
        have hdiv := Nat.div_add_mod (n - a₀) d_nat
        dsimp only [rem, quot]
        omega
      refine Set.mem_iUnion.mpr ⟨⟨rem, hrem_lt⟩, quot, ?_, hn_eq⟩
      change (a₀ + rem) + d_nat * quot ∈ Z_set
      rwa [hn_eq]
    exact hZ_ge_inf (hunion_fin.subset hsub)
  obtain ⟨c_res, hM_inf⟩ := hex_res
  let a_start : ℕ := a₀ + c_res.1
  have hz_start_per : z_bar (a_start + d₀) = z_bar a_start := hzbar_per c_res.1
  let Jg_Zp : ℕ → Matrix (Fin s) (Fin r) ℤ_[p] :=
    fun n j l => MvPolynomial.eval (z_orb n) (MvPolynomial.pderiv l (g_Zp j))
  let Jg_bar : ℕ → Matrix (Fin s) (Fin r) (ZMod p) :=
    fun n => (Jg_Zp n).map PadicInt.toZMod
  have hJg_bar_dep : ∀ n₁ n₂ : ℕ, z_bar n₁ = z_bar n₂ → Jg_bar n₁ = Jg_bar n₂ := by
    intro n₁ n₂ hzb
    ext j l
    dsimp only [Jg_bar, Jg_Zp, Matrix.map_apply]
    rw [map_eval_mvPoly, map_eval_mvPoly]
    change MvPolynomial.eval (z_bar n₁) _ = MvPolynomial.eval (z_bar n₂) _
    rw [hzb]
  let JF_bar : ℕ → Matrix (Fin r) (Fin r) (ZMod p) :=
    fun n => (jacG F_Zp (z_orb n)).map PadicInt.toZMod
  have hstep_pres_inj : ∀ (n : ℕ) (v : Fin r → ZMod p),
      (Jg_bar n).mulVec v = 0 →
      (Jg_bar (n + 1)).mulVec ((JF_bar n).mulVec v) = 0 ∧
      ((JF_bar n).mulVec v = 0 → v = 0) := by
    intro n v hv
    let Mg_ev : Matrix (Fin s) (Fin s) ℤ_[p] :=
      fun j j' => MvPolynomial.eval (z_orb n) (Mg_Zp j j')
    have hMg_mat : Jg_Zp (n + 1) * jacG F_Zp (z_orb n) = Mg_ev * Jg_Zp n := by
      ext j l
      have hderiv := congrArg (fun P => MvPolynomial.eval (z_orb n) (MvPolynomial.pderiv l P)) (hMg_Zp j)
      dsimp only at hderiv
      rw [pderiv_aeval, map_sum] at hderiv
      have hLHS : (∑ k : Fin r, MvPolynomial.eval (z_orb n)
          (MvPolynomial.aeval F_Zp (MvPolynomial.pderiv k (g_Zp j)) * MvPolynomial.pderiv l (F_Zp k))) =
          (Jg_Zp (n + 1) * jacG F_Zp (z_orb n)) j l := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, eval_aeval_eq, ← hz_step n]
        rfl
      have hRHS : MvPolynomial.eval (z_orb n) (MvPolynomial.pderiv l (∑ j' : Fin s, Mg_Zp j j' * g_Zp j')) =
          (Mg_ev * Jg_Zp n) j l := by
        rw [map_sum, map_sum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hg_orb_zero n j', mul_zero, zero_add]
      rw [← hLHS, hderiv, hRHS]
    have hMg_bar : Jg_bar (n + 1) * JF_bar n = (Mg_ev.map PadicInt.toZMod) * Jg_bar n := by
      dsimp only [Jg_bar, JF_bar]
      rw [← matrix_map_mul, hMg_mat, matrix_map_mul]
    let U_ev : Matrix (Fin r) (Fin r) ℤ_[p] := fun m i => MvPolynomial.eval (z_orb n) (U_Zp m i)
    let V_ev : Matrix (Fin r) (Fin s) ℤ_[p] := fun m j => MvPolynomial.eval (z_orb n) (V_Zp m j)
    have hBez_mat : U_ev * jacG F_Zp (z_orb n) + V_ev * Jg_Zp n = 1 := by
      ext m l
      have hev := congrArg (MvPolynomial.eval (z_orb n)) (hBez_Zp m l)
      simp only [map_add, map_sum, map_mul, hg_orb_zero n, mul_zero, Finset.sum_const_zero, add_zero] at hev
      have hite : MvPolynomial.eval (z_orb n) (if m = l then (1 : MvPolynomial (Fin r) ℤ_[p]) else 0) =
          (1 : Matrix (Fin r) (Fin r) ℤ_[p]) m l := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      rw [hite] at hev
      exact hev
    have hBez_bar :
        (U_ev.map PadicInt.toZMod) * JF_bar n + (V_ev.map PadicInt.toZMod) * Jg_bar n = 1 := by
      dsimp only [JF_bar, Jg_bar]
      rw [← matrix_map_mul, ← matrix_map_mul, ← matrix_map_add, hBez_mat]
      ext m l
      simp only [Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, hMg_bar, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    · intro hJF0
      have h1 := congrArg (fun M => M.mulVec v) hBez_bar
      dsimp only at h1
      rw [matrix_add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJF0, hv,
          Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] at h1
      exact h1.symm
  let G₀ : Fin r → MvPolynomial (Fin r) ℤ_[p] := iterG F_Zp d₀
  have hiter_chain_pres_inj : ∀ (k : ℕ) (v : Fin r → ZMod p),
      (Jg_bar a_start).mulVec v = 0 →
      (Jg_bar (a_start + k)).mulVec (((jacG (iterG F_Zp k) (z_orb a_start)).map PadicInt.toZMod).mulVec v) = 0 ∧
      (((jacG (iterG F_Zp k) (z_orb a_start)).map PadicInt.toZMod).mulVec v = 0 → v = 0) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hid : (jacG (iterG F_Zp 0) (z_orb a_start)).map PadicInt.toZMod = 1 := by
        ext i l
        simp only [iterG, jacG, MvPolynomial.pderiv_X, Pi.single_apply, Matrix.map_apply, Matrix.one_apply]
        by_cases hil : i = l
        · subst hil; simp
        · have hli : l ≠ i := Ne.symm hil
          simp [hil, hli]
      rw [hid, Matrix.one_mulVec, add_zero]
      exact ⟨hv, id⟩
    | succ k ih =>
      intro v hv
      obtain ⟨hpres_k, hinj_k⟩ := ih v hv
      have hchain : (jacG (iterG F_Zp (k + 1)) (z_orb a_start)).map PadicInt.toZMod =
          JF_bar (a_start + k) * (jacG (iterG F_Zp k) (z_orb a_start)).map PadicInt.toZMod := by
        change (jacG (compG F_Zp (iterG F_Zp k)) (z_orb a_start)).map PadicInt.toZMod = _
        rw [jacG_compG, evalG_iterG, hz_iter a_start k, matrix_map_mul]
      rw [hchain, ← Matrix.mulVec_mulVec]
      obtain ⟨hpres_next, hinj_next⟩ :=
        hstep_pres_inj (a_start + k) (((jacG (iterG F_Zp k) (z_orb a_start)).map PadicInt.toZMod).mulVec v) hpres_k
      rw [show a_start + (k + 1) = (a_start + k) + 1 by omega]
      exact ⟨hpres_next, fun h0 => hinj_k (hinj_next h0)⟩
  let A₀_bar : Matrix (Fin r) (Fin r) (ZMod p) := (jacG G₀ (z_orb a_start)).map PadicInt.toZMod
  let C₀_bar : Matrix (Fin s) (Fin r) (ZMod p) := Jg_bar a_start
  have hJg_per : Jg_bar (a_start + d₀) = C₀_bar := hJg_bar_dep _ _ hz_start_per
  obtain ⟨B_bar, M_inv, hBM_inv⟩ :=
    exists_right_invertible_add_mul A₀_bar C₀_bar
      (fun v hv => by
        have h := (hiter_chain_pres_inj d₀ v hv).1
        rwa [hJg_per] at h)
      (fun v hv hA0 => (hiter_chain_pres_inj d₀ v hv).2 hA0)
  let B_Zp : Matrix (Fin r) (Fin s) ℤ_[p] := fun i j => ((B_bar i j).val : ℤ_[p])
  have hB_Zp_map : B_Zp.map PadicInt.toZMod = B_bar := by
    ext i j; simp [B_Zp, toZMod_natCast_val]
  let G₁ : Fin r → MvPolynomial (Fin r) ℤ_[p] :=
    fun i => G₀ i + ∑ j : Fin s, MvPolynomial.C (B_Zp i j) * g_Zp j
  have hG₁_orb : ∀ n : ℕ, evalG G₁ (z_orb n) = z_orb (n + d₀) := by
    intro n; ext i
    dsimp only [evalG, G₁]
    simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, hg_orb_zero n, mul_zero,
      Finset.sum_const_zero, add_zero]
    change evalG G₀ (z_orb n) i = z_orb (n + d₀) i
    rw [evalG_iterG, hz_iter n d₀]
  have hG₁_iter : ∀ k : ℕ, (evalG G₁)^[k] (z_orb a_start) = z_orb (a_start + d₀ * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hG₁_orb]
      exact congrArg z_orb (by ring)
  have hG₁_fix_mod : ∀ i : Fin r, PadicInt.toZMod (evalG G₁ (z_orb a_start) i) = z_bar a_start i := by
    intro i
    rw [hG₁_orb]
    exact congrFun hz_start_per i
  have hG₁_jac_bar : (jacG G₁ (z_orb a_start)).map PadicInt.toZMod = A₀_bar + B_bar * C₀_bar := by
    have hjac_Zp : jacG G₁ (z_orb a_start) = jacG G₀ (z_orb a_start) + B_Zp * Jg_Zp a_start := by
      ext i l
      dsimp only [jacG, G₁, Matrix.add_apply, Matrix.mul_apply, Jg_Zp]
      rw [map_add, map_add, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, map_mul, MvPolynomial.eval_C]
    rw [hjac_Zp, matrix_map_add, matrix_map_mul, hB_Zp_map]
  let G₂ : Fin r → MvPolynomial (Fin r) ℤ_[p] := iterG G₁ S_univ
  have hG₁_iter_fix_mod : ∀ (m : ℕ) (i : Fin r),
      PadicInt.toZMod ((evalG G₁)^[m] (z_orb a_start) i) = z_bar a_start i := by
    intro m
    induction m with
    | zero => intro i; rfl
    | succ m ih =>
      intro i
      rw [Function.iterate_succ_apply', map_evalG]
      have hvec : (fun j => PadicInt.toZMod ((evalG G₁)^[m] (z_orb a_start) j)) =
          (fun j => PadicInt.toZMod (z_orb a_start j)) := funext ih
      rw [hvec, ← map_evalG, hG₁_fix_mod]
  have hG₁_iter_jac_bar : ∀ m : ℕ,
      (jacG (iterG G₁ m) (z_orb a_start)).map PadicInt.toZMod =
        ((jacG G₁ (z_orb a_start)).map PadicInt.toZMod) ^ m := by
    intro m
    induction m with
    | zero =>
      ext i l
      simp only [iterG, jacG, MvPolynomial.pderiv_X, Pi.single_apply, Matrix.map_apply,
        pow_zero, Matrix.one_apply]
      by_cases hil : i = l
      · subst hil; simp
      · have hli : l ≠ i := Ne.symm hil
        simp [hil, hli]
    | succ m ih =>
      change (jacG (compG G₁ (iterG G₁ m)) (z_orb a_start)).map PadicInt.toZMod = _
      rw [jacG_compG, matrix_map_mul, ih, evalG_iterG, pow_succ']
      congr 1
      rw [map_jacG, map_jacG]
      have hvec : (fun j => PadicInt.toZMod ((evalG G₁)^[m] (z_orb a_start) j)) =
          (fun j => PadicInt.toZMod (z_orb a_start j)) := funext (hG₁_iter_fix_mod m)
      rw [hvec]
  have hG₂_fix : ∀ i : Fin r, PadicInt.toZMod (evalG G₂ (z_orb a_start) i - z_orb a_start i) = 0 := by
    intro i
    rw [map_sub, evalG_iterG, hG₁_iter_fix_mod S_univ i]
    exact sub_self _
  have hG₂_jac : ∀ i l : Fin r,
      PadicInt.toZMod (jacG G₂ (z_orb a_start) i l - (if i = l then 1 else 0)) = 0 := by
    have hmat : (jacG G₂ (z_orb a_start)).map PadicInt.toZMod = 1 := by
      dsimp only [G₂]
      rw [hG₁_iter_jac_bar S_univ, hG₁_jac_bar]
      exact matrix_pow_univ_eq_one (A₀_bar + B_bar * C₀_bar) M_inv hBM_inv
    intro i l
    rw [map_sub]
    have h1 := congrFun (congrFun hmat i) l
    simp only [Matrix.map_apply, Matrix.one_apply] at h1
    rw [h1]
    split_ifs <;> simp
  have hG₂_orb : ∀ m : ℕ, (evalG G₂)^[p * m] (z_orb a_start) = z_orb (a_start + d_nat * m) := by
    intro m
    have h1 : evalG G₂ = (evalG G₁)^[S_univ] := funext (evalG_iterG G₁ S_univ)
    rw [h1, ← Function.iterate_mul, hG₁_iter (S_univ * (p * m))]
    exact congrArg z_orb (by dsimp only [d_nat]; ring)
  refine ⟨⟨d_nat, hd_pos⟩, a_start, fun m q => ?_⟩
  obtain ⟨b_seq, hb_seq⟩ := poonen_binomial_expansion (z_orb a_start) G₂ hG₂_fix hG₂_jac (HI_Zp q)
  have hb_eq : ∀ n : ℕ,
      MvPolynomial.eval (z_orb (a_start + d_nat * n)) (HI_Zp q) =
        ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℤ_[p]) * (p : ℤ_[p]) ^ l * b_seq l := by
    intro n
    rw [← hG₂_orb n]
    exact hb_seq n
  have hmahler_inf :
      { n : ℕ | ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℤ_[p]) * (p : ℤ_[p]) ^ l * b_seq l = 0 }.Infinite := by
    refine hM_inf.mono ?_
    intro n hn
    change a_start + d_nat * n ∈ Z_set at hn
    have hev0 := hn q
    simpa only [Set.mem_setOf_eq, ← hb_eq n] using hev0
  have hall_zero := mahler_zero_on_infinite_implies_zero hp3 b_seq hmahler_inf
  change MvPolynomial.eval (z_orb (a_start + d_nat * m)) (HI_Zp q) = 0
  rw [hb_eq m]
  exact hall_zero m

private lemma aeval_eq_eval_self {k : Type} [CommRing k] {r : ℕ}
    (x : Fin r → k) (P : MvPolynomial (Fin r) k) :
    MvPolynomial.aeval x P = MvPolynomial.eval x P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval_eq', MvPolynomial.eval₂_eq']
  simp

lemma bgt_padic_arc_dichotomy {k A : Type} [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (f : A →ₐ[k] A) (ϕ : A →ₐ[k] k) (I : Ideal A)
    (hf : f.FormallyEtale)
    (hinf : {n : ℕ | ∀ x : I, (ϕ.comp (f ^ n)) (x : A) = 0}.Infinite) :
    ∃ (d : ℕ+) (a : ℕ), ∀ n : ℕ, a + d * n ∈ {m : ℕ | ∀ x : I, (ϕ.comp (f ^ m)) (x : A) = 0} := by
  classical
  have _hnt : Nontrivial A := inferInstance
  -- Step 1: Finite presentation of `A`, `f`, and `I`, plus Jacobian Bezout identity over `k`
  obtain ⟨s_gen, hs_gen⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let r : ℕ := s_gen.card
  let e_gen : Fin r ≃ s_gen := (Fintype.equivFinOfCardEq (Fintype.card_coe s_gen)).symm
  let a_gen : Fin r → A := fun i => (e_gen i).1
  have hπ_surj : Function.Surjective (MvPolynomial.aeval (R := k) a_gen) := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hs_gen, Algebra.adjoin_le_iff]
    intro x hx
    exact ⟨MvPolynomial.X (e_gen.symm ⟨x, hx⟩), by simp [a_gen]⟩
  choose F hF using fun i : Fin r => hπ_surj (f (a_gen i))
  obtain ⟨s, g, U, V, C_rem, M_g, hg_zero, hM_g, hBez⟩ :=
    extract_jacobian_bezout_identity a_gen hπ_surj f hf F hF
  let I_poly : Ideal (MvPolynomial (Fin r) k) :=
    Ideal.comap (MvPolynomial.aeval (R := k) a_gen).toRingHom I
  obtain ⟨t, H_I, hHI_mem, hmem_Ipoly⟩ := exists_fin_ideal_generators I_poly
  have hzeroSet_iff : ∀ n : ℕ,
      (∀ x : I, (ϕ.comp (f ^ n)) (x : A) = 0) ↔
        ∀ q : Fin t, (ϕ.comp (f ^ n)) (MvPolynomial.aeval a_gen (H_I q)) = 0 := by
    intro n
    constructor
    · intro hn q
      exact hn ⟨MvPolynomial.aeval a_gen (H_I q), hHI_mem q⟩
    · intro hq x
      obtain ⟨P, hP⟩ := hπ_surj (x : A)
      have hP_mem : P ∈ I_poly := by
        change MvPolynomial.aeval a_gen P ∈ I
        rw [hP]; exact x.2
      obtain ⟨c, hPc⟩ := hmem_Ipoly P hP_mem
      rw [← hP, hPc, map_sum, map_sum]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [map_mul, map_mul, hq q, mul_zero]
  -- Step 2: Gather all coefficients in `k` and embed `R_S = Subring.closure S` into `ℤ_[p]` (`p ≥ 3`)
  let S_F : Finset k := Finset.univ.biUnion fun i : Fin r => polyCoeffs (F i)
  let S_g : Finset k := Finset.univ.biUnion fun j : Fin s => polyCoeffs (g j)
  let S_U : Finset k := Finset.univ.biUnion fun p_idx : Fin r × Fin r => polyCoeffs (U p_idx.1 p_idx.2)
  let S_V : Finset k := Finset.univ.biUnion fun p_idx : Fin r × Fin s => polyCoeffs (V p_idx.1 p_idx.2)
  let S_C : Finset k := Finset.univ.biUnion fun p_idx : Fin r × Fin r × Fin s =>
    polyCoeffs (C_rem p_idx.1 p_idx.2.1 p_idx.2.2)
  let S_Mg : Finset k := Finset.univ.biUnion fun p_idx : Fin s × Fin s => polyCoeffs (M_g p_idx.1 p_idx.2)
  let S_HI : Finset k := Finset.univ.biUnion fun q : Fin t => polyCoeffs (H_I q)
  let S_x0 : Finset k := Finset.univ.image fun i : Fin r => ϕ (a_gen i)
  let S : Finset k := S_F ∪ S_g ∪ S_U ∪ S_V ∪ S_C ∪ S_Mg ∪ S_HI ∪ S_x0
  obtain ⟨p, hp_fact, R_S, hp3, hS_mem, ψ, hψ_inj⟩ := exists_subring_padicInt_embedding S
  haveI : Fact p.Prime := hp_fact
  let hι_inj : Function.Injective (MvPolynomial.map R_S.subtype : MvPolynomial (Fin r) R_S →+* MvPolynomial (Fin r) k) :=
    MvPolynomial.map_injective R_S.subtype Subtype.val_injective
  have hF_RS_mem : ∀ (i : Fin r) d, (F i).coeff d ∈ R_S := fun i d =>
    coeff_mem_subring_of_subset hS_mem (F i) (fun d hd =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, mem_polyCoeffs _ hd⟩)))))))) d
  have hg_RS_mem : ∀ (j : Fin s) d, (g j).coeff d ∈ R_S := fun j d =>
    coeff_mem_subring_of_subset hS_mem (g j) (fun d hd =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, mem_polyCoeffs _ hd⟩)))))))) d
  have hU_RS_mem : ∀ (m i : Fin r) d, (U m i).coeff d ∈ R_S := fun m i d =>
    coeff_mem_subring_of_subset hS_mem (U m i) (fun d hd =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(m, i), Finset.mem_univ _, mem_polyCoeffs _ hd⟩))))))) d
  have hV_RS_mem : ∀ (m : Fin r) (j : Fin s) d, (V m j).coeff d ∈ R_S := fun m j d =>
    coeff_mem_subring_of_subset hS_mem (V m j) (fun d hd =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(m, j), Finset.mem_univ _, mem_polyCoeffs _ hd⟩)))))) d
  have hC_RS_mem : ∀ (m l : Fin r) (j : Fin s) d, (C_rem m l j).coeff d ∈ R_S := fun m l j d =>
    coeff_mem_subring_of_subset hS_mem (C_rem m l j) (fun d hd =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(m, l, j), Finset.mem_univ _, mem_polyCoeffs _ hd⟩))))) d
  have hMg_RS_mem : ∀ (j j' : Fin s) d, (M_g j j').coeff d ∈ R_S := fun j j' d =>
    coeff_mem_subring_of_subset hS_mem (M_g j j') (fun d hd =>
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(j, j'), Finset.mem_univ _, mem_polyCoeffs _ hd⟩)))) d
  have hHI_RS_mem : ∀ (q : Fin t) d, (H_I q).coeff d ∈ R_S := fun q d =>
    coeff_mem_subring_of_subset hS_mem (H_I q) (fun d hd =>
      Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, mem_polyCoeffs _ hd⟩))) d
  let F_RS : Fin r → MvPolynomial (Fin r) R_S := fun i => liftToSubringPoly R_S (F i) (hF_RS_mem i)
  let g_RS : Fin s → MvPolynomial (Fin r) R_S := fun j => liftToSubringPoly R_S (g j) (hg_RS_mem j)
  let U_RS : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) R_S) :=
    fun m i => liftToSubringPoly R_S (U m i) (hU_RS_mem m i)
  let V_RS : Matrix (Fin r) (Fin s) (MvPolynomial (Fin r) R_S) :=
    fun m j => liftToSubringPoly R_S (V m j) (hV_RS_mem m j)
  let C_RS : Fin r → Fin r → Fin s → MvPolynomial (Fin r) R_S :=
    fun m l j => liftToSubringPoly R_S (C_rem m l j) (hC_RS_mem m l j)
  let Mg_RS : Matrix (Fin s) (Fin s) (MvPolynomial (Fin r) R_S) :=
    fun j j' => liftToSubringPoly R_S (M_g j j') (hMg_RS_mem j j')
  let HI_RS : Fin t → MvPolynomial (Fin r) R_S := fun q => liftToSubringPoly R_S (H_I q) (hHI_RS_mem q)
  let F_Zp : Fin r → MvPolynomial (Fin r) ℤ_[p] := fun i => MvPolynomial.map ψ (F_RS i)
  let g_Zp : Fin s → MvPolynomial (Fin r) ℤ_[p] := fun j => MvPolynomial.map ψ (g_RS j)
  let U_Zp : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) ℤ_[p]) := fun m i => MvPolynomial.map ψ (U_RS m i)
  let V_Zp : Matrix (Fin r) (Fin s) (MvPolynomial (Fin r) ℤ_[p]) := fun m j => MvPolynomial.map ψ (V_RS m j)
  let C_Zp : Fin r → Fin r → Fin s → MvPolynomial (Fin r) ℤ_[p] := fun m l j => MvPolynomial.map ψ (C_RS m l j)
  let Mg_Zp : Matrix (Fin s) (Fin s) (MvPolynomial (Fin r) ℤ_[p]) := fun j j' => MvPolynomial.map ψ (Mg_RS j j')
  let HI_Zp : Fin t → MvPolynomial (Fin r) ℤ_[p] := fun q => MvPolynomial.map ψ (HI_RS q)
  have hBez_Zp : ∀ m l : Fin r,
      (∑ i : Fin r, U_Zp m i * MvPolynomial.pderiv l (F_Zp i)) +
      (∑ j : Fin s, V_Zp m j * MvPolynomial.pderiv l (g_Zp j)) =
      (if m = l then 1 else 0) + ∑ j : Fin s, C_Zp m l j * g_Zp j := by
    intro m l
    have hRS : (∑ i : Fin r, U_RS m i * MvPolynomial.pderiv l (F_RS i)) +
        (∑ j : Fin s, V_RS m j * MvPolynomial.pderiv l (g_RS j)) =
        (if m = l then 1 else 0) + ∑ j : Fin s, C_RS m l j * g_RS j := by
      apply hι_inj
      simp only [map_add, map_sum, map_mul, ← MvPolynomial.pderiv_map]
      dsimp only [U_RS, F_RS, V_RS, g_RS, C_RS]
      simp only [map_subtype_liftToSubringPoly]
      have hite : MvPolynomial.map R_S.subtype (if m = l then (1 : MvPolynomial (Fin r) R_S) else 0) =
          (if m = l then 1 else 0) := by split_ifs <;> simp
      rw [hite]
      exact hBez m l
    dsimp only [U_Zp, F_Zp, V_Zp, g_Zp, C_Zp]
    simp only [MvPolynomial.pderiv_map, ← map_mul, ← map_sum, ← map_add]
    rw [hRS]
    simp only [map_add, map_sum, map_mul]
    congr 1
    split_ifs <;> simp
  have hMg_Zp : ∀ j : Fin s, MvPolynomial.aeval F_Zp (g_Zp j) = ∑ j' : Fin s, Mg_Zp j j' * g_Zp j' := by
    intro j
    have hRS : MvPolynomial.aeval F_RS (g_RS j) = ∑ j' : Fin s, Mg_RS j j' * g_RS j' := by
      apply hι_inj
      rw [map_aeval_mvPoly, map_sum]
      dsimp only [F_RS, g_RS, Mg_RS]
      simp only [map_mul, map_subtype_liftToSubringPoly]
      exact hM_g j
    dsimp only [F_Zp, g_Zp, Mg_Zp]
    rw [← map_aeval_mvPoly, hRS, map_sum]
    simp only [map_mul]
  -- Step 3: Orbit in `R_S` and `ℤ_[p]`
  let x_orb : ℕ → Fin r → k := fun n i => (ϕ.comp (f ^ n)) (a_gen i)
  have hx_eval : ∀ (n : ℕ) (P : MvPolynomial (Fin r) k),
      (ϕ.comp (f ^ n)) (MvPolynomial.aeval a_gen P) = MvPolynomial.aeval (x_orb n) P := by
    intro n P
    have heq : ((ϕ.comp (f ^ n)).comp (MvPolynomial.aeval a_gen)) = MvPolynomial.aeval (x_orb n) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [x_orb]
    exact AlgHom.congr_fun heq P
  have hx_step : ∀ (n : ℕ) (i : Fin r), x_orb (n + 1) i = MvPolynomial.aeval (x_orb n) (F i) := by
    intro n i
    dsimp only [x_orb]
    rw [AlgHom.comp_apply, algHom_pow_succ_apply, ← hF i]
    exact hx_eval n (F i)
  have hx_RS_mem : ∀ (n : ℕ) (i : Fin r), x_orb n i ∈ R_S := by
    intro n
    induction n with
    | zero =>
      intro i
      dsimp only [x_orb]
      have h1 : (ϕ.comp (f ^ 0)) (a_gen i) = ϕ (a_gen i) := rfl
      rw [h1]
      exact hS_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    | succ n ih =>
      intro i
      rw [hx_step n i, aeval_eq_eval_self]
      have h1 := map_eval_mvPoly R_S.subtype (F_RS i) (fun l => ⟨x_orb n l, ih l⟩)
      dsimp only [F_RS] at h1
      rw [map_subtype_liftToSubringPoly] at h1
      have hpt : (fun j => R_S.subtype ⟨x_orb n j, ih j⟩) = x_orb n := rfl
      rw [hpt] at h1
      rw [← h1]
      exact (MvPolynomial.eval (fun l => (⟨x_orb n l, ih l⟩ : R_S)) (F_RS i)).2
  let x_RS : ℕ → Fin r → R_S := fun n i => ⟨x_orb n i, hx_RS_mem n i⟩
  let z_orb : ℕ → Fin r → ℤ_[p] := fun n i => ψ (x_RS n i)
  have hpoly_eval_Zp : ∀ (n : ℕ) {P_k : MvPolynomial (Fin r) k} (hP : ∀ d, P_k.coeff d ∈ R_S),
      MvPolynomial.eval (z_orb n) (MvPolynomial.map ψ (liftToSubringPoly R_S P_k hP)) =
        ψ (MvPolynomial.eval (x_RS n) (liftToSubringPoly R_S P_k hP)) :=
    fun n _ hP => (map_eval_mvPoly ψ (liftToSubringPoly R_S _ hP) (x_RS n)).symm
  have hpoly_eval_k : ∀ (n : ℕ) {P_k : MvPolynomial (Fin r) k} (hP : ∀ d, P_k.coeff d ∈ R_S),
      ((MvPolynomial.eval (x_RS n) (liftToSubringPoly R_S P_k hP)) : k) =
        MvPolynomial.aeval (x_orb n) P_k := by
    intro n P_k hP
    have h1 := map_eval_mvPoly R_S.subtype (liftToSubringPoly R_S P_k hP) (x_RS n)
    rw [map_subtype_liftToSubringPoly] at h1
    have hpt : (fun j => R_S.subtype (x_RS n j)) = x_orb n := rfl
    rw [hpt, ← aeval_eq_eval_self] at h1
    exact h1
  have hz_step : ∀ n : ℕ, z_orb (n + 1) = evalG F_Zp (z_orb n) := by
    intro n; ext i
    dsimp only [evalG, F_Zp, F_RS]
    rw [hpoly_eval_Zp n (hF_RS_mem i)]
    dsimp only [z_orb]
    congr 1; apply Subtype.ext
    dsimp only [x_RS]
    rw [hpoly_eval_k n (hF_RS_mem i)]
    exact hx_step n i
  have hg_orb_zero : ∀ (n : ℕ) (j : Fin s), MvPolynomial.eval (z_orb n) (g_Zp j) = 0 := by
    intro n j
    dsimp only [g_Zp, g_RS]
    rw [hpoly_eval_Zp n (hg_RS_mem j)]
    have h0 : MvPolynomial.eval (x_RS n) (liftToSubringPoly R_S (g j) (hg_RS_mem j)) = 0 := by
      apply Subtype.ext
      rw [Subring.coe_zero, hpoly_eval_k n (hg_RS_mem j), ← hx_eval n (g j), hg_zero j, map_zero]
    rw [h0, map_zero]
  have hHI_orb_iff : ∀ (n : ℕ) (q : Fin t),
      MvPolynomial.eval (z_orb n) (HI_Zp q) = 0 ↔
        (ϕ.comp (f ^ n)) (MvPolynomial.aeval a_gen (H_I q)) = 0 := by
    intro n q
    dsimp only [HI_Zp, HI_RS]
    rw [hpoly_eval_Zp n (hHI_RS_mem q)]
    constructor
    · intro h0
      have h1 := hψ_inj (h0.trans (map_zero ψ).symm)
      have h2 : ((MvPolynomial.eval (x_RS n) (liftToSubringPoly R_S (H_I q) (hHI_RS_mem q))) : k) = 0 :=
        congrArg (Subtype.val : R_S → k) h1
      rw [hpoly_eval_k n (hHI_RS_mem q), ← hx_eval n (H_I q)] at h2
      exact h2
    · intro h0
      have h1 : MvPolynomial.eval (x_RS n) (liftToSubringPoly R_S (H_I q) (hHI_RS_mem q)) = 0 := by
        apply Subtype.ext
        rw [Subring.coe_zero, hpoly_eval_k n (hHI_RS_mem q), ← hx_eval n (H_I q), h0]
      rw [h1, map_zero]
  have hsys_inf : { n : ℕ | ∀ q : Fin t, MvPolynomial.eval (z_orb n) (HI_Zp q) = 0 }.Infinite := by
    refine hinf.mono fun n hn q => ?_
    exact (hHI_orb_iff n q).mpr ((hzeroSet_iff n).mp hn q)
  obtain ⟨d, a, hd_ap⟩ :=
    padic_system_dichotomy hp3 F_Zp g_Zp U_Zp V_Zp C_Zp Mg_Zp HI_Zp z_orb
      hz_step hg_orb_zero hBez_Zp hMg_Zp hsys_inf
  refine ⟨d, a, fun m => ?_⟩
  rw [Set.mem_setOf_eq, hzeroSet_iff]
  intro q
  exact (hHI_orb_iff (a + d * m) q).mp (hd_ap m q)

end

end FateX94

variable {k A : Type} [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (f : A →ₐ[k] A) (ϕ : A →ₐ[k] k) (I : Ideal A)

/-- The set $\{ n \in \mathbb{N} \mid \left. \varphi \circ f^n \right|_I = 0 \right\rbrace \}$. -/
def zeroSet : Set ℕ := {n | ∀ x : I, (ϕ.comp (f ^ n)) (x : A) = 0}

/--
Let $k$ be field, $\mathrm{char}\ k=0$, $ A $ be a finite-type $k$-algebra, $f: A \to A$ be an \'etale endomorphsim, $\varphi: A \to k$, $I \subset A$ be a ideal.
If $A$ is a domain, then $$\left\lbrace  n \in \mathbb{N} \mid \left. \varphi \circ f^n \right|_I = 0 \right\rbrace $$ is either finite or contains an arithmetic progression with a positive common difference. -/
theorem zeroSet_finite_or_contain_arithmetic_progression (hf : f.FormallyEtale) :
    (zeroSet f ϕ I).Finite ∨ ∃ (d : ℕ+) (a : ℕ), ∀ n : ℕ, a + d * n ∈ zeroSet f ϕ I := by
  by_cases hfin : (zeroSet f ϕ I).Finite
  · exact Or.inl hfin
  · exact Or.inr (FateX94.bgt_padic_arc_dichotomy f ϕ I hf hfin)
