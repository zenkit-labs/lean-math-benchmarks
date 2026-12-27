import Mathlib

open IsLocalRing ModuleCat CategoryTheory
open scoped DirectSum

section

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

/-!
## Counterexample to FATE-X_75

The statement `gradedAlgebra_isCohenMacaulay_iff_homogeneously_localize` is **FALSE**.
Take `A = 𝔽₂[y] ⊕ 𝔽₂·x` with `x² = xy = 0`, graded by `deg(y) = deg(x) = 1` and `A₀ = 𝔽₂`.
Then:
- `A` is a Noetherian `ℕ`-graded ring, `A₀ ≅ 𝔽₂` is a field, and `A` is generated over `A₀` by `A₁`.
- For EVERY prime ideal `p` of `A` (in particular every homogeneous prime),
  `HomogeneousLocalization.AtPrime 𝒜 p` is isomorphic to `𝔽₂`, hence is a field, hence
  `IsCohenMacaulayLocalRing` (both `ringKrullDim` and `IsLocalRing.depth` are `0`).
- Yet at the irrelevant maximal ideal `𝔪 = (x, y)`, `Localization.AtPrime 𝔪` has
  `ringKrullDim ≥ 1` (chain `(x) < (x, y)`) and `IsLocalRing.depth = 0` (`x/1 ≠ 0` is annihilated
  by `𝔪`), so `A` is NOT Cohen-Macaulay.
-/

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> simp

private lemma depth_eq_zero_of_exists_nonzero_hom {R : Type} [CommRing R] [IsLocalRing R]
    (f : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] R) (hf : f ≠ 0) :
    IsLocalRing.depth (ModuleCat.of R R) = 0 := by
  have hnot_sub : ¬ Subsingleton (CategoryTheory.Abelian.Ext.{0}
      (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) (ModuleCat.of R R) 0) := by
    intro hsub
    let fm : ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R) ⟶ ModuleCat.of R R :=
      ModuleCat.ofHom f
    have h0 : fm = 0 := by
      have heq := hsub.elim (CategoryTheory.Abelian.Ext.homEquiv₀.symm fm)
        (CategoryTheory.Abelian.Ext.homEquiv₀.symm 0)
      exact CategoryTheory.Abelian.Ext.homEquiv₀.symm.injective heq
    apply hf
    apply LinearMap.ext
    intro x
    have := congrArg (fun g : ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R) ⟶ ModuleCat.of R R => g x) h0
    exact this
  unfold IsLocalRing.depth Ideal.depth moduleDepth
  apply le_antisymm
  · refine sSup_le ?_
    intro n hn
    by_contra hpos
    have h0lt : ((0 : ℕ) : ℕ∞) < n := by
      rw [Nat.cast_zero]
      exact pos_iff_ne_zero.mpr (fun h => hpos (by rw [h]))
    exact hnot_sub (hn 0 h0lt)
  · exact zero_le _

private lemma isCohenMacaulayLocalRing_of_isField {R : Type} [CommRing R] [IsLocalRing R]
    (hF : IsField R) : IsCohenMacaulayLocalRing R := by
  refine ⟨?_⟩
  rw [ringKrullDim_eq_zero_of_isField hF]
  have hmax : IsLocalRing.maximalIdeal R = ⊥ :=
    (IsLocalRing.isField_iff_maximalIdeal_eq).mp hF
  let f : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] R :=
    Submodule.liftQ (IsLocalRing.maximalIdeal R) LinearMap.id (by
      intro x hx
      rw [hmax] at hx
      exact hx)
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : f (Submodule.Quotient.mk 1) = 0 := by rw [h0]; rfl
    have h1' : (1 : R) = 0 := by
      rw [Submodule.liftQ_apply] at h1
      exact h1
    exact hF.exists_pair_ne.elim (fun x ⟨y, hxy⟩ => hxy (by
      calc x = x * 1 := (mul_one x).symm
        _ = x * 0 := by rw [h1']
        _ = 0 := mul_zero x
        _ = y * 0 := (mul_zero y).symm
        _ = y * 1 := by rw [h1']
        _ = y := mul_one y))
  rw [depth_eq_zero_of_exists_nonzero_hom f hf_ne]
  rfl

@[ext]
private structure CounterRing where
  p : Polynomial (ZMod 2)
  c : ZMod 2

namespace CounterRing

noncomputable section

private instance : Zero CounterRing := ⟨⟨0, 0⟩⟩
private instance : One CounterRing := ⟨⟨1, 0⟩⟩
private instance : Add CounterRing := ⟨fun a b => ⟨a.p + b.p, a.c + b.c⟩⟩
private instance : Neg CounterRing := ⟨fun a => ⟨-a.p, -a.c⟩⟩
private instance : Sub CounterRing := ⟨fun a b => ⟨a.p - b.p, a.c - b.c⟩⟩
private instance : Mul CounterRing :=
  ⟨fun a b => ⟨a.p * b.p, a.p.coeff 0 * b.c + b.p.coeff 0 * a.c⟩⟩

@[simp] private lemma zero_p : (0 : CounterRing).p = 0 := rfl
@[simp] private lemma zero_c : (0 : CounterRing).c = 0 := rfl
@[simp] private lemma one_p : (1 : CounterRing).p = 1 := rfl
@[simp] private lemma one_c : (1 : CounterRing).c = 0 := rfl
@[simp] private lemma add_p (a b : CounterRing) : (a + b).p = a.p + b.p := rfl
@[simp] private lemma add_c (a b : CounterRing) : (a + b).c = a.c + b.c := rfl
@[simp] private lemma neg_p (a : CounterRing) : (-a).p = -a.p := rfl
@[simp] private lemma neg_c (a : CounterRing) : (-a).c = -a.c := rfl
@[simp] private lemma sub_p (a b : CounterRing) : (a - b).p = a.p - b.p := rfl
@[simp] private lemma sub_c (a b : CounterRing) : (a - b).c = a.c - b.c := rfl
@[simp] private lemma mul_p (a b : CounterRing) : (a * b).p = a.p * b.p := rfl
@[simp] private lemma mul_c (a b : CounterRing) :
    (a * b).c = a.p.coeff 0 * b.c + b.p.coeff 0 * a.c := rfl

private instance : CommRing CounterRing where
  add_assoc a b d := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by
    apply CounterRing.ext
    · exact neg_add_cancel a.p
    · exact neg_add_cancel a.c
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b d := by
    ext
    · simp [mul_assoc]
    · simp only [mul_c, mul_p, Polynomial.mul_coeff_zero]
      ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b d := by
    ext
    · simp [left_distrib]
    · simp only [mul_c, add_c, add_p, Polynomial.coeff_add]
      ring
  right_distrib a b d := by
    ext
    · simp [right_distrib]
    · simp only [mul_c, add_c, add_p, Polynomial.coeff_add]
      ring
  mul_comm a b := by
    ext
    · simp [mul_comm]
    · simp only [mul_c]; ring

private def ofPoly : Polynomial (ZMod 2) →+* CounterRing where
  toFun f := ⟨f, 0⟩
  map_one' := rfl
  map_mul' f g := by ext <;> simp
  map_zero' := rfl
  map_add' f g := by ext <;> simp

private instance : Algebra (Polynomial (ZMod 2)) CounterRing :=
  RingHom.toAlgebra ofPoly

private lemma isNoetherianRing_counterRing : IsNoetherianRing CounterRing := by
  classical
  have hfin : Module.Finite (Polynomial (ZMod 2)) CounterRing := by
    rw [Module.finite_def]
    refine ⟨({⟨1, 0⟩, ⟨0, 1⟩} : Finset CounterRing), ?_⟩
    rw [eq_top_iff]
    intro a _
    have hEq : a = a.p • (⟨1, 0⟩ : CounterRing) + (Polynomial.C a.c) • (⟨0, 1⟩ : CounterRing) := by
      apply CounterRing.ext
      · change a.p = (ofPoly a.p * ⟨1, 0⟩).p + (ofPoly (Polynomial.C a.c) * ⟨0, 1⟩).p
        simp [ofPoly]
      · change a.c = (ofPoly a.p * ⟨1, 0⟩).c + (ofPoly (Polynomial.C a.c) * ⟨0, 1⟩).c
        simp [ofPoly]
    rw [hEq]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  haveI : IsNoetherian (Polynomial (ZMod 2)) CounterRing :=
    isNoetherian_of_isNoetherianRing_of_finite (Polynomial (ZMod 2)) CounterRing
  rw [isNoetherianRing_iff]
  refine ⟨fun I => ?_⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I.restrictScalars (Polynomial (ZMod 2)))
  refine ⟨s, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    have hx' : x ∈ I.restrictScalars (Polynomial (ZMod 2)) := by
      rw [← hs]; exact Submodule.subset_span hx
    exact hx'
  · intro x hx
    have hx' : x ∈ Submodule.span (Polynomial (ZMod 2)) (s : Set CounterRing) := by
      rw [hs]; exact hx
    exact Submodule.span_le_restrictScalars (Polynomial (ZMod 2)) CounterRing (s : Set CounterRing) hx'

private def 𝒜Subgroup (n : ℕ) : AddSubgroup CounterRing where
  carrier := {a | (∀ k ≠ n, a.p.coeff k = 0) ∧ (n ≠ 1 → a.c = 0)}
  zero_mem' := ⟨fun _ _ => by simp, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨hap, hac⟩ ⟨hbp, hbc⟩
    refine ⟨fun k hk => ?_, fun hn1 => ?_⟩
    · simp [hap k hk, hbp k hk]
    · simp [hac hn1, hbc hn1]
  neg_mem' := by
    rintro a ⟨hap, hac⟩
    refine ⟨fun k hk => ?_, fun hn1 => ?_⟩
    · simp [hap k hk]
    · simp [hac hn1]

private def 𝒜 (n : ℕ) : Submodule ℤ CounterRing :=
  (𝒜Subgroup n).toIntSubmodule

private lemma mem_𝒜_iff {n : ℕ} {a : CounterRing} :
    a ∈ 𝒜 n ↔ (∀ k ≠ n, a.p.coeff k = 0) ∧ (n ≠ 1 → a.c = 0) :=
  Iff.rfl

private lemma eq_monomial_of_mem_𝒜 {n : ℕ} {a : CounterRing} (ha : a ∈ 𝒜 n) :
    a.p = Polynomial.monomial n (a.p.coeff n) := by
  ext k
  rw [Polynomial.coeff_monomial]
  split_ifs with hkn
  · subst hkn; rfl
  · exact ha.1 k (Ne.symm hkn)

private instance : SetLike.GradedMonoid 𝒜 where
  one_mem := ⟨fun k hk => by simp [Polynomial.coeff_one, hk], fun _ => rfl⟩
  mul_mem := by
    rintro i j a b ha hb
    refine ⟨fun k hk => ?_, fun hij => ?_⟩
    · rw [mul_p, eq_monomial_of_mem_𝒜 ha, eq_monomial_of_mem_𝒜 hb,
        Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial, if_neg (Ne.symm hk)]
    · rw [mul_c]
      have h1 : a.p.coeff 0 * b.c = 0 := by
        by_cases hj : j = 1
        · subst hj
          have hi0 : 0 ≠ i := by omega
          rw [ha.1 0 hi0, zero_mul]
        · rw [hb.2 hj, mul_zero]
      have h2 : b.p.coeff 0 * a.c = 0 := by
        by_cases hi : i = 1
        · subst hi
          have hj0 : 0 ≠ j := by omega
          rw [hb.1 0 hj0, zero_mul]
        · rw [ha.2 hi, mul_zero]
      rw [h1, h2, add_zero]

private def decomposeFun (a : CounterRing) : ⨁ n : ℕ, 𝒜 n :=
  ∑ n ∈ insert 1 a.p.support,
    DirectSum.of (fun i => 𝒜 i) n
      ⟨⟨Polynomial.monomial n (a.p.coeff n), if n = 1 then a.c else 0⟩, by
        refine ⟨fun k hk => ?_, fun hn1 => ?_⟩
        · simp [Polynomial.coeff_monomial, Ne.symm hk]
        · simp [hn1]⟩

private lemma coe_decomposeFun (a : CounterRing) :
    DirectSum.coeAddMonoidHom 𝒜 (decomposeFun a) = a := by
  rw [decomposeFun, map_sum]
  simp only [DirectSum.coeAddMonoidHom_of]
  have hsum_p : ∀ s : Finset ℕ, (∑ n ∈ s, (⟨Polynomial.monomial n (a.p.coeff n), if n = 1 then a.c else 0⟩ : CounterRing)).p =
      ∑ n ∈ s, Polynomial.monomial n (a.p.coeff n) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hn ih => simp [Finset.sum_insert hn, ih]
  have hsum_c : ∀ s : Finset ℕ, (∑ n ∈ s, (⟨Polynomial.monomial n (a.p.coeff n), if n = 1 then a.c else 0⟩ : CounterRing)).c =
      ∑ n ∈ s, (if n = 1 then a.c else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hn ih => simp [Finset.sum_insert hn, ih]
  apply CounterRing.ext
  · rw [hsum_p]
    have hsub : a.p.support ⊆ insert 1 a.p.support := Finset.subset_insert 1 _
    conv_rhs => rw [Polynomial.as_sum_support a.p]
    symm
    refine Finset.sum_subset hsub ?_
    intro n _ hn
    simp only [Polynomial.mem_support_iff, not_not] at hn
    simp [hn]
  · rw [hsum_c]
    simp

private lemma decomposeFun_apply (u : CounterRing) (n : ℕ) :
    (decomposeFun u n : CounterRing) =
      ⟨Polynomial.monomial n (u.p.coeff n), if n = 1 then u.c else 0⟩ := by
  have hval : decomposeFun u n =
      ⟨⟨Polynomial.monomial n (u.p.coeff n), if n = 1 then u.c else 0⟩, by
        refine ⟨fun k hk => ?_, fun hn1 => ?_⟩
        · simp [Polynomial.coeff_monomial, Ne.symm hk]
        · simp [hn1]⟩ := by
    rw [decomposeFun, DFinsupp.finset_sum_apply]
    by_cases hn : n ∈ insert 1 u.p.support
    · rw [Finset.sum_eq_single n]
      · simp [DirectSum.of_eq_same]
      · intro m _ hmn
        simp [DirectSum.of_eq_of_ne _ _ _ hmn]
      · intro h; exact absurd hn h
    · rw [Finset.sum_eq_zero]
      · ext
        · have h0 : u.p.coeff n = 0 := by
            have hnot : n ∉ u.p.support := fun h => hn (Finset.mem_insert_of_mem h)
            simpa [Polynomial.mem_support_iff] using hnot
          simp [h0]
        · have hne1 : n ≠ 1 := fun h => hn (by rw [h]; exact Finset.mem_insert_self 1 _)
          simp [hne1]
      · intro m hm
        have hmn : m ≠ n := fun h => hn (h ▸ hm)
        simp [DirectSum.of_eq_of_ne _ _ _ hmn]
  exact congrArg Subtype.val hval

private lemma decomposeFun_coe (x : ⨁ n : ℕ, 𝒜 n) :
    decomposeFun (DirectSum.coeAddMonoidHom 𝒜 x) = x := by
  have hadd : ∀ a b : CounterRing, decomposeFun (a + b) = decomposeFun a + decomposeFun b := by
    intro a b
    apply DFinsupp.ext
    intro n
    apply Subtype.ext
    change (decomposeFun (a + b) n : CounterRing) =
      (decomposeFun a n : CounterRing) + (decomposeFun b n : CounterRing)
    rw [decomposeFun_apply, decomposeFun_apply, decomposeFun_apply]
    apply CounterRing.ext
    · simp [Polynomial.monomial_add]
    · split_ifs <;> simp
  induction x using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    apply DFinsupp.ext
    intro n
    apply Subtype.ext
    rw [decomposeFun_apply]
    apply CounterRing.ext <;> simp
  | of i y =>
    rw [DirectSum.coeAddMonoidHom_of]
    apply DFinsupp.ext
    intro n
    apply Subtype.ext
    rw [decomposeFun_apply]
    by_cases hni : i = n
    · subst hni
      rw [DirectSum.of_eq_same]
      apply CounterRing.ext
      · exact (eq_monomial_of_mem_𝒜 y.2).symm
      · by_cases hi1 : i = 1
        · simp [hi1]
        · simp [hi1, y.2.2 hi1]
    · rw [DirectSum.of_eq_of_ne _ _ _ hni]
      apply CounterRing.ext
      · simp [y.2.1 n (Ne.symm hni)]
      · by_cases hn1 : n = 1
        · subst hn1
          have hi1 : i ≠ 1 := hni
          simp [y.2.2 hi1]
        · simp [hn1]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, hadd, ih₁, ih₂]

private instance : DirectSum.Decomposition 𝒜 where
  decompose' := decomposeFun
  left_inv := coe_decomposeFun
  right_inv := decomposeFun_coe

private instance : GradedAlgebra 𝒜 :=
  GradedRing.mk

private lemma isField_𝒜0 : IsField (𝒜 0) := by
  refine ⟨⟨0, 1, ?_⟩, fun x y => mul_comm x y, ?_⟩
  · intro h
    have h1 := congrArg (fun z : 𝒜 0 => z.1.p.coeff 0) h
    simp at h1
  · intro x hx
    have hx_eq : x = 1 := by
      rcases zmod2_eq_zero_or_one (x.1.p.coeff 0) with h0 | h1
      · exfalso
        apply hx
        ext
        · rw [eq_monomial_of_mem_𝒜 x.2, h0, Polynomial.monomial_zero_right]; rfl
        · exact x.2.2 (by omega)
      · ext
        · rw [eq_monomial_of_mem_𝒜 x.2, h1]; simp
        · exact x.2.2 (by omega)
    exact ⟨1, by rw [hx_eq, mul_one]⟩

private lemma adjoin_𝒜1_eq_top :
    Algebra.adjoin (𝒜 0) (𝒜 1 : Set CounterRing) = (⊤ : Subalgebra (𝒜 0) CounterRing) := by
  rw [eq_top_iff]
  intro a _
  have hy_mem : (⟨Polynomial.X, 0⟩ : CounterRing) ∈ Algebra.adjoin (𝒜 0) (𝒜 1 : Set CounterRing) := by
    apply Algebra.subset_adjoin
    refine ⟨fun k hk => ?_, fun h => absurd rfl h⟩
    rw [Polynomial.coeff_X, if_neg (Ne.symm hk)]
  have hx_mem : (⟨0, 1⟩ : CounterRing) ∈ Algebra.adjoin (𝒜 0) (𝒜 1 : Set CounterRing) := by
    apply Algebra.subset_adjoin
    refine ⟨fun k _ => by simp, fun h => absurd rfl h⟩
  have hpoly : ∀ p : Polynomial (ZMod 2), (⟨p, 0⟩ : CounterRing) ∈ Algebra.adjoin (𝒜 0) (𝒜 1 : Set CounterRing) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      have : (⟨p₁ + p₂, 0⟩ : CounterRing) = ⟨p₁, 0⟩ + ⟨p₂, 0⟩ := by ext <;> simp
      rw [this]
      exact add_mem ih₁ ih₂
    | monomial n r =>
      rcases zmod2_eq_zero_or_one r with rfl | rfl
      · simp only [Polynomial.monomial_zero_right]
        exact zero_mem _
      · have hpow : (⟨Polynomial.monomial n 1, 0⟩ : CounterRing) = (⟨Polynomial.X, 0⟩ : CounterRing) ^ n := by
          induction n with
          | zero => apply CounterRing.ext <;> simp
          | succ n ih =>
            rw [pow_succ, ← ih]
            apply CounterRing.ext
            · simp only [mul_p]
              rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, mul_one]
            · simp
        rw [hpow]
        exact pow_mem hy_mem n
  have ha_split : a = ⟨a.p, 0⟩ + ⟨0, a.c⟩ := by ext <;> simp
  rw [ha_split]
  refine add_mem (hpoly a.p) ?_
  rcases zmod2_eq_zero_or_one a.c with hc | hc
  · rw [hc]; exact zero_mem _
  · rw [hc]; exact hx_mem

private lemma isField_homogLoc (p : Ideal CounterRing) (hp : p.IsPrime) :
    IsField (HomogeneousLocalization.AtPrime 𝒜 p) := by
  have hx_mem_p : (⟨0, 1⟩ : CounterRing) ∈ p := by
    have hsq : (⟨0, 1⟩ : CounterRing) * ⟨0, 1⟩ = 0 := by ext <;> simp
    have h0 : (⟨0, 1⟩ : CounterRing) * ⟨0, 1⟩ ∈ p := by rw [hsq]; exact p.zero_mem
    rcases hp.mem_or_mem h0 with h | h <;> exact h
  have h01 : ∀ z : HomogeneousLocalization.AtPrime 𝒜 p, z = 0 ∨ z = 1 := by
    intro z
    obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
    set d := c.deg
    by_cases hd1 : d = 1
    · have hden_coeff : c.den.1.p.coeff d = 1 := by
        rcases zmod2_eq_zero_or_one (c.den.1.p.coeff d) with h0 | h1
        · exfalso
          have hden_p0 : c.den.1.p = 0 := by
            rw [eq_monomial_of_mem_𝒜 c.den.2, h0, Polynomial.monomial_zero_right]
          have hden_mem : c.den.1 ∈ p := by
            rcases zmod2_eq_zero_or_one c.den.1.c with hc0 | hc1
            · have : c.den.1 = 0 := CounterRing.ext hden_p0 hc0
              rw [this]; exact p.zero_mem
            · have : c.den.1 = ⟨0, 1⟩ := CounterRing.ext hden_p0 hc1
              rw [this]; exact hx_mem_p
          exact c.den_mem hden_mem
        · exact h1
      have hden_p : c.den.1.p = Polynomial.X := by
        have hmon := eq_monomial_of_mem_𝒜 c.den.2
        rw [hmon, hden_coeff, show c.deg = 1 from hd1, Polynomial.monomial_one_one_eq_X]
      have hy_not_p : (⟨Polynomial.X, 0⟩ : CounterRing) ∈ p.primeCompl := by
        intro hy_p
        apply c.den_mem
        rcases zmod2_eq_zero_or_one c.den.1.c with hc0 | hc1
        · have : c.den.1 = ⟨Polynomial.X, 0⟩ := CounterRing.ext hden_p hc0
          rw [this]; exact hy_p
        · have : c.den.1 = ⟨Polynomial.X, 0⟩ + ⟨0, 1⟩ := by
            apply CounterRing.ext
            · simp [hden_p]
            · simp [hc1]
          rw [this]; exact p.add_mem hy_p hx_mem_p
      rcases zmod2_eq_zero_or_one (c.num.1.p.coeff d) with h0 | h1
      · left
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero,
          ← Localization.mk_zero (1 : p.primeCompl), Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨⟨⟨Polynomial.X, 0⟩, hy_not_p⟩, ?_⟩
        have hnum_p : c.num.1.p = 0 := by
          rw [eq_monomial_of_mem_𝒜 c.num.2, h0, Polynomial.monomial_zero_right]
        apply CounterRing.ext <;> simp [hnum_p]
      · right
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one]
        have h1mk : (1 : Localization p.primeCompl) = Localization.mk 1 1 := (Localization.mk_one).symm
        rw [h1mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨⟨⟨Polynomial.X, 0⟩, hy_not_p⟩, ?_⟩
        have hnum_p : c.num.1.p = Polynomial.X := by
          have hmon := eq_monomial_of_mem_𝒜 c.num.2
          rw [hmon, h1, show c.deg = 1 from hd1, Polynomial.monomial_one_one_eq_X]
        apply CounterRing.ext <;> simp [hnum_p, hden_p]
    · have hden_coeff : c.den.1.p.coeff d = 1 := by
        rcases zmod2_eq_zero_or_one (c.den.1.p.coeff d) with h0 | h1
        · exfalso
          apply c.den_mem
          have h0' : c.den.1 = 0 := by
            ext
            · rw [eq_monomial_of_mem_𝒜 c.den.2, h0, Polynomial.monomial_zero_right]; rfl
            · exact c.den.2.2 hd1
          rw [h0']; exact p.zero_mem
        · exact h1
      rcases zmod2_eq_zero_or_one (c.num.1.p.coeff d) with h0 | h1
      · left
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero]
        have hnum0 : c.num.1 = 0 := by
          ext
          · rw [eq_monomial_of_mem_𝒜 c.num.2, h0, Polynomial.monomial_zero_right]; rfl
          · exact c.num.2.2 hd1
        rw [hnum0]
        exact Localization.mk_zero _
      · right
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one]
        have heq : c.num.1 = c.den.1 := by
          ext
          · rw [eq_monomial_of_mem_𝒜 c.num.2, eq_monomial_of_mem_𝒜 c.den.2, h1, hden_coeff]
          · rw [c.num.2.2 hd1, c.den.2.2 hd1]
        rw [heq]
        exact Localization.mk_self ⟨c.den.1, c.den_mem⟩
  refine ⟨⟨0, 1, zero_ne_one⟩, fun x y => mul_comm x y, ?_⟩
  intro z hz
  rcases h01 z with rfl | rfl
  · exact absurd rfl hz
  · exact ⟨1, mul_one 1⟩

private def ev0 : CounterRing →+* ZMod 2 where
  toFun a := a.p.coeff 0
  map_one' := by simp
  map_mul' a b := by simp [Polynomial.mul_coeff_zero]
  map_zero' := by simp
  map_add' a b := by simp

private def projP : CounterRing →+* Polynomial (ZMod 2) where
  toFun a := a.p
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma not_isCohenMacaulayRing_counterRing : ¬ IsCohenMacaulayRing CounterRing := by
  intro hCM
  let 𝔪 : Ideal CounterRing := RingHom.ker ev0
  let 𝔭₀ : Ideal CounterRing := RingHom.ker projP
  have h𝔪 : 𝔪.IsPrime := RingHom.ker_isPrime ev0
  have h𝔭₀ : 𝔭₀.IsPrime := RingHom.ker_isPrime projP
  have hle : 𝔭₀ ≤ 𝔪 := by
    intro a ha
    change a.p.coeff 0 = 0
    have hap : a.p = 0 := ha
    rw [hap, Polynomial.coeff_zero]
  have hlt : 𝔭₀ < 𝔪 := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hX_mem : (⟨Polynomial.X, 0⟩ : CounterRing) ∈ 𝔪 := by
      change (Polynomial.X : Polynomial (ZMod 2)).coeff 0 = 0
      simp
    rw [← heq] at hX_mem
    have hX0 : (Polynomial.X : Polynomial (ZMod 2)) = 0 := hX_mem
    exact Polynomial.X_ne_zero hX0
  have hlocCM : IsCohenMacaulayLocalRing (Localization.AtPrime 𝔪) := hCM.CM_localize 𝔪 h𝔪
  set R := Localization.AtPrime 𝔪
  let x₀ : R := algebraMap CounterRing R ⟨0, 1⟩
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [IsLocalization.map_eq_zero_iff 𝔪.primeCompl R] at h0
    obtain ⟨⟨s, hs⟩, hmul⟩ := h0
    have hc := congrArg CounterRing.c hmul
    simp only [mul_c, zero_c, zero_p, Polynomial.coeff_zero, zero_mul, add_zero, mul_one] at hc
    exact hs hc
  have hx₀_ann : ∀ m ∈ IsLocalRing.maximalIdeal R, m * x₀ = 0 := by
    intro m hm
    induction m using Localization.induction_on with
    | H a_s =>
      rcases a_s with ⟨a, s⟩
      have ha : a ∈ 𝔪 := by
        by_contra ha_not
        have hu : IsUnit (Localization.mk a s : R) := by
          refine isUnit_iff_exists_inv.mpr ⟨Localization.mk s.1 ⟨a, ha_not⟩, ?_⟩
          rw [Localization.mk_mul, mul_comm a s.1]
          exact Localization.mk_self ⟨s.1 * a, 𝔪.primeCompl.mul_mem s.2 ha_not⟩
        exact (IsLocalRing.not_mem_maximalIdeal.mpr hu) hm
      have hax : a * (⟨0, 1⟩ : CounterRing) = 0 := by
        ext
        · simp
        · have ha0 : a.p.coeff 0 = 0 := ha
          simp [ha0]
      change Localization.mk a s * Localization.mk ⟨0, 1⟩ 1 = 0
      rw [Localization.mk_mul, hax, Localization.mk_zero]
  let annMap : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] R :=
    Submodule.liftQ (IsLocalRing.maximalIdeal R)
      (LinearMap.mulRight R x₀) (by
        intro m hm
        exact hx₀_ann m hm)
  have hann_ne : annMap ≠ 0 := by
    intro h0
    have h1 : annMap (Submodule.Quotient.mk 1) = 0 := by rw [h0]; rfl
    rw [Submodule.liftQ_apply] at h1
    have h1' : x₀ = 0 := by simpa using h1
    exact hx₀_ne h1'
  have hdepth0 : IsLocalRing.depth (ModuleCat.of R R) = 0 :=
    depth_eq_zero_of_exists_nonzero_hom annMap hann_ne
  let e := IsLocalization.orderIsoOfPrime 𝔪.primeCompl R
  have hdisj₀ : Disjoint (𝔪.primeCompl : Set CounterRing) (𝔭₀ : Set CounterRing) :=
    Set.disjoint_left.mpr (fun _ hx hxp => hx (hle hxp))
  have hdisj₁ : Disjoint (𝔪.primeCompl : Set CounterRing) (𝔪 : Set CounterRing) :=
    Set.disjoint_left.mpr (fun _ hx hxm => hx hxm)
  let Q₀ : PrimeSpectrum R := ⟨(e.symm ⟨𝔭₀, h𝔭₀, hdisj₀⟩).1, (e.symm ⟨𝔭₀, h𝔭₀, hdisj₀⟩).2⟩
  let Q₁ : PrimeSpectrum R := ⟨(e.symm ⟨𝔪, h𝔪, hdisj₁⟩).1, (e.symm ⟨𝔪, h𝔪, hdisj₁⟩).2⟩
  have hQ_lt : Q₀ < Q₁ := by
    change (e.symm ⟨𝔭₀, h𝔭₀, hdisj₀⟩).1 < (e.symm ⟨𝔪, h𝔪, hdisj₁⟩).1
    exact e.symm.strictMono hlt
  have hdim_ge1 : (1 : WithBot ℕ∞) ≤ ringKrullDim R :=
    Order.one_le_krullDim_iff.mpr ⟨Q₀, Q₁, hQ_lt⟩
  have hdim0 : ringKrullDim R = 0 := by
    rw [hlocCM.depth_eq_dim, hdepth0]
    rfl
  rw [hdim0] at hdim_ge1
  exact absurd hdim_ge1 (by decide)

end

end CounterRing

/--
Disproof of `FATE-X_75`: the stated equivalence is false in `v4.19.0` with the exact definitions
from `FATE-X_75_statement.lean`.
-/
theorem not_gradedAlgebra_isCohenMacaulay_iff_homogeneously_localize :
    ¬ (∀ {A : Type} [CommRing A] [IsNoetherianRing A]
      (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜] (_ : IsField (𝒜 0))
      (_ : Algebra.adjoin (𝒜 0) (𝒜 1) = (⊤ : Subalgebra (𝒜 0) A)),
      IsCohenMacaulayRing A ↔
        ∀ p : Ideal A, (_ : p.IsPrime) → p.IsHomogeneous 𝒜 →
          IsCohenMacaulayLocalRing (HomogeneousLocalization.AtPrime 𝒜 p)) := by
  intro hAll
  haveI : IsNoetherianRing CounterRing := CounterRing.isNoetherianRing_counterRing
  have hiff := hAll CounterRing.𝒜 CounterRing.isField_𝒜0 CounterRing.adjoin_𝒜1_eq_top
  have hCM : IsCohenMacaulayRing CounterRing :=
    hiff.mpr (fun p hp _ => isCohenMacaulayLocalRing_of_isField (CounterRing.isField_homogLoc p hp))
  exact CounterRing.not_isCohenMacaulayRing_counterRing hCM

#print axioms not_gradedAlgebra_isCohenMacaulay_iff_homogeneously_localize
