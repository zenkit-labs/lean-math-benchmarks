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

namespace FATE64

noncomputable section

private lemma depth_le_one_of_witness {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    (a u : A) (ha_ne : a ≠ 0) (ha_mem : a ∈ IsLocalRing.maximalIdeal A)
    (hmul : ∀ x ∈ IsLocalRing.maximalIdeal A, x * u ∈ Ideal.span ({a} : Set A))
    (hu_not : u ∉ Ideal.span ({a} : Set A)) :
    IsLocalRing.depth (ModuleCat.of A A) ≤ 1 := by
  let m : Ideal A := IsLocalRing.maximalIdeal A
  have hnot_sub : ¬ Subsingleton (CategoryTheory.Abelian.Ext.{0}
      (ModuleCat.of A (A ⧸ m)) (ModuleCat.of A A) 1) := by
    intro hsub
    let Ia : Ideal A := Ideal.span ({a} : Set A)
    let f_lin : A →ₗ[A] A := LinearMap.mulLeft A a
    let g_lin : A →ₗ[A] (A ⧸ Ia) := Ia.mkQ
    have hfg : g_lin.comp f_lin = 0 := by
      apply LinearMap.ext; intro x
      change Ideal.Quotient.mk Ia (a * x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨x, rfl⟩
    let S : CategoryTheory.ShortComplex (ModuleCat.{0} A) :=
      CategoryTheory.ShortComplex.moduleCatMk f_lin g_lin hfg
    have hS_exact : S.Exact := by
      rw [CategoryTheory.ShortComplex.moduleCat_exact_iff_range_eq_ker]
      ext x
      simp only [S, CategoryTheory.ShortComplex.moduleCatMk, LinearMap.mem_range,
        LinearMap.mem_ker, f_lin, g_lin, Submodule.mkQ_apply]
      change (∃ y, a * y = x) ↔ Ideal.Quotient.mk Ia x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
    have hS_mono : CategoryTheory.Mono S.f := by
      rw [ModuleCat.mono_iff_injective]
      change Function.Injective (fun x : A => a * x)
      intro x y hxy
      exact mul_left_cancel₀ ha_ne hxy
    have hS_epi : CategoryTheory.Epi S.g := by
      rw [ModuleCat.epi_iff_surjective]
      change Function.Surjective (Ideal.Quotient.mk Ia)
      exact Ideal.Quotient.mk_surjective
    have hS : S.ShortExact := { exact := hS_exact, mono_f := hS_mono, epi_g := hS_epi }
    let φ0 : A →ₗ[A] (A ⧸ Ia) := Ia.mkQ.comp (LinearMap.mulRight A u)
    have hker : m ≤ LinearMap.ker φ0 := by
      intro x hx
      change Ideal.Quotient.mk Ia (x * u) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hmul x hx
    let φ : (A ⧸ m) →ₗ[A] (A ⧸ Ia) := m.liftQ φ0 hker
    let Xmod := ModuleCat.of A (A ⧸ m)
    let x3 : CategoryTheory.Abelian.Ext.{0} Xmod S.X₃ 0 :=
      CategoryTheory.Abelian.Ext.mk₀ (ModuleCat.ofHom φ)
    have hx3_zero : x3.comp hS.extClass (zero_add 1) = 0 := @Subsingleton.elim _ hsub _ _
    obtain ⟨x2, hx2⟩ :=
      CategoryTheory.Abelian.Ext.covariant_sequence_exact₃ Xmod hS x3 (zero_add 1) hx3_zero
    let ψ : Xmod ⟶ ModuleCat.of A A := CategoryTheory.Abelian.Ext.addEquiv₀ x2
    have hψ_zero : ψ = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hmul0 : a • (Ideal.Quotient.mk m r : A ⧸ m) = 0 := by
        change Ideal.Quotient.mk m (a * r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact m.mul_mem_right r ha_mem
      have h1 : a * ψ (Ideal.Quotient.mk m r) = 0 := by
        have := ψ.hom.map_smul a (Ideal.Quotient.mk m r)
        rw [hmul0, map_zero] at this
        simpa [smul_eq_mul] using this.symm
      exact (mul_eq_zero.mp h1).resolve_left ha_ne
    have hx2_zero : x2 = 0 := by
      rw [← CategoryTheory.Abelian.Ext.mk₀_addEquiv₀_apply x2]
      change CategoryTheory.Abelian.Ext.mk₀ ψ = 0
      rw [hψ_zero, CategoryTheory.Abelian.Ext.mk₀_zero]
    have hx3_eq0 : x3 = 0 := by
      rw [← hx2, hx2_zero, CategoryTheory.Abelian.Ext.zero_comp]
    have hφ_zero : ModuleCat.ofHom φ = 0 := by
      have h1 : CategoryTheory.Abelian.Ext.addEquiv₀ x3 = 0 := by
        rw [hx3_eq0, map_zero]
      have h2 : CategoryTheory.Abelian.Ext.addEquiv₀ x3 = ModuleCat.ofHom φ :=
        CategoryTheory.Abelian.Ext.addEquiv₀.apply_symm_apply (ModuleCat.ofHom φ)
      exact h2.symm.trans h1
    have hφ1 : φ (Ideal.Quotient.mk m 1) = 0 := by
      have := congrArg (fun f : Xmod ⟶ S.X₃ => f (Ideal.Quotient.mk m 1)) hφ_zero
      exact this
    have hφ1' : Ideal.Quotient.mk Ia u = 0 := by
      change Ideal.Quotient.mk Ia (1 * u) = 0 at hφ1
      rwa [one_mul] at hφ1
    rw [Ideal.Quotient.eq_zero_iff_mem] at hφ1'
    exact hu_not hφ1'
  change sSup {n : ℕ∞ | ∀ i : ℕ, i < n → Subsingleton (CategoryTheory.Abelian.Ext.{0}
      (ModuleCat.of A (A ⧸ m)) (ModuleCat.of A A) i)} ≤ 1
  apply sSup_le
  intro n hn
  by_cases hle : n ≤ 1
  · exact hle
  · exfalso
    have hlt : ((1 : ℕ) : ℕ∞) < n := by
      simpa using lt_of_not_ge hle
    exact hnot_sub (hn 1 hlt)

private lemma not_cm_of_dim_and_witness {A : Type} [CommRing A] [IsDomain A]
    [IsLocalRing A] (hloc : IsCohenMacaulayLocalRing A)
    (hdim : (2 : WithBot ℕ∞) ≤ ringKrullDim A)
    (a u : A) (ha_ne : a ≠ 0) (ha_mem : a ∈ IsLocalRing.maximalIdeal A)
    (hmul : ∀ x ∈ IsLocalRing.maximalIdeal A, x * u ∈ Ideal.span ({a} : Set A))
    (hu_not : u ∉ Ideal.span ({a} : Set A)) : False := by
  have hdepth_le : (IsLocalRing.depth (ModuleCat.of A A) : WithBot ℕ∞) ≤ 1 :=
    WithBot.coe_le_coe.mpr (depth_le_one_of_witness a u ha_ne ha_mem hmul hu_not)
  have hdim_eq : ringKrullDim A = IsLocalRing.depth (ModuleCat.of A A) := hloc.depth_eq_dim
  rw [hdim_eq] at hdim
  have h21 : (2 : WithBot ℕ∞) ≤ 1 := le_trans hdim hdepth_le
  norm_num at h21

variable (k : Type) [Field k]

private abbrev GenSet (k : Type) [Field k] : Set (MvPolynomial (Fin 2) k) :=
  {(X 0) ^ 4, (X 0) ^ 3 * X 1, X 0 * (X 1) ^ 3, (X 1) ^ 4}

private abbrev R (k : Type) [Field k] := Algebra.adjoin k (GenSet k)

private def ga : R k := ⟨(X 0) ^ 4, Algebra.subset_adjoin (by simp [GenSet])⟩
private def gb : R k := ⟨(X 0) ^ 3 * X 1, Algebra.subset_adjoin (by simp [GenSet])⟩
private def gc : R k := ⟨X 0 * (X 1) ^ 3, Algebra.subset_adjoin (by simp [GenSet])⟩
private def gd : R k := ⟨(X 1) ^ 4, Algebra.subset_adjoin (by simp [GenSet])⟩

private def GoodExp (e : Fin 2 →₀ ℕ) : Prop :=
  (e 0 + e 1) % 4 = 0 ∧ ¬ (e 0 = 2 ∧ e 1 = 2)

private lemma goodExp_zero : GoodExp 0 := by
  simp [GoodExp]

private lemma goodExp_add {e₁ e₂ : Fin 2 →₀ ℕ} (h₁ : GoodExp e₁) (h₂ : GoodExp e₂) :
    GoodExp (e₁ + e₂) := by
  rcases h₁ with ⟨h1m, h1n⟩
  rcases h₂ with ⟨h2m, h2n⟩
  refine ⟨?_, ?_⟩
  · simp only [Finsupp.coe_add, Pi.add_apply]; omega
  · rintro ⟨ha, hb⟩
    simp only [Finsupp.coe_add, Pi.add_apply] at ha hb
    have hsum : (e₁ 0 + e₁ 1) + (e₂ 0 + e₂ 1) = 4 := by omega
    have h1z_or : e₁ 0 + e₁ 1 = 0 ∨ e₁ 0 + e₁ 1 = 4 := by omega
    rcases h1z_or with h1z | h14
    · exact h2n ⟨by omega, by omega⟩
    · exact h1n ⟨by omega, by omega⟩

private def goodSubalgebra : Subalgebra k (MvPolynomial (Fin 2) k) where
  carrier := {p | ∀ e ∈ p.support, GoodExp e}
  mul_mem' := by
    intro p q hp hq e he
    rw [MvPolynomial.mem_support_iff] at he
    rw [MvPolynomial.coeff_mul] at he
    obtain ⟨⟨e₁, e₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Finset.mem_antidiagonal] at hmem
    rw [← hmem]
    have h1 : e₁ ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have h2 : e₂ ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    exact goodExp_add (hp e₁ h1) (hq e₂ h2)
  add_mem' := by
    intro p q hp hq e he
    have hsub := MvPolynomial.support_add (p := p) (q := q) he
    rcases Finset.mem_union.mp hsub with h | h
    · exact hp e h
    · exact hq e h
  algebraMap_mem' := by
    intro c e he
    rw [MvPolynomial.algebraMap_eq] at he
    by_cases he0 : e = 0
    · subst he0; exact goodExp_zero
    · exfalso
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, if_neg (Ne.symm he0)] at he
      exact he rfl

private lemma R_le_goodSubalgebra : R k ≤ goodSubalgebra k := by
  rw [Algebra.adjoin_le_iff]
  intro p hp
  simp only [GenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  change ∀ e ∈ p.support, GoodExp e
  rcases hp with rfl | rfl | rfl | rfl
  · intro e he
    have h1 : (X 0 : MvPolynomial (Fin 2) k) ^ 4 = monomial (Finsupp.single 0 4) (1 : k) := by
      rw [X_pow_eq_monomial]
    rw [h1] at he
    have h2 := MvPolynomial.support_monomial_subset he
    rw [Finset.mem_singleton] at h2; subst h2
    simp [GoodExp]
  · intro e he
    have h1 : (X 0 : MvPolynomial (Fin 2) k) ^ 3 * X 1 =
        monomial (Finsupp.single 0 3 + Finsupp.single 1 1) (1 : k) := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    rw [h1] at he
    have h2 := MvPolynomial.support_monomial_subset he
    rw [Finset.mem_singleton] at h2; subst h2
    simp [GoodExp]
  · intro e he
    have h1 : (X 0 : MvPolynomial (Fin 2) k) * (X 1) ^ 3 =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 3) (1 : k) := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    rw [h1] at he
    have h2 := MvPolynomial.support_monomial_subset he
    rw [Finset.mem_singleton] at h2; subst h2
    simp [GoodExp]
  · intro e he
    have h1 : (X 1 : MvPolynomial (Fin 2) k) ^ 4 = monomial (Finsupp.single 1 4) (1 : k) := by
      rw [X_pow_eq_monomial]
    rw [h1] at he
    have h2 := MvPolynomial.support_monomial_subset he
    rw [Finset.mem_singleton] at h2; subst h2
    simp [GoodExp]

private lemma coeff_22_eq_zero (f : R k) :
    MvPolynomial.coeff (Finsupp.single 0 2 + Finsupp.single 1 2) f.1 = 0 := by
  by_contra hne
  have hmem : Finsupp.single 0 2 + Finsupp.single 1 2 ∈ f.1.support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hgood : GoodExp (Finsupp.single 0 2 + Finsupp.single 1 2) :=
    R_le_goodSubalgebra k f.2 _ hmem
  exact hgood.2 ⟨by simp, by simp⟩

private def eval00 : R k →+* k :=
  (MvPolynomial.eval ![0, 0]).comp (R k).val.toRingHom

private def P : Ideal (R k) := RingHom.ker (eval00 k)

private lemma eval00_apply (f : R k) : eval00 k f = MvPolynomial.eval ![0, 0] f.1 := rfl

private lemma eval00_ga : eval00 k (ga k) = 0 := by rw [eval00_apply]; simp [ga]
private lemma eval00_gb : eval00 k (gb k) = 0 := by rw [eval00_apply]; simp [gb]
private lemma eval00_gc : eval00 k (gc k) = 0 := by rw [eval00_apply]; simp [gc]
private lemma eval00_gd : eval00 k (gd k) = 0 := by rw [eval00_apply]; simp [gd]

private lemma eval00_eq_coeff_zero (f : R k) :
    eval00 k f = MvPolynomial.coeff 0 f.1 := by
  rw [eval00_apply]
  have h0 : (![0, 0] : Fin 2 → k) = 0 := by ext i; fin_cases i <;> rfl
  rw [h0, MvPolynomial.eval_zero]
  rfl

private instance P_isMaximal : (P k).IsMaximal := by
  have hsurj : Function.Surjective (eval00 k) := fun c =>
    ⟨algebraMap k (R k) c, by
      rw [eval00_apply]
      change MvPolynomial.eval ![0, 0] (MvPolynomial.C c) = c
      simp⟩
  exact RingHom.ker_isMaximal_of_surjective (eval00 k) hsurj

private instance P_isPrime : (P k).IsPrime := (P_isMaximal k).isPrime

private lemma P_eq_span :
    P k = Ideal.span ({ga k, gb k, gc k, gd k} : Set (R k)) := by
  set J := Ideal.span ({ga k, gb k, gc k, gd k} : Set (R k))
  apply le_antisymm
  · have hmem : ∀ f : R k, f - algebraMap k (R k) (eval00 k f) ∈ J := by
      rintro ⟨p, hp⟩
      induction hp using Algebra.adjoin_induction with
      | mem x hx =>
        simp only [GenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · change ga k - algebraMap k (R k) (eval00 k (ga k)) ∈ J
          rw [eval00_ga, map_zero, sub_zero]; exact Ideal.subset_span (by simp)
        · change gb k - algebraMap k (R k) (eval00 k (gb k)) ∈ J
          rw [eval00_gb, map_zero, sub_zero]; exact Ideal.subset_span (by simp)
        · change gc k - algebraMap k (R k) (eval00 k (gc k)) ∈ J
          rw [eval00_gc, map_zero, sub_zero]; exact Ideal.subset_span (by simp)
        · change gd k - algebraMap k (R k) (eval00 k (gd k)) ∈ J
          rw [eval00_gd, map_zero, sub_zero]; exact Ideal.subset_span (by simp)
      | algebraMap c =>
        have hev : eval00 k (algebraMap k (R k) c) = c := by
          rw [eval00_apply]
          change MvPolynomial.eval ![0, 0] (MvPolynomial.C c) = c
          simp
        change algebraMap k (R k) c - algebraMap k (R k) (eval00 k (algebraMap k (R k) c)) ∈ J
        rw [hev, sub_self]
        exact J.zero_mem
      | add x y hx hy ihx ihy =>
        let rx : R k := ⟨x, hx⟩
        let ry : R k := ⟨y, hy⟩
        have h : (⟨x + y, add_mem hx hy⟩ : R k) -
            algebraMap k (R k) (eval00 k ⟨x + y, add_mem hx hy⟩) =
            (rx - algebraMap k (R k) (eval00 k rx)) + (ry - algebraMap k (R k) (eval00 k ry)) := by
          have hadd : (⟨x + y, add_mem hx hy⟩ : R k) = rx + ry := rfl
          rw [hadd, (eval00 k).map_add, (algebraMap k (R k)).map_add]; ring
        rw [h]
        exact J.add_mem ihx ihy
      | mul x y hx hy ihx ihy =>
        let rx : R k := ⟨x, hx⟩
        let ry : R k := ⟨y, hy⟩
        have h : (⟨x * y, mul_mem hx hy⟩ : R k) -
            algebraMap k (R k) (eval00 k ⟨x * y, mul_mem hx hy⟩) =
            (rx - algebraMap k (R k) (eval00 k rx)) * ry +
            algebraMap k (R k) (eval00 k rx) * (ry - algebraMap k (R k) (eval00 k ry)) := by
          have hmul : (⟨x * y, mul_mem hx hy⟩ : R k) = rx * ry := rfl
          rw [hmul, (eval00 k).map_mul, (algebraMap k (R k)).map_mul]; ring
        rw [h]
        exact J.add_mem (J.mul_mem_right ry ihx) (J.mul_mem_left _ ihy)
    intro f hf
    have h0 : eval00 k f = 0 := hf
    have h1 := hmem f
    rw [h0, map_zero, sub_zero] at h1
    exact h1
  · rw [Ideal.span_le]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact eval00_ga k
    · exact eval00_gb k
    · exact eval00_gc k
    · exact eval00_gd k

private def eval0t : R k →+* Polynomial k :=
  (MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]).comp (R k).val.toRingHom

private def Q : Ideal (R k) := RingHom.ker (eval0t k)

private instance Q_isPrime : (Q k).IsPrime := RingHom.ker_isPrime (eval0t k)

private lemma Q_le_P : Q k ≤ P k := by
  intro f hf
  change eval00 k f = 0
  have hcomp : ∀ p : MvPolynomial (Fin 2) k,
      MvPolynomial.eval ![0, 0] p = (MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] p).eval 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      fin_cases i <;> simp [hp]
  rw [eval00_apply, hcomp f.1]
  have hf' : MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] f.1 = 0 := hf
  rw [hf', Polynomial.eval_zero]

private lemma x0_pow4_ne_zero : (X 0 : MvPolynomial (Fin 2) k) ^ 4 ≠ 0 := by
  intro h0
  have h2 : MvPolynomial.coeff (Finsupp.single 0 4) ((X 0 : MvPolynomial (Fin 2) k) ^ 4) = 1 := by
    rw [X_pow_eq_monomial, coeff_monomial, if_pos rfl]
  rw [h0, coeff_zero] at h2
  exact zero_ne_one h2

private lemma bot_lt_Q : (⊥ : Ideal (R k)) < Q k := by
  rw [lt_iff_le_and_ne]
  refine ⟨bot_le, fun h => ?_⟩
  have hga : ga k ∈ Q k := by
    change MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] ((X 0 : MvPolynomial (Fin 2) k) ^ 4) = 0
    simp
  rw [← h, Ideal.mem_bot] at hga
  exact x0_pow4_ne_zero k (congrArg Subtype.val hga)

private lemma Q_lt_P : Q k < P k := by
  rw [lt_iff_le_and_ne]
  refine ⟨Q_le_P k, fun h => ?_⟩
  have hgd : gd k ∈ P k := eval00_gd k
  rw [← h] at hgd
  have h1 : (Polynomial.X : Polynomial k) ^ 4 = 0 := by
    change MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] ((X 1 : MvPolynomial (Fin 2) k) ^ 4) = 0 at hgd
    simp at hgd
  exact pow_ne_zero 4 Polynomial.X_ne_zero h1

private lemma two_le_ringKrullDim_loc {B : Type} [CommRing B] [Algebra (R k) B]
    [IsLocalization.AtPrime B (P k)] : (2 : WithBot ℕ∞) ≤ ringKrullDim B := by
  let e := IsLocalization.orderIsoOfPrime (P k).primeCompl B
  let q0 : {I : Ideal (R k) // I.IsPrime ∧ Disjoint ((P k).primeCompl : Set (R k)) I} :=
    ⟨⊥, Ideal.bot_prime, by
      rw [Set.disjoint_left]; intro x hx hx0
      change x ∈ (⊥ : Ideal (R k)) at hx0
      rw [Ideal.mem_bot] at hx0; subst hx0
      exact hx (P k).zero_mem⟩
  let q1 : {I : Ideal (R k) // I.IsPrime ∧ Disjoint ((P k).primeCompl : Set (R k)) I} :=
    ⟨Q k, Q_isPrime k, by
      rw [Set.disjoint_left]; intro x hx hxQ
      exact hx (Q_le_P k hxQ)⟩
  let q2 : {I : Ideal (R k) // I.IsPrime ∧ Disjoint ((P k).primeCompl : Set (R k)) I} :=
    ⟨P k, P_isPrime k, by
      rw [Set.disjoint_left]; intro x hx hxP
      exact hx hxP⟩
  let p0 : PrimeSpectrum B := ⟨(e.symm q0).1, (e.symm q0).2⟩
  let p1 : PrimeSpectrum B := ⟨(e.symm q1).1, (e.symm q1).2⟩
  let p2 : PrimeSpectrum B := ⟨(e.symm q2).1, (e.symm q2).2⟩
  have h01 : p0 < p1 := e.symm.strictMono (show q0 < q1 from bot_lt_Q k)
  have h12 : p1 < p2 := e.symm.strictMono (show q1 < q2 from Q_lt_P k)
  let L : LTSeries (PrimeSpectrum B) := {
    length := 2
    toFun := ![p0, p1, p2]
    step := fun i => by
      fin_cases i
      · exact h01
      · exact h12
  }
  change (2 : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum B)
  simpa [L] using (le_iSup (fun s : LTSeries (PrimeSpectrum B) => (s.length : WithBot ℕ∞)) L)

private lemma not_cm_loc {B : Type} [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra (R k) B]
    [IsLocalization.AtPrime B (P k)] (hloc : IsCohenMacaulayLocalRing B) : False := by
  let fR : R k →+* B := algebraMap (R k) B
  let a : B := fR (ga k)
  let b : B := fR (gb k)
  let c : B := fR (gc k)
  let d : B := fR (gd k)
  let u : B := b ^ 2
  have hinj : Function.Injective fR :=
    IsLocalization.injective B (Ideal.primeCompl_le_nonZeroDivisors (P k))
  have ha_ne : a ≠ 0 := by
    intro h
    have h0 : ga k = 0 := hinj (by simpa [a] using h)
    exact x0_pow4_ne_zero k (congrArg Subtype.val h0)
  have ha_mem : a ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (P k) B]
    exact Ideal.mem_map_of_mem fR (eval00_ga k)
  have hmul : ∀ x ∈ IsLocalRing.maximalIdeal B, x * u ∈ Ideal.span ({a} : Set B) := by
    let K : Ideal B := {
      carrier := {x : B | x * u ∈ Ideal.span ({a} : Set B)}
      add_mem' := fun {x y} hx hy => by
        change (x + y) * u ∈ Ideal.span ({a} : Set B)
        rw [add_mul]
        exact Ideal.add_mem _ hx hy
      zero_mem' := by
        change (0 : B) * u ∈ Ideal.span ({a} : Set B)
        rw [zero_mul]
        exact Ideal.zero_mem _
      smul_mem' := fun r {x} hx => by
        change (r * x) * u ∈ Ideal.span ({a} : Set B)
        rw [mul_assoc]
        exact Ideal.mul_mem_left _ r hx
    }
    have hle : IsLocalRing.maximalIdeal B ≤ K := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (P k) B]
      rw [Ideal.map_le_iff_le_comap, P_eq_span k, Ideal.span_le]
      intro y hy
      change fR y * u ∈ Ideal.span ({a} : Set B)
      rw [Ideal.mem_span_singleton]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨u, rfl⟩
      · refine ⟨a * c, ?_⟩
        change fR (gb k) * (fR (gb k)) ^ 2 = fR (ga k) * (fR (ga k) * fR (gc k))
        rw [← fR.map_pow, ← fR.map_mul, ← fR.map_mul, ← fR.map_mul]
        congr 1; apply Subtype.ext; change ((X 0 : MvPolynomial (Fin 2) k) ^ 3 * X 1) *
          ((X 0) ^ 3 * X 1) ^ 2 = (X 0) ^ 4 * ((X 0) ^ 4 * (X 0 * (X 1) ^ 3)); ring
      · refine ⟨b * d, ?_⟩
        change fR (gc k) * (fR (gb k)) ^ 2 = fR (ga k) * (fR (gb k) * fR (gd k))
        rw [← fR.map_pow, ← fR.map_mul, ← fR.map_mul, ← fR.map_mul]
        congr 1; apply Subtype.ext; change (X 0 * (X 1 : MvPolynomial (Fin 2) k) ^ 3) *
          ((X 0) ^ 3 * X 1) ^ 2 = (X 0) ^ 4 * (((X 0) ^ 3 * X 1) * (X 1) ^ 4); ring
      · refine ⟨c ^ 2, ?_⟩
        change fR (gd k) * (fR (gb k)) ^ 2 = fR (ga k) * (fR (gc k)) ^ 2
        rw [← fR.map_pow, ← fR.map_pow, ← fR.map_mul, ← fR.map_mul]
        congr 1; apply Subtype.ext; change ((X 1 : MvPolynomial (Fin 2) k) ^ 4) *
          ((X 0) ^ 3 * X 1) ^ 2 = (X 0) ^ 4 * (X 0 * (X 1) ^ 3) ^ 2; ring
    exact fun x hx => hle hx
  have hu_not : u ∉ Ideal.span ({a} : Set B) := by
    rw [Ideal.mem_span_singleton]
    rintro ⟨z, hz⟩
    obtain ⟨f, g, rfl⟩ := IsLocalization.mk'_surjective (P k).primeCompl z
    have h1 : fR g.1 * u = fR g.1 * (a * IsLocalization.mk' B f g) :=
      congrArg (fR g.1 * ·) hz
    have h2 : fR g.1 * (a * IsLocalization.mk' B f g) = a * fR f := by
      rw [mul_left_comm, IsLocalization.mk'_spec']
    rw [h2] at h1
    have h3 : fR (g.1 * gb k ^ 2) = fR (ga k * f) := by
      rw [fR.map_mul, fR.map_pow, fR.map_mul]; exact h1
    have h4 : g.1 * gb k ^ 2 = ga k * f := hinj h3
    have h5 : g.1.1 * ((X 0 : MvPolynomial (Fin 2) k) ^ 3 * X 1) ^ 2 = (X 0) ^ 4 * f.1 :=
      congrArg Subtype.val h4
    have h6 : (X 0 : MvPolynomial (Fin 2) k) ^ 4 * (g.1.1 * ((X 0) ^ 2 * (X 1) ^ 2)) =
        (X 0) ^ 4 * f.1 := by
      linear_combination h5
    have h7 : g.1.1 * ((X 0 : MvPolynomial (Fin 2) k) ^ 2 * (X 1) ^ 2) = f.1 :=
      mul_left_cancel₀ (x0_pow4_ne_zero k) h6
    have h8 : MvPolynomial.coeff (Finsupp.single 0 2 + Finsupp.single 1 2)
        (g.1.1 * ((X 0 : MvPolynomial (Fin 2) k) ^ 2 * (X 1) ^ 2)) =
        MvPolynomial.coeff 0 g.1.1 := by
      have hm22 : (X 0 : MvPolynomial (Fin 2) k) ^ 2 * (X 1) ^ 2 =
          monomial (Finsupp.single 0 2 + Finsupp.single 1 2) (1 : k) := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
      rw [hm22, coeff_mul]
      rw [Finset.sum_eq_single (0, Finsupp.single 0 2 + Finsupp.single 1 2)]
      · simp
      · rintro ⟨e₁, e₂⟩ hmem hne
        rw [Finset.mem_antidiagonal] at hmem
        have he2 : e₂ ≠ Finsupp.single 0 2 + Finsupp.single 1 2 := by
          intro h
          apply hne
          exact Prod.ext (add_right_cancel (by rw [hmem, h, zero_add])) h
        simp [coeff_monomial, he2.symm]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_antidiagonal, zero_add]
    have h9 : MvPolynomial.coeff 0 g.1.1 = 0 := by
      rw [← h8, h7]
      exact coeff_22_eq_zero k f
    have hgP : g.1 ∈ P k := by
      change eval00 k g.1 = 0
      rw [eval00_eq_coeff_zero, h9]
    exact g.2 hgP
  exact not_cm_of_dim_and_witness hloc (two_le_ringKrullDim_loc k) a u ha_ne ha_mem hmul hu_not

end

end FATE64

/--
Prove that the homogeneous coordinate ring of a smooth rational quartic in three-space
\[
R=k[s^4, s^3t, st^3, t^4] \subset k[s,t]
\]
is not Cohen-Macaulay.
-/
theorem homogeneous_coordinate_ring_not_isCohenMacaulayRing (k : Type) [Field k] :
    ¬ IsCohenMacaulayRing (Algebra.adjoin k ({(X 0) ^ 4, (X 0) ^ 3 * X 1,
      X 0 * (X 1) ^ 3, (X 1) ^ 4} : Set (MvPolynomial (Fin 2) k))) := by
  intro hCM
  have hloc := hCM.CM_localize (FATE64.P k) (FATE64.P_isPrime k)
  exact FATE64.not_cm_loc k hloc
