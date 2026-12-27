import Mathlib

/--
Definition of a Euclidean norm taking value in \(\mathbb{N}\).
-/
class EuclideanNormNat (R : Type) [CommRing R] extends Nontrivial R where
  quotient : R → R → R
  quotient_zero : ∀ a, quotient a 0 = 0
  remainder : R → R → R
  quotient_mul_add_remainder_eq : ∀ a b, b * quotient a b + remainder a b = a
  norm : R → ℕ
  remainder_lt : ∀ (a) {b}, b ≠ 0 → norm (remainder a b) < norm b
  mul_left_not_lt : ∀ (a) {b}, b ≠ 0 → ¬ norm (a * b) < norm a

namespace FateX85

/-! ## Section 1: Motzkin criterion for `ℕ`-valued Euclidean norms -/

section Motzkin

variable {R : Type} [CommRing R]

/-- The Motzkin derived chain `M_0 = {0}`, `M_{n+1} = M_n ∪ {b | ∀ a, ∃ r ∈ M_n, b ∣ a - r}`. -/
def Motzkin : ℕ → Set R
  | 0 => {0}
  | n + 1 => Motzkin n ∪ {b : R | ∀ a : R, ∃ r ∈ Motzkin n, b ∣ a - r}

lemma motzkin_mono {m n : ℕ} (h : m ≤ n) : Motzkin (R := R) m ⊆ Motzkin n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

lemma zero_mem_motzkin (n : ℕ) : (0 : R) ∈ Motzkin n :=
  motzkin_mono (Nat.zero_le n) rfl

lemma mem_motzkin_of_euclideanNormNat (h : EuclideanNormNat R) (b : R) :
    b ∈ Motzkin (h.norm b + 1) := by
  classical
  have aux : ∀ k : ℕ, ∀ x : R, h.norm x ≤ k → x ∈ Motzkin (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact zero_mem_motzkin 1
      · exfalso
        have hlt := h.remainder_lt 0 hx0
        omega
    | succ k ih =>
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact zero_mem_motzkin (k + 2)
      · right
        intro a
        refine ⟨h.remainder a x, ih (h.remainder a x) ?_, ⟨h.quotient a x, ?_⟩⟩
        · have hlt := h.remainder_lt a hx0
          omega
        · have hq := h.quotient_mul_add_remainder_eq a x
          linear_combination -hq
  exact aux (h.norm b) b le_rfl

lemma motzkin_associated {n : ℕ} {x y : R} (hxy : Associated x y) (hx : x ∈ Motzkin n) :
    y ∈ Motzkin n := by
  induction n with
  | zero =>
    have hx0 : x = 0 := hx
    subst hx0
    exact (associated_zero_iff_eq_zero y).mp hxy.symm
  | succ n ih =>
    rcases hx with h1 | h2
    · exact Or.inl (ih h1)
    · right
      intro a
      rcases h2 a with ⟨r, hr, hdvd⟩
      exact ⟨r, hr, hxy.dvd_iff_dvd_left.mp hdvd⟩

lemma isUnit_of_mem_motzkin_one {x : R} (hx0 : x ≠ 0) (hx : x ∈ Motzkin 1) : IsUnit x := by
  rcases hx with h0 | h1
  · exact (hx0 h0).elim
  · rcases h1 1 with ⟨r, hr, hdvd⟩
    have hr0 : r = 0 := hr
    subst hr0
    rw [sub_zero] at hdvd
    exact isUnit_of_dvd_one hdvd

end Motzkin

/-! ## Section 2: Variable tower and polynomial ring `RInf` -/

open MvPolynomial

/-- Cumulative variable sets `VUp j` (layers `0 .. j`), structurally recursive on `j : ℕ`. -/
def VUp : ℕ → Type
  | 0 => Unit
  | j + 1 => VUp j ⊕ (Unit ⊕ (MvPolynomial (VUp j) ℚ × MvPolynomial (VUp j) ℚ))

/-- Layer `j` of indeterminates (non-recursive once `VUp` is defined, so definitionally reducible!). -/
def VarLayer : ℕ → Type
  | 0 => Unit
  | j + 1 => Unit ⊕ (MvPolynomial (VUp j) ℚ × MvPolynomial (VUp j) ℚ)

abbrev V := Σ j : ℕ, VarLayer j
noncomputable instance : DecidableEq V := Classical.decEq V
noncomputable instance {σ : Type} : NormalizationMonoid (MvPolynomial σ ℚ) :=
  UniqueFactorizationMonoid.normalizationMonoid
abbrev RInf := MvPolynomial V ℚ
abbrev RStage (j : ℕ) := MvPolynomial (VUp j) ℚ

def embUp : ∀ j : ℕ, VUp j → V
  | 0, u => ⟨0, u⟩
  | j + 1, Sum.inl v => embUp j v
  | j + 1, Sum.inr w => ⟨j + 1, w⟩

lemma embUp_fst_le : ∀ (j : ℕ) (v : VUp j), (embUp j v).1 ≤ j
  | 0, _ => le_rfl
  | j + 1, Sum.inl v => Nat.le_succ_of_le (embUp_fst_le j v)
  | _ + 1, Sum.inr _ => le_rfl

lemma embUp_injective : ∀ j : ℕ, Function.Injective (embUp j)
  | 0 => fun () () _ => rfl
  | j + 1 => by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact congr_arg Sum.inl (embUp_injective j h)
    · exfalso; have hle := embUp_fst_le j x; have h1 := congr_arg Sigma.fst h; dsimp [embUp] at h1; omega
    · exfalso; have hle := embUp_fst_le j y; have h1 := congr_arg Sigma.fst h; dsimp [embUp] at h1; omega
    · exact congr_arg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

noncomputable def embR (j : ℕ) : RStage j →ₐ[ℚ] RInf :=
  MvPolynomial.rename (embUp j)

lemma embR_injective (j : ℕ) : Function.Injective (embR j) :=
  MvPolynomial.rename_injective (embUp j) (embUp_injective j)

lemma embUp_surj_of_fst_le : ∀ (j : ℕ) (v : V), v.1 ≤ j → ∃ w : VUp j, embUp j w = v
  | 0, ⟨0, u⟩, _ => ⟨u, rfl⟩
  | 0, ⟨k + 1, _⟩, h => absurd h (Nat.not_succ_le_zero k)
  | j + 1, ⟨i, u⟩, h => by
    dsimp only at h
    by_cases hi : i = j + 1
    · subst hi; exact ⟨Sum.inr u, rfl⟩
    · rcases embUp_surj_of_fst_le j ⟨i, u⟩ (show i ≤ j by omega) with ⟨w, hw⟩
      exact ⟨Sum.inl w, hw⟩

def varT : V := ⟨0, ()⟩
def varY (j : ℕ) : V := ⟨j + 1, Sum.inl ()⟩
def varQ (j : ℕ) (a b : RStage j) : V := ⟨j + 1, Sum.inr (a, b)⟩

lemma varQ_injective (j : ℕ) : Function.Injective (fun ab : RStage j × RStage j => varQ j ab.1 ab.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h2 : (Sum.inr (a₁, b₁) : VarLayer (j + 1)) = Sum.inr (a₂, b₂) :=
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact Sum.inr.inj h2

noncomputable def maxStage (p : RInf) : ℕ :=
  p.vars.sup Sigma.fst

lemma stage_le_maxStage {p : RInf} {v : V} (hv : v ∈ p.vars) : v.1 ≤ maxStage p :=
  Finset.le_sup (f := Sigma.fst) hv

lemma maxStage_le_iff {p : RInf} {s : ℕ} : maxStage p ≤ s ↔ ∀ v ∈ p.vars, v.1 ≤ s :=
  Finset.sup_le_iff

lemma maxStage_embR_le (j : ℕ) (a : RStage j) : maxStage (embR j a) ≤ j := by
  rw [maxStage_le_iff]
  intro v hv
  have hsub := MvPolynomial.vars_rename (embUp j) a hv
  rcases Finset.mem_image.mp hsub with ⟨w, _, rfl⟩
  exact embUp_fst_le j w

/-- Splitting off a single variable `v : V` from `RInf` as a univariate polynomial ring. -/
noncomputable def splitVar (v : V) :
    RInf ≃ₐ[ℚ] Polynomial (MvPolynomial {w : V // w ≠ v} ℚ) :=
  (MvPolynomial.renameEquiv ℚ (Equiv.optionSubtypeNe v).symm).trans
    (MvPolynomial.optionEquivLeft ℚ {w : V // w ≠ v})

lemma splitVar_X_self (v : V) : splitVar v (X v) = Polynomial.X := by
  simp only [splitVar, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  have h0 : (Equiv.optionSubtypeNe v).symm v = none := by
    apply (Equiv.optionSubtypeNe v).injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h0, optionEquivLeft_X_none]

lemma splitVar_X_ne {v w : V} (h : w ≠ v) :
    splitVar v (X w) = Polynomial.C (X ⟨w, h⟩) := by
  simp only [splitVar, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  have h1 : (Equiv.optionSubtypeNe v).symm w = some ⟨w, h⟩ := by
    apply (Equiv.optionSubtypeNe v).injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h1, optionEquivLeft_X_some]

lemma splitVar_C (v : V) (c : ℚ) : splitVar v (C c) = Polynomial.C (C c) := by
  simp [splitVar]

lemma exists_splitVar_eq_C_of_not_mem_vars {v : V} {p : RInf} (hv : v ∉ p.vars) :
    ∃ q : MvPolynomial {w : V // w ≠ v} ℚ, splitVar v p = Polynomial.C q := by
  classical
  have hmem : splitVar v p ∈ (Polynomial.C : MvPolynomial {w : V // w ≠ v} ℚ →+*
      Polynomial (MvPolynomial {w : V // w ≠ v} ℚ)).range := by
    rw [p.as_sum, map_sum]
    refine Subring.sum_mem _ fun m hm => ?_
    rw [monomial_eq, map_mul, splitVar_C, Finsupp.prod, map_prod]
    refine Subring.mul_mem _ ⟨C (p.coeff m), rfl⟩ ?_
    refine Subring.prod_mem _ fun w hw => ?_
    rw [map_pow]
    have hwv : w ≠ v := by
      rintro rfl
      exact hv ((MvPolynomial.mem_vars w).mpr ⟨m, hm, hw⟩)
    have hXw : splitVar v (X w) ∈ (Polynomial.C : MvPolynomial {w : V // w ≠ v} ℚ →+*
        Polynomial (MvPolynomial {w : V // w ≠ v} ℚ)).range :=
      ⟨X ⟨w, hwv⟩, (splitVar_X_ne hwv).symm⟩
    exact Subring.pow_mem _ hXw _
  rcases hmem with ⟨q, hq⟩
  exact ⟨q, hq.symm⟩

lemma not_mem_vars_of_splitVar_eq_C {v : V} {p : RInf} {q : MvPolynomial {w : V // w ≠ v} ℚ}
    (hp : splitVar v p = Polynomial.C q) : v ∉ p.vars := by
  classical
  have hren : ∀ r : MvPolynomial {w : V // w ≠ v} ℚ,
      splitVar v (MvPolynomial.rename Subtype.val r) = Polynomial.C r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | h_C c => rw [rename_C, splitVar_C]
    | h_add r₁ r₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | h_X r₁ w h₁ =>
      rw [map_mul, map_mul, map_mul, rename_X, splitVar_X_ne w.2, h₁]
  have hpeq : p = MvPolynomial.rename Subtype.val q :=
    (splitVar v).injective (hp.trans (hren q).symm)
  rw [hpeq]
  intro hv
  have hsub := MvPolynomial.vars_rename (Subtype.val : {w : V // w ≠ v} → V) q hv
  rcases Finset.mem_image.mp hsub with ⟨w, _, hw⟩
  exact w.2 hw

lemma mem_vars_iff_natDegree_splitVar_pos {v : V} {p : RInf} :
    v ∈ p.vars ↔ 0 < (splitVar v p).natDegree := by
  constructor
  · intro hv
    by_contra h0
    have hdeg0 : (splitVar v p).natDegree = 0 := Nat.eq_zero_of_not_pos h0
    exact not_mem_vars_of_splitVar_eq_C (Polynomial.eq_C_of_natDegree_eq_zero hdeg0) hv
  · intro hpos
    by_contra hv
    rcases exists_splitVar_eq_C_of_not_mem_vars hv with ⟨q, hq⟩
    rw [hq, Polynomial.natDegree_C] at hpos
    exact lt_irrefl 0 hpos

lemma vars_subset_vars_mul_left {p q : RInf} (hp : p ≠ 0) (hq : q ≠ 0) :
    p.vars ⊆ (p * q).vars := by
  intro v hv
  rw [mem_vars_iff_natDegree_splitVar_pos] at hv ⊢
  rw [map_mul, Polynomial.natDegree_mul
    (fun h => hp ((splitVar v).injective (by rw [h, map_zero])))
    (fun h => hq ((splitVar v).injective (by rw [h, map_zero])))]
  omega

lemma vars_subset_of_dvd {p q : RInf} (hdvd : p ∣ q) (hq : q ≠ 0) : p.vars ⊆ q.vars := by
  rcases hdvd with ⟨r, rfl⟩
  exact vars_subset_vars_mul_left (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)

lemma vars_eq_of_associated {p q : RInf} (h : Associated p q) : p.vars = q.vars := by
  by_cases hp : p = 0
  · subst hp
    have hq : q = 0 := (associated_zero_iff_eq_zero q).mp h.symm
    subst hq; rfl
  · have hq : q ≠ 0 := fun h0 => hp ((associated_zero_iff_eq_zero p).mp (h0 ▸ h))
    exact Finset.Subset.antisymm (vars_subset_of_dvd h.dvd hq) (vars_subset_of_dvd h.symm.dvd hp)

lemma maxStage_le_of_dvd {p q : RInf} (hdvd : p ∣ q) (hq : q ≠ 0) :
    maxStage p ≤ maxStage q :=
  Finset.sup_mono (vars_subset_of_dvd hdvd hq)

lemma maxStage_eq_of_associated {p q : RInf} (h : Associated p q) :
    maxStage p = maxStage q := by
  simp only [maxStage, vars_eq_of_associated h]

lemma maxStage_mul_le (p q : RInf) : maxStage (p * q) ≤ max (maxStage p) (maxStage q) := by
  rw [maxStage_le_iff]
  intro v hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul p q hv) with h | h
  · exact le_trans (stage_le_maxStage h) (le_max_left _ _)
  · exact le_trans (stage_le_maxStage h) (le_max_right _ _)

lemma maxStage_prod_le (M : Multiset RInf) (s : ℕ) (h : ∀ p ∈ M, maxStage p ≤ s) :
    maxStage M.prod ≤ s := by
  induction M using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, maxStage_le_iff]
    intro v hv; simp at hv
  | cons a M ih =>
    rw [Multiset.prod_cons]
    refine le_trans (maxStage_mul_le a M.prod) (max_le (h a (Multiset.mem_cons_self _ _)) ?_)
    exact ih fun p hp => h p (Multiset.mem_cons_of_mem hp)

/-- Every `p : RInf` with `maxStage p ≤ j` lies in the image of `embR j`. -/
lemma exists_embR_of_maxStage_le {p : RInf} {j : ℕ} (hp : maxStage p ≤ j) :
    ∃ a : RStage j, embR j a = p := by
  classical
  have hvars : ∀ v ∈ p.vars, v.1 ≤ j := fun v hv => le_trans (stage_le_maxStage hv) hp
  have hmem : p ∈ (embR j).range := by
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun m hm => ?_
    rw [monomial_eq]
    refine Subalgebra.mul_mem _ ⟨C (p.coeff m), by simp [embR]⟩ ?_
    rw [Finsupp.prod]
    refine Subalgebra.prod_mem _ fun v hv => ?_
    rcases embUp_surj_of_fst_le j v (hvars v ((MvPolynomial.mem_vars v).mpr ⟨m, hm, hv⟩)) with ⟨w, hw⟩
    have hXv : (X v : RInf) ∈ (embR j).range := ⟨X w, by simp [embR, hw]⟩
    exact Subalgebra.pow_mem _ hXv _
  exact hmem

private lemma natDegree_C_sub_C_mul_X {S : Type*} [CommRing S] {a b : S} (hb : b ≠ 0) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree = 1 := by
  apply le_antisymm
  · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · simp
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (by decide : (1 : ℕ) ≠ 0),
      Polynomial.coeff_C_mul_X, if_pos rfl, zero_sub]
    exact neg_ne_zero.mpr hb

/-- The special polynomial `a - b * X (varQ j a b)` in `RInf`. -/
noncomputable def specialPoly (j : ℕ) (a b : RStage j) : RInf :=
  embR j a - embR j b * X (varQ j a b)

lemma varQ_mem_vars_specialPoly {j : ℕ} {a b : RStage j} (hb : b ≠ 0) :
    varQ j a b ∈ (specialPoly j a b).vars := by
  let v := varQ j a b
  rw [mem_vars_iff_natDegree_splitVar_pos]
  have ha_not : v ∉ (embR j a).vars := fun h => by
    have := le_trans (stage_le_maxStage h) (maxStage_embR_le j a)
    dsimp [v, varQ] at this; omega
  have hb_not : v ∉ (embR j b).vars := fun h => by
    have := le_trans (stage_le_maxStage h) (maxStage_embR_le j b)
    dsimp [v, varQ] at this; omega
  rcases exists_splitVar_eq_C_of_not_mem_vars ha_not with ⟨qa, hqa⟩
  rcases exists_splitVar_eq_C_of_not_mem_vars hb_not with ⟨qb, hqb⟩
  have hqb_ne : qb ≠ 0 := by
    intro h0
    apply hb
    apply embR_injective j
    apply (splitVar v).injective
    rw [hqb, h0, map_zero, map_zero, map_zero]
  have hsp : splitVar v (specialPoly j a b) = Polynomial.C qa - Polynomial.C qb * Polynomial.X := by
    rw [specialPoly, map_sub, map_mul, hqa, hqb, splitVar_X_self]
  rw [hsp, natDegree_C_sub_C_mul_X hqb_ne]
  omega

lemma vars_specialPoly_subset {j : ℕ} (a b : RStage j) :
    ∀ v ∈ (specialPoly j a b).vars, v = varQ j a b ∨ v.1 ≤ j := by
  intro v hv
  rw [specialPoly] at hv
  have h1 : v ∈ (embR j a).vars ∪ (embR j b * X (varQ j a b)).vars := by
    rw [sub_eq_add_neg] at hv
    have h2 := MvPolynomial.vars_add_subset (embR j a) (-(embR j b * X (varQ j a b))) hv
    rwa [MvPolynomial.vars_neg] at h2
  rcases Finset.mem_union.mp h1 with ha | hbx
  · right; exact le_trans (stage_le_maxStage ha) (maxStage_embR_le j a)
  · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hbx) with hb | hx
    · right; exact le_trans (stage_le_maxStage hb) (maxStage_embR_le j b)
    · left; rw [MvPolynomial.vars_X, Finset.mem_singleton] at hx; exact hx

lemma maxStage_specialPoly {j : ℕ} {a b : RStage j} (hb : b ≠ 0) :
    maxStage (specialPoly j a b) = j + 1 := by
  apply le_antisymm
  · rw [maxStage_le_iff]
    intro v hv
    rcases vars_specialPoly_subset a b v hv with rfl | hle
    · rfl
    · omega
  · exact stage_le_maxStage (varQ_mem_vars_specialPoly hb)

lemma specialPoly_eq_of_associated {j : ℕ} {a₁ b₁ a₂ b₂ : RStage j}
    (hb₁ : b₁ ≠ 0)
    (hass : Associated (specialPoly j a₁ b₁) (specialPoly j a₂ b₂)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hmem : varQ j a₁ b₁ ∈ (specialPoly j a₂ b₂).vars := by
    rw [← vars_eq_of_associated hass]
    exact varQ_mem_vars_specialPoly hb₁
  rcases vars_specialPoly_subset a₂ b₂ _ hmem with heq | hle
  · have hpair : (a₁, b₁) = (a₂, b₂) := @varQ_injective j (a₁, b₁) (a₂, b₂) heq
    exact ⟨congr_arg Prod.fst hpair, congr_arg Prod.snd hpair⟩
  · dsimp [varQ] at hle; omega

lemma irreducible_specialPoly_of_coprime {j : ℕ} {a b : RStage j} (hb : b ≠ 0)
    (hcop : ∀ π : RInf, Irreducible π → π ∣ embR j a → ¬ π ∣ embR j b) :
    Irreducible (specialPoly j a b) := by
  let v := varQ j a b
  have ha_not : v ∉ (embR j a).vars := fun h => by
    have := le_trans (stage_le_maxStage h) (maxStage_embR_le j a)
    dsimp [v, varQ] at this; omega
  have hb_not : v ∉ (embR j b).vars := fun h => by
    have := le_trans (stage_le_maxStage h) (maxStage_embR_le j b)
    dsimp [v, varQ] at this; omega
  rcases exists_splitVar_eq_C_of_not_mem_vars ha_not with ⟨qa, hqa⟩
  rcases exists_splitVar_eq_C_of_not_mem_vars hb_not with ⟨qb, hqb⟩
  have hqb_ne : qb ≠ 0 := by
    intro h0; apply hb; apply embR_injective j; apply (splitVar v).injective
    rw [hqb, h0, map_zero, map_zero, map_zero]
  have hsp : splitVar v (specialPoly j a b) = Polynomial.C qa - Polynomial.C qb * Polynomial.X := by
    rw [specialPoly, map_sub, map_mul, hqa, hqb, splitVar_X_self]
  have hdeg : (splitVar v (specialPoly j a b)).natDegree = 1 := by
    rw [hsp, natDegree_C_sub_C_mul_X hqb_ne]
  have hsp_ne : splitVar v (specialPoly j a b) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  constructor
  · intro hu
    have hu' : IsUnit (splitVar v (specialPoly j a b)) := hu.map (splitVar v).toRingHom
    have hdeg0 : (splitVar v (specialPoly j a b)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu'
    omega
  · intro f g hfg
    have hfg' : splitVar v (specialPoly j a b) = splitVar v f * splitVar v g := by
      rw [hfg, map_mul]
    have hf0 : splitVar v f ≠ 0 := fun h => hsp_ne (by rw [hfg', h, zero_mul])
    have hg0 : splitVar v g ≠ 0 := fun h => hsp_ne (by rw [hfg', h, mul_zero])
    have hsum : (splitVar v f).natDegree + (splitVar v g).natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg', hdeg]
    have hconst_isUnit : ∀ h : RInf, (splitVar v h).natDegree = 0 →
        h ∣ specialPoly j a b → IsUnit h := by
      intro h hhdeg hdvd
      have hhC : splitVar v h = Polynomial.C ((splitVar v h).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hhdeg
      set c₀ := (splitVar v h).coeff 0
      rcases hdvd with ⟨k, hk⟩
      have hk' : splitVar v (specialPoly j a b) = Polynomial.C c₀ * splitVar v k := by
        rw [hk, map_mul, hhC]
      have h0 := congr_arg (fun P => P.coeff 0) hk'
      have h1 := congr_arg (fun P => P.coeff 1) hk'
      dsimp only at h0 h1
      rw [hsp, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X,
        if_neg (by decide : (0 : ℕ) ≠ 1), sub_zero, Polynomial.coeff_C_mul] at h0
      rw [hsp, Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (by decide : (1 : ℕ) ≠ 0),
        Polynomial.coeff_C_mul_X, if_pos rfl, zero_sub, Polynomial.coeff_C_mul] at h1
      have hdvd_a : h ∣ embR j a := by
        refine ⟨(splitVar v).symm (Polynomial.C ((splitVar v k).coeff 0)), ?_⟩
        apply (splitVar v).injective
        rw [map_mul, hhC, AlgEquiv.apply_symm_apply, hqa, ← map_mul, h0]
      have hdvd_b : h ∣ embR j b := by
        refine ⟨(splitVar v).symm (Polynomial.C (-((splitVar v k).coeff 1))), ?_⟩
        apply (splitVar v).injective
        rw [map_mul, hhC, AlgEquiv.apply_symm_apply, hqb, ← map_mul, mul_neg, ← h1, neg_neg]
      by_contra hnu
      have hh0 : h ≠ 0 := by
        intro h0'; subst h0'; rw [zero_dvd_iff] at hdvd_b
        exact hb (embR_injective j (by rw [hdvd_b, map_zero]))
      rcases WfDvdMonoid.exists_irreducible_factor hnu hh0 with ⟨π, hπ_irr, hπ_dvd⟩
      exact hcop π hπ_irr (dvd_trans hπ_dvd hdvd_a) (dvd_trans hπ_dvd hdvd_b)
    by_cases hf : (splitVar v f).natDegree = 0
    · exact Or.inl (hconst_isUnit f hf ⟨g, hfg⟩)
    · have hg : (splitVar v g).natDegree = 0 := by omega
      exact Or.inr (hconst_isUnit g hg ⟨f, mul_comm f g ▸ hfg⟩)

lemma coprime_of_irreducible_specialPoly {j : ℕ} {a b : RStage j} (hb : b ≠ 0)
    (hirr : Irreducible (specialPoly j a b)) :
    ∀ π : RInf, Irreducible π → π ∣ embR j b → ¬ π ∣ embR j a := by
  intro π hπ hb_dvd ha_dvd
  have hsp_dvd : π ∣ specialPoly j a b := dvd_sub ha_dvd (dvd_mul_of_dvd_left hb_dvd _)
  rcases hirr.dvd_iff.mp hsp_dvd with hu | hass
  · exact hπ.not_unit hu
  · have hv_mem : varQ j a b ∈ π.vars := by
      rw [← vars_eq_of_associated hass]
      exact varQ_mem_vars_specialPoly hb
    have hle : (varQ j a b).1 ≤ j := le_trans (stage_le_maxStage hv_mem)
      (le_trans (maxStage_le_of_dvd hb_dvd (fun h => hb (embR_injective j (by rw [h, map_zero]))))
        (maxStage_embR_le j b))
    dsimp [varQ] at hle; omega

/-! ## Section 3: Lexicographic weight `phi : RInf → ℕ × ℕ` and localization `R = Localization U` -/

/-- Lexicographic order on `ℕ × ℕ` (order type `ω²`). -/
abbrev LexLt : ℕ × ℕ → ℕ × ℕ → Prop := Prod.Lex (· < ·) (· < ·)

lemma wellFounded_lexLt : WellFounded LexLt :=
  WellFounded.prod_lex (wellFounded_lt : WellFounded ((· < ·) : ℕ → ℕ → Prop))
    (wellFounded_lt : WellFounded ((· < ·) : ℕ → ℕ → Prop))

/-- Componentwise addition on `ℕ × ℕ`. -/
def padd (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 + y.1, x.2 + y.2)

lemma padd_zero_left (x : ℕ × ℕ) : padd (0, 0) x = x := by
  rcases x with ⟨a, b⟩; simp [padd]

lemma padd_zero_right (x : ℕ × ℕ) : padd x (0, 0) = x := by
  rcases x with ⟨a, b⟩; simp [padd]

lemma padd_comm (x y : ℕ × ℕ) : padd x y = padd y x := by
  rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩; simp [padd, add_comm]

lemma padd_assoc (x y z : ℕ × ℕ) : padd (padd x y) z = padd x (padd y z) := by
  rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩; rcases z with ⟨a₃, b₃⟩; simp [padd, add_assoc]

lemma lexLt_padd_left (g : ℕ × ℕ) {x y : ℕ × ℕ} (h : LexLt x y) :
    LexLt (padd g x) (padd g y) := by
  rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩; rcases g with ⟨g₁, g₂⟩
  cases h with
  | left _ _ hlt => exact Prod.Lex.left _ _ (Nat.add_lt_add_left hlt g₁)
  | right _ hlt => exact Prod.Lex.right _ (Nat.add_lt_add_left hlt g₂)

lemma not_lexLt_padd_self (x y : ℕ × ℕ) : ¬ LexLt (padd x y) x := by
  rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
  intro h
  dsimp only [LexLt, padd] at h
  rw [Prod.lex_def] at h
  rcases h with hlt | ⟨_, hlt⟩ <;> omega

/-- Step-down function on `ℕ × ℕ` for a special prime created at stage `s ≥ 1`. -/
def stepDown (s : ℕ) : ℕ × ℕ → ℕ × ℕ
  | (0, 0) => (0, 0)
  | (0, m + 1) => (0, m)
  | (1, 0) => (0, s)
  | (k + 2, 0) => (k + 1, 0)
  | (k + 1, m + 1) => (k + 1, m)

lemma stepDown_lt (s : ℕ) {w : ℕ × ℕ} (hw : w ≠ (0, 0)) : LexLt (stepDown s w) w := by
  rcases w with ⟨k, m⟩
  match k, m with
  | 0, 0 => exact (hw rfl).elim
  | 0, m + 1 =>
    dsimp only [LexLt, stepDown]
    exact Prod.lex_def.mpr (Or.inr ⟨rfl, Nat.lt_succ_self m⟩)
  | 1, 0 =>
    dsimp only [LexLt, stepDown]
    exact Prod.lex_def.mpr (Or.inl Nat.zero_lt_one)
  | k + 2, 0 =>
    dsimp only [LexLt, stepDown]
    exact Prod.lex_def.mpr (Or.inl (Nat.lt_succ_self (k + 1)))
  | k + 1, m + 1 =>
    cases k with
    | zero =>
      dsimp only [LexLt, stepDown]
      exact Prod.lex_def.mpr (Or.inr ⟨rfl, Nat.lt_succ_self m⟩)
    | succ k =>
      dsimp only [LexLt, stepDown]
      exact Prod.lex_def.mpr (Or.inr ⟨rfl, Nat.lt_succ_self m⟩)

lemma stepDown_eq_zero_iff {s : ℕ} (hs : 1 ≤ s) {w : ℕ × ℕ} (hw : w ≠ (0, 0)) :
    stepDown s w = (0, 0) ↔ w = (0, 1) := by
  rcases w with ⟨k, m⟩
  match k, m with
  | 0, 0 => exact (hw rfl).elim
  | 0, 0 + 1 => simp [stepDown]
  | 0, m + 2 => simp [stepDown]
  | 1, 0 =>
    simp only [stepDown, Prod.mk.injEq, true_and, one_ne_zero, false_and, iff_false]
    omega
  | k + 2, 0 => simp [stepDown]
  | k + 1, m + 1 => simp [stepDown]

/-- Sum of a `(ℕ × ℕ)`-valued weight function over a `Multiset RInf`. -/
def msum (f : RInf → ℕ × ℕ) (M : Multiset RInf) : ℕ × ℕ :=
  ((M.map (fun x => (f x).1)).sum, (M.map (fun x => (f x).2)).sum)

lemma msum_zero (f : RInf → ℕ × ℕ) : msum f 0 = (0, 0) := rfl

lemma msum_singleton (f : RInf → ℕ × ℕ) (a : RInf) : msum f {a} = f a := by
  simp [msum]

lemma msum_add (f : RInf → ℕ × ℕ) (M N : Multiset RInf) :
    msum f (M + N) = padd (msum f M) (msum f N) := by
  simp [msum, padd]

lemma msum_congr {f g : RInf → ℕ × ℕ} {M : Multiset RInf} (h : ∀ x ∈ M, f x = g x) :
    msum f M = msum g M := by
  have h1 : M.map (fun x => (f x).1) = M.map (fun x => (g x).1) :=
    Multiset.map_congr rfl fun x hx => congr_arg Prod.fst (h x hx)
  have h2 : M.map (fun x => (f x).2) = M.map (fun x => (g x).2) :=
    Multiset.map_congr rfl fun x hx => congr_arg Prod.snd (h x hx)
  simp [msum, h1, h2]

lemma le_msum_of_mem {f : RInf → ℕ × ℕ} {M : Multiset RInf} {a : RInf} (ha : a ∈ M) :
    (f a).1 ≤ (msum f M).1 ∧ (f a).2 ≤ (msum f M).2 := by
  rcases Multiset.exists_cons_of_mem ha with ⟨N, rfl⟩
  simp [msum]

open Classical in
/-- Stage-bounded prime weight defined by structural recursion on `s : ℕ`. -/
noncomputable def primeWeightUpTo : ℕ → RInf → ℕ × ℕ
  | 0, _ => (1, 0)
  | j + 1, p =>
      if maxStage p ≤ j then primeWeightUpTo j p
      else
        if h : ∃ ab : RStage j × RStage j,
            ab.2 ≠ 0 ∧
            Associated p (specialPoly j ab.1 ab.2) ∧
            msum (primeWeightUpTo j)
              (UniqueFactorizationMonoid.normalizedFactors (embR j ab.2)) ≠ (0, 0)
        then
          stepDown (j + 1)
            (msum (primeWeightUpTo j)
              (UniqueFactorizationMonoid.normalizedFactors (embR j (Classical.choose h).2)))
        else (1, 0)

/-- The canonical weight on irreducibles of `RInf`. -/
noncomputable def primeWeight (p : RInf) : ℕ × ℕ :=
  primeWeightUpTo (maxStage p) p

/-- The additive weight `phi : RInf → ℕ × ℕ` (evaluated via `normalizedFactors`). -/
noncomputable def phi (x : RInf) : ℕ × ℕ :=
  msum primeWeight (UniqueFactorizationMonoid.normalizedFactors x)

lemma primeWeightUpTo_eq_primeWeight {s : ℕ} {p : RInf} (hs : maxStage p ≤ s) :
    primeWeightUpTo s p = primeWeight p := by
  induction s with
  | zero =>
    have h0 : maxStage p = 0 := Nat.eq_zero_of_le_zero hs
    rw [primeWeight, h0]
  | succ j ih =>
    by_cases hle : maxStage p ≤ j
    · rw [primeWeightUpTo, if_pos hle, ih hle]
    · have heq : maxStage p = j + 1 := by omega
      rw [primeWeight, heq]

lemma msum_primeWeightUpTo_eq_phi {j : ℕ} {x : RInf} (hx : x ≠ 0) (hxs : maxStage x ≤ j) :
    msum (primeWeightUpTo j) (UniqueFactorizationMonoid.normalizedFactors x) = phi x := by
  refine msum_congr fun q hq => primeWeightUpTo_eq_primeWeight ?_
  have hdvd : q ∣ x := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
  exact le_trans (maxStage_le_of_dvd hdvd hx) hxs

lemma primeWeight_eq_of_associated {p q : RInf} (h : Associated p q) :
    primeWeight p = primeWeight q := by
  have hms : maxStage p = maxStage q := maxStage_eq_of_associated h
  rw [primeWeight, primeWeight, hms]
  cases hq_ms : maxStage q with
  | zero => rfl
  | succ j =>
    have hp_nle : ¬ maxStage p ≤ j := by omega
    have hq_nle : ¬ maxStage q ≤ j := by omega
    rw [primeWeightUpTo, if_neg hp_nle, primeWeightUpTo, if_neg hq_nle]
    have hiff :
        (∃ ab : RStage j × RStage j, ab.2 ≠ 0 ∧ Associated p (specialPoly j ab.1 ab.2) ∧
          msum (primeWeightUpTo j) (UniqueFactorizationMonoid.normalizedFactors (embR j ab.2)) ≠ (0, 0)) ↔
        (∃ ab : RStage j × RStage j, ab.2 ≠ 0 ∧ Associated q (specialPoly j ab.1 ab.2) ∧
          msum (primeWeightUpTo j) (UniqueFactorizationMonoid.normalizedFactors (embR j ab.2)) ≠ (0, 0)) := by
      constructor
      · rintro ⟨ab, hb, hass, hne⟩; exact ⟨ab, hb, h.symm.trans hass, hne⟩
      · rintro ⟨ab, hb, hass, hne⟩; exact ⟨ab, hb, h.trans hass, hne⟩
    by_cases hp_ex : ∃ ab : RStage j × RStage j, ab.2 ≠ 0 ∧ Associated p (specialPoly j ab.1 ab.2) ∧
        msum (primeWeightUpTo j) (UniqueFactorizationMonoid.normalizedFactors (embR j ab.2)) ≠ (0, 0)
    · have hq_ex := hiff.mp hp_ex
      rw [dif_pos hp_ex, dif_pos hq_ex]
      have hch1 := Classical.choose_spec hp_ex
      have hch2 := Classical.choose_spec hq_ex
      have heq_sp : Associated (specialPoly j (Classical.choose hp_ex).1 (Classical.choose hp_ex).2)
          (specialPoly j (Classical.choose hq_ex).1 (Classical.choose hq_ex).2) :=
        hch1.2.1.symm.trans (h.trans hch2.2.1)
      have hpair := specialPoly_eq_of_associated hch1.1 heq_sp
      rw [hpair.2]
    · have hq_nex : ¬ ∃ ab : RStage j × RStage j, ab.2 ≠ 0 ∧ Associated q (specialPoly j ab.1 ab.2) ∧
          msum (primeWeightUpTo j) (UniqueFactorizationMonoid.normalizedFactors (embR j ab.2)) ≠ (0, 0) :=
        fun hq' => hp_ex (hiff.mpr hq')
      rw [dif_neg hp_ex, dif_neg hq_nex]

lemma phi_one : phi 1 = (0, 0) := by
  simp [phi, msum]

lemma phi_mul {x y : RInf} (hx : x ≠ 0) (hy : y ≠ 0) :
    phi (x * y) = padd (phi x) (phi y) := by
  rw [phi, UniqueFactorizationMonoid.normalizedFactors_mul hx hy, msum_add]
  rfl

lemma phi_of_isUnit {u : RInf} (hu : IsUnit u) : phi u = (0, 0) := by
  rcases hu.exists_right_inv with ⟨v, huv⟩
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at huv; exact zero_ne_one huv
  have h1 : padd (phi u) (phi v) = (0, 0) := by rw [← phi_mul hu0 hv0, huv, phi_one]
  rcases hpu : phi u with ⟨a, b⟩; rcases hpv : phi v with ⟨c, d⟩
  rw [hpu, hpv, padd, Prod.mk.injEq] at h1
  exact Prod.ext (by omega) (by omega)

lemma phi_irreducible {p : RInf} (hp : Irreducible p) : phi p = primeWeight p := by
  rw [phi, UniqueFactorizationMonoid.normalizedFactors_irreducible hp, msum_singleton]
  exact primeWeight_eq_of_associated (normalize_associated p)

lemma phi_le_of_dvd {x y : RInf} (hdvd : x ∣ y) (hy : y ≠ 0) :
    (phi x).1 ≤ (phi y).1 ∧ (phi x).2 ≤ (phi y).2 := by
  rcases hdvd with ⟨z, rfl⟩
  rw [phi_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  simp [padd]

lemma primeWeight_specialPoly {j : ℕ} {a b : RStage j} (hb : b ≠ 0)
    (hphi : phi (embR j b) ≠ (0, 0)) :
    primeWeight (specialPoly j a b) = stepDown (j + 1) (phi (embR j b)) := by
  have hms : maxStage (specialPoly j a b) = j + 1 := maxStage_specialPoly hb
  have hbnz : embR j b ≠ 0 := fun h => hb (embR_injective j (by rw [h, map_zero]))
  have hmsum : msum (primeWeightUpTo j)
      (UniqueFactorizationMonoid.normalizedFactors (embR j b)) = phi (embR j b) :=
    msum_primeWeightUpTo_eq_phi hbnz (maxStage_embR_le j b)
  rw [primeWeight, hms, primeWeightUpTo, if_neg (by omega)]
  have hex : ∃ ab : RStage j × RStage j, ab.2 ≠ 0 ∧
      Associated (specialPoly j a b) (specialPoly j ab.1 ab.2) ∧
      msum (primeWeightUpTo j) (UniqueFactorizationMonoid.normalizedFactors (embR j ab.2)) ≠ (0, 0) :=
    ⟨(a, b), hb, Associated.refl _, by rw [hmsum]; exact hphi⟩
  rw [dif_pos hex]
  have hch := Classical.choose_spec hex
  have hpair := specialPoly_eq_of_associated hb hch.2.1
  rw [← hpair.2, hmsum]

lemma primeWeight_varT : primeWeight (X varT) = (1, 0) := by
  have hms : maxStage (X varT : RInf) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [maxStage_le_iff]
    intro v hv
    rw [MvPolynomial.vars_X, Finset.mem_singleton] at hv
    subst hv; rfl
  rw [primeWeight, hms]; rfl

lemma primeWeight_ne_one_zero_spec {p : RInf} (hp1 : (primeWeight p).1 = 0) :
    ∃ (j : ℕ) (a b : RStage j),
      maxStage p = j + 1 ∧ b ≠ 0 ∧ Associated p (specialPoly j a b) ∧
      phi (embR j b) ≠ (0, 0) ∧
      primeWeight p = stepDown (j + 1) (phi (embR j b)) := by
  cases hms : maxStage p with
  | zero =>
    rw [primeWeight, hms, primeWeightUpTo] at hp1
    simp at hp1
  | succ j =>
    have hpw : primeWeight p = primeWeightUpTo (j + 1) p := by rw [primeWeight, hms]
    rw [primeWeightUpTo, if_neg (by omega)] at hpw
    by_cases hex : ∃ ab : RStage j × RStage j, ab.2 ≠ 0 ∧ Associated p (specialPoly j ab.1 ab.2) ∧
        msum (primeWeightUpTo j) (UniqueFactorizationMonoid.normalizedFactors (embR j ab.2)) ≠ (0, 0)
    · rcases hex with ⟨⟨a, b⟩, hb0, hass, hne⟩
      have hbnz : embR j b ≠ 0 := fun h => hb0 (embR_injective j (by rw [h, map_zero]))
      have hmsum : msum (primeWeightUpTo j)
          (UniqueFactorizationMonoid.normalizedFactors (embR j b)) = phi (embR j b) :=
        msum_primeWeightUpTo_eq_phi hbnz (maxStage_embR_le j b)
      refine ⟨j, a, b, rfl, hb0, hass, ?_, ?_⟩
      · rw [← hmsum]; exact hne
      · rw [primeWeight_eq_of_associated hass, primeWeight_specialPoly hb0 (hmsum ▸ hne)]
    · rw [dif_neg hex] at hpw
      rw [hpw] at hp1
      simp at hp1

/-- Multiplicative submonoid `U = {u ∈ RInf | u ≠ 0 ∧ phi u = (0, 0)}`. -/
noncomputable def U : Submonoid RInf where
  carrier := {u : RInf | u ≠ 0 ∧ phi u = (0, 0)}
  one_mem' := ⟨one_ne_zero, phi_one⟩
  mul_mem' := fun hu hv =>
    ⟨mul_ne_zero hu.1 hv.1, by rw [phi_mul hu.1 hv.1, hu.2, hv.2]; rfl⟩

lemma U_le_nonZeroDivisors : U ≤ nonZeroDivisors RInf := by
  intro u hu
  exact mem_nonZeroDivisors_of_ne_zero hu.1

/-- Our transfinite Euclidean domain `R = U⁻¹ RInf`. -/
abbrev R := Localization U
noncomputable instance : DecidableEq R := Classical.decEq R

lemma algebraMap_R_injective : Function.Injective (algebraMap RInf R) :=
  IsLocalization.injective R U_le_nonZeroDivisors

instance : IsDomain R :=
  IsLocalization.isDomain_localization U_le_nonZeroDivisors

/-- Descend `phi` to `R = Localization U`. -/
noncomputable def phiLoc (x : R) : ℕ × ℕ :=
  if x = 0 then (0, 0)
  else phi (Classical.choose (IsLocalization.mk'_surjective U x))

lemma phiLoc_mk' (a : RInf) (u : U) : phiLoc (IsLocalization.mk' R a u) = phi a := by
  by_cases ha : a = 0
  · subst ha
    rw [IsLocalization.mk'_zero, phiLoc, if_pos rfl]
    simp [phi, msum]
  · have hne : IsLocalization.mk' R a u ≠ 0 := by
      intro h0
      have h1 := (IsLocalization.mk'_eq_zero_iff a u).mp h0
      rcases h1 with ⟨c, hc⟩
      exact ha ((mul_eq_zero.mp hc).resolve_left c.2.1)
    rw [phiLoc, if_neg hne]
    set a' := Classical.choose (IsLocalization.mk'_surjective U (IsLocalization.mk' R a u))
    have hspec := Classical.choose_spec (IsLocalization.mk'_surjective U (IsLocalization.mk' R a u))
    rcases hspec with ⟨u', hu'⟩
    have heq : (u : RInf) * a' = (u' : RInf) * a := by
      apply algebraMap_R_injective
      exact IsLocalization.mk'_eq_iff_eq.mp hu'
    have ha'0 : a' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at heq
      exact mul_ne_zero u'.2.1 ha heq.symm
    have hphi_eq := congr_arg phi heq
    rw [phi_mul u.2.1 ha'0, phi_mul u'.2.1 ha, u.2.2, u'.2.2,
      padd_zero_left, padd_zero_left] at hphi_eq
    exact hphi_eq

lemma phiLoc_algebraMap (a : RInf) : phiLoc (algebraMap RInf R a) = phi a := by
  rw [← IsLocalization.mk'_one (M := U) R a, phiLoc_mk']

lemma phiLoc_mul {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    phiLoc (x * y) = padd (phiLoc x) (phiLoc y) := by
  rcases IsLocalization.mk'_surjective U x with ⟨a, u, rfl⟩
  rcases IsLocalization.mk'_surjective U y with ⟨b, v, rfl⟩
  have ha : a ≠ 0 := fun h => hx (by rw [h, IsLocalization.mk'_zero])
  have hb : b ≠ 0 := fun h => hy (by rw [h, IsLocalization.mk'_zero])
  rw [← IsLocalization.mk'_mul, phiLoc_mk', phiLoc_mk', phiLoc_mk', phi_mul ha hb]

lemma phiLoc_one : phiLoc 1 = (0, 0) := by
  rw [← map_one (algebraMap RInf R), phiLoc_algebraMap, phi_one]

lemma phiLoc_eq_zero_of_isUnit {x : R} (hx : IsUnit x) : phiLoc x = (0, 0) := by
  rcases hx.exists_right_inv with ⟨y, hxy⟩
  have hx0 : x ≠ 0 := fun h => by rw [h, zero_mul] at hxy; exact zero_ne_one hxy
  have hy0 : y ≠ 0 := fun h => by rw [h, mul_zero] at hxy; exact zero_ne_one hxy
  have h1 : padd (phiLoc x) (phiLoc y) = (0, 0) := by
    rw [← phiLoc_mul hx0 hy0, hxy, phiLoc_one]
  rcases hpx : phiLoc x with ⟨x₁, x₂⟩
  rcases hpy : phiLoc y with ⟨y₁, y₂⟩
  rw [hpx, hpy, padd, Prod.mk.injEq] at h1
  exact Prod.ext (by omega) (by omega)

/-! ## Section 4: `EuclideanDomain R` instance -/

lemma exists_quot_rem (x y : R) (hy : y ≠ 0) :
    ∃ q r : R, y * q + r = x ∧ (r = 0 ∨ LexLt (phiLoc r) (phiLoc y)) := by
  classical
  letI : NormalizedGCDMonoid RInf := UniqueFactorizationMonoid.toNormalizedGCDMonoid RInf
  rcases IsLocalization.mk'_surjective U x with ⟨a₁, u₁, rfl⟩
  rcases IsLocalization.mk'_surjective U y with ⟨b₁, u₂, rfl⟩
  have hb₁ : b₁ ≠ 0 := fun h => hy (by rw [h, IsLocalization.mk'_zero])
  set A : RInf := a₁ * u₂.1
  set B : RInf := b₁ * u₁.1
  have hB0 : B ≠ 0 := mul_ne_zero hb₁ u₁.2.1
  set g : RInf := gcd A B
  have hg0 : g ≠ 0 := fun h => hB0 (zero_dvd_iff.mp (h ▸ gcd_dvd_right A B))
  rcases gcd_dvd_left A B with ⟨a₀, ha₀⟩
  rcases gcd_dvd_right A B with ⟨b₀, hb₀⟩
  have hb₀0 : b₀ ≠ 0 := fun h => hB0 (by rw [hb₀, h, mul_zero])
  by_cases hphi_b₀ : phi b₀ = (0, 0)
  · -- `b₀ ∈ U`, so `y ∣ x` in `R`
    let b₀U : U := ⟨b₀, hb₀0, hphi_b₀⟩
    refine ⟨IsLocalization.mk' R a₀ b₀U, 0, ?_, Or.inl rfl⟩
    rw [add_zero, ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
    congr 1
    have hcalc : g * (u₁.1 * (b₁ * a₀)) = g * ((u₂.1 * b₀) * a₁) := by
      calc g * (u₁.1 * (b₁ * a₀)) = (g * a₀) * (b₁ * u₁.1) := by ring
        _ = A * B := by rw [← ha₀]
        _ = a₁ * u₂.1 * (g * b₀) := by rw [← hb₀]
        _ = g * ((u₂.1 * b₀) * a₁) := by ring
    exact mul_left_cancel₀ hg0 hcalc
  · -- `phi b₀ ≠ (0, 0)`: divide via the special variable at stage `j + 1`
    have hcop : ∀ π : RInf, Irreducible π → π ∣ a₀ → ¬ π ∣ b₀ := by
      intro π hπ haπ hbπ
      have hgπ : g * π ∣ g := by
        have h1 : g * π ∣ A := by rw [ha₀]; exact mul_dvd_mul_left g haπ
        have h2 : g * π ∣ B := by rw [hb₀]; exact mul_dvd_mul_left g hbπ
        exact dvd_gcd h1 h2
      rcases hgπ with ⟨k, hk⟩
      have h1 : π * k = 1 := mul_left_cancel₀ hg0 (by linear_combination -hk)
      exact hπ.not_unit (isUnit_of_mul_eq_one π k h1)
    set j : ℕ := max (maxStage a₀) (maxStage b₀)
    rcases exists_embR_of_maxStage_le (le_max_left (maxStage a₀) (maxStage b₀) : maxStage a₀ ≤ j) with ⟨as, has⟩
    rcases exists_embR_of_maxStage_le (le_max_right (maxStage a₀) (maxStage b₀) : maxStage b₀ ≤ j) with ⟨bs, hbs⟩
    have hbs0 : bs ≠ 0 := fun h => hb₀0 (by rw [← hbs, h, map_zero])
    have hirr : Irreducible (specialPoly j as bs) :=
      irreducible_specialPoly_of_coprime hbs0 (by rw [has, hbs]; exact hcop)
    set qR : R := algebraMap RInf R (X (varQ j as bs))
    set r₀ : RInf := g * specialPoly j as bs
    set rR : R := IsLocalization.mk' R r₀ (u₁ * u₂)
    refine ⟨qR, rR, ?_, Or.inr ?_⟩
    · have hu_unit : IsUnit (algebraMap RInf R ((u₁ * u₂ : U) : RInf)) :=
        IsLocalization.map_units R (u₁ * u₂)
      apply mul_right_cancel₀ hu_unit.ne_zero
      rw [add_mul, IsLocalization.mk'_spec R r₀ (u₁ * u₂)]
      have h1 : IsLocalization.mk' R b₁ u₂ * qR * algebraMap RInf R ((u₁ * u₂ : U) : RInf) =
          algebraMap RInf R (B * X (varQ j as bs)) := by
        simp only [Submonoid.coe_mul, map_mul, qR]
        calc IsLocalization.mk' R b₁ u₂ * algebraMap RInf R (X (varQ j as bs)) *
              (algebraMap RInf R u₁.1 * algebraMap RInf R u₂.1)
            = (IsLocalization.mk' R b₁ u₂ * algebraMap RInf R u₂.1) *
                (algebraMap RInf R u₁.1 * algebraMap RInf R (X (varQ j as bs))) := by ring
          _ = algebraMap RInf R b₁ * (algebraMap RInf R u₁.1 * algebraMap RInf R (X (varQ j as bs))) := by
              rw [IsLocalization.mk'_spec R b₁ u₂]
          _ = algebraMap RInf R B * algebraMap RInf R (X (varQ j as bs)) := by
              rw [← mul_assoc, ← map_mul]
      have h2 : IsLocalization.mk' R a₁ u₁ * algebraMap RInf R ((u₁ * u₂ : U) : RInf) =
          algebraMap RInf R A := by
        simp only [Submonoid.coe_mul, map_mul]
        calc IsLocalization.mk' R a₁ u₁ * (algebraMap RInf R u₁.1 * algebraMap RInf R u₂.1)
            = (IsLocalization.mk' R a₁ u₁ * algebraMap RInf R u₁.1) * algebraMap RInf R u₂.1 := by ring
          _ = algebraMap RInf R a₁ * algebraMap RInf R u₂.1 := by rw [IsLocalization.mk'_spec R a₁ u₁]
          _ = algebraMap RInf R (a₁ * u₂.1) := by rw [map_mul]
      rw [h1, h2, ← map_add]
      congr 1
      have hsp_eq : r₀ = A - B * X (varQ j as bs) := by
        dsimp only [r₀, specialPoly]
        rw [has, hbs, mul_sub, ← ha₀, ← mul_assoc, ← hb₀]
      rw [hsp_eq]; ring
    · rw [phiLoc_mk', phiLoc_mk']
      have hsp0 : specialPoly j as bs ≠ 0 := hirr.ne_zero
      rw [phi_mul hg0 hsp0, phi_irreducible hirr,
        primeWeight_specialPoly hbs0 (by rw [hbs]; exact hphi_b₀)]
      have hphiB : phi b₁ = padd (phi g) (phi b₀) := by
        have h1 := congr_arg phi hb₀
        rw [phi_mul hb₁ u₁.2.1, u₁.2.2, padd_zero_right, phi_mul hg0 hb₀0] at h1
        exact h1
      rw [hphiB, hbs]
      exact lexLt_padd_left (phi g) (stepDown_lt (j + 1) hphi_b₀)

/-- Well-founded divisibility-decreasing relation on `R`. -/
def euclRel (x y : R) : Prop :=
  y ≠ 0 ∧ (x = 0 ∨ LexLt (phiLoc x) (phiLoc y))

lemma euclRel_wellFounded : WellFounded euclRel := by
  let f : R → Option (ℕ × ℕ) := fun x => if x = 0 then none else some (phiLoc x)
  let rOpt : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Prop
    | none, some _ => True
    | some a, some b => LexLt a b
    | _, none => False
  have hwfOpt : WellFounded rOpt := by
    refine WellFounded.intro fun o => ?_
    cases o with
    | none => exact Acc.intro none fun y hy => by cases y <;> cases hy
    | some p =>
      induction p using wellFounded_lexLt.induction with
      | h p ih =>
        refine Acc.intro (some p) fun y hy => ?_
        cases y with
        | none => exact Acc.intro none fun z hz => by cases z <;> cases hz
        | some q => exact ih q hy
  have hsub : Subrelation euclRel (InvImage rOpt f) := by
    intro x y ⟨hy0, hxy⟩
    dsimp only [InvImage, f]
    rw [if_neg hy0]
    rcases hxy with rfl | hlt
    · rw [if_pos rfl]; trivial
    · by_cases hx0 : x = 0
      · rw [if_pos hx0]; trivial
      · rw [if_neg hx0]; exact hlt
  exact hsub.wf (InvImage.wf f hwfOpt)

noncomputable def euclQuot (x y : R) : R :=
  if h : y = 0 then 0 else Classical.choose (exists_quot_rem x y h)

noncomputable def euclRem (x y : R) : R :=
  x - y * euclQuot x y

noncomputable instance instEuclideanDomainR : EuclideanDomain R where
  quotient := euclQuot
  quotient_zero := fun a => by simp [euclQuot]
  remainder := euclRem
  quotient_mul_add_remainder_eq := fun a b => by simp [euclRem]
  r := euclRel
  r_wellFounded := euclRel_wellFounded
  remainder_lt := fun a b hb => by
    refine ⟨hb, ?_⟩
    have hspec := Classical.choose_spec (exists_quot_rem a b hb)
    rcases hspec with ⟨r, hqr, hcond⟩
    have hreq : euclRem a b = r := by
      rw [euclRem, euclQuot, dif_neg hb]
      linear_combination -hqr
    rw [hreq]
    exact hcond
  mul_left_not_lt := fun a b hb ⟨ha0, hlt⟩ => by
    rcases hlt with hab0 | hlex
    · exact mul_ne_zero ha0 hb hab0
    · rw [phiLoc_mul ha0 hb] at hlex
      exact not_lexLt_padd_self (phiLoc a) (phiLoc b) hlex

/-! ## Section 5: `IsEmpty (EuclideanNormNat R)` via Motzkin lower bound -/

section NoNatNorm

private lemma pow_sub_C_mul_X_coeff_zero {S : Type*} [CommRing S] (a b : S) (r : ℕ) :
    ((Polynomial.C a - Polynomial.C b * Polynomial.X) ^ r).coeff 0 = a ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Polynomial.mul_coeff_zero, ih]
    simp [pow_succ]

private lemma pow_sub_C_mul_X_natDegree_le {S : Type*} [CommRing S] (a b : S) (r : ℕ) :
    ((Polynomial.C a - Polynomial.C b * Polynomial.X) ^ r).natDegree ≤ r := by
  have h1 : (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · simp
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
  calc ((Polynomial.C a - Polynomial.C b * Polynomial.X) ^ r).natDegree
      ≤ r * (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree := Polynomial.natDegree_pow_le
    _ ≤ r * 1 := Nat.mul_le_mul_left r h1
    _ = r := mul_one r

private lemma pow_sub_C_mul_X_coeff_self {S : Type*} [CommRing S] (a b : S) (r : ℕ) :
    ((Polynomial.C a - Polynomial.C b * Polynomial.X) ^ r).coeff r = (-b) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C,
      ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih]
    have hgt : ((Polynomial.C a - Polynomial.C b * Polynomial.X) ^ r).coeff (r + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (pow_sub_C_mul_X_natDegree_le a b r))
    rw [hgt, zero_mul, zero_sub, pow_succ, mul_neg]

private lemma pow_sub_C_mul_X_coeff_one {S : Type*} [CommRing S] (a b : S) (r : ℕ) (hr : 1 ≤ r) :
    ((Polynomial.C a - Polynomial.C b * Polynomial.X) ^ r).coeff 1 =
      -(r : S) * a ^ (r - 1) * b := by
  cases r with
  | zero => omega
  | succ r =>
    clear hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C,
        ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
        ih, pow_sub_C_mul_X_coeff_zero]
      push_cast
      rw [pow_succ]
      ring

private lemma pow_dvd_of_prime_not_dvd {S : Type*} [CommRing S] [IsDomain S]
    {π x : S} (hπ : Prime π) (hnot : ¬ π ∣ x) :
    ∀ e : ℕ, ∀ y : S, π ^ e ∣ x * y → π ^ e ∣ y := by
  intro e
  induction e with
  | zero => intro y _; rw [pow_zero]; exact one_dvd y
  | succ e ih =>
    intro y h
    have h1 : π ∣ x * y := dvd_trans (dvd_pow_self π (Nat.succ_ne_zero e)) h
    have hy : π ∣ y := (hπ.dvd_or_dvd h1).resolve_left hnot
    rcases hy with ⟨y', rfl⟩
    rw [pow_succ', ← mul_assoc, mul_comm x π, mul_assoc] at h
    have h2 : π ^ e ∣ x * y' := (mul_dvd_mul_iff_left hπ.ne_zero).mp h
    rw [pow_succ']
    exact mul_dvd_mul_left π (ih y' h2)

/-- Key coefficient divisibility lemma in `Polynomial (MvPolynomial σ ℚ)` (characteristic 0):
if `C b` divides `(C A - C B * X)^r * C W - C R₀` (`r ≥ 1`), `A, B` share no irreducible factor,
and `b, W` share no irreducible factor, then `b ∣ B`. -/
private lemma dvd_of_pow_sub_const_dvd {σ : Type}
    {b A B W R₀ : MvPolynomial σ ℚ} {r : ℕ} (hr : 1 ≤ r)
    (hb0 : b ≠ 0) (hB0 : B ≠ 0)
    (hAB : ∀ π : MvPolynomial σ ℚ, Irreducible π → π ∣ B → ¬ π ∣ A)
    (hbW : ∀ π : MvPolynomial σ ℚ, Irreducible π → π ∣ b → ¬ π ∣ W)
    (hdvd : Polynomial.C b ∣
      (Polynomial.C A - Polynomial.C B * Polynomial.X) ^ r * Polynomial.C W - Polynomial.C R₀) :
    b ∣ B := by
  classical
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hb0 hB0]
  rw [Multiset.le_iff_count]
  intro π
  by_cases hπmem : π ∈ UniqueFactorizationMonoid.normalizedFactors b
  · have hπ_irr : Irreducible π :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor π hπmem
    have hπ_prime : Prime π := UniqueFactorizationMonoid.prime_of_normalized_factor π hπmem
    set e := Multiset.count π (UniqueFactorizationMonoid.normalizedFactors b)
    have he1 : 1 ≤ e := Multiset.one_le_count_iff_mem.mpr hπmem
    have hπe_b : π ^ e ∣ b := by
      have hle : Multiset.replicate e π ≤ UniqueFactorizationMonoid.normalizedFactors b :=
        Multiset.le_count_iff_replicate_le.mp le_rfl
      have hprod : (Multiset.replicate e π).prod ∣ (UniqueFactorizationMonoid.normalizedFactors b).prod :=
        Multiset.prod_dvd_prod_of_le hle
      rw [Multiset.prod_replicate] at hprod
      exact hprod.trans (UniqueFactorizationMonoid.prod_normalizedFactors hb0).dvd
    have hπ_b : π ∣ b := dvd_trans (dvd_pow_self π (by omega)) hπe_b
    rcases hdvd with ⟨Q, hQ⟩
    -- Extract coefficient of `X^r` to show `π ∣ B`
    have hcoeff_r := congr_arg (fun P => P.coeff r) hQ
    dsimp only at hcoeff_r
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul_C, pow_sub_C_mul_X_coeff_self,
      Polynomial.coeff_C, if_neg (by omega : r ≠ 0), sub_zero, Polynomial.coeff_C_mul] at hcoeff_r
    have hπ_BrW : π ∣ (-B) ^ r * W := dvd_trans hπ_b ⟨Q.coeff r, hcoeff_r⟩
    have hπ_Br : π ∣ (-B) ^ r := (hπ_prime.dvd_or_dvd hπ_BrW).resolve_right (hbW π hπ_irr hπ_b)
    have hπ_B : π ∣ B := by
      have hneg := hπ_prime.dvd_of_dvd_pow hπ_Br
      exact dvd_neg.mp hneg
    have hπ_not_A : ¬ π ∣ A := hAB π hπ_irr hπ_B
    -- Extract coefficient of `X^1` to show `π ^ e ∣ B`
    have hcoeff_1 := congr_arg (fun P => P.coeff 1) hQ
    dsimp only at hcoeff_1
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul_C, pow_sub_C_mul_X_coeff_one A B r hr,
      Polynomial.coeff_C, if_neg (by decide : (1 : ℕ) ≠ 0), sub_zero, Polynomial.coeff_C_mul] at hcoeff_1
    have hπe_1 : π ^ e ∣ (-(r : MvPolynomial σ ℚ) * A ^ (r - 1) * W) * B := by
      refine dvd_trans hπe_b ⟨Q.coeff 1, ?_⟩
      linear_combination hcoeff_1
    have hr_unit : IsUnit (-(r : MvPolynomial σ ℚ)) := by
      have hq_ne : (-(r : ℚ)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
      have heq : -(r : MvPolynomial σ ℚ) = C (-(r : ℚ)) := by simp
      rw [heq]
      exact (IsUnit.mk0 (-(r : ℚ)) hq_ne).map C
    have hπ_not_coeff : ¬ π ∣ -(r : MvPolynomial σ ℚ) * A ^ (r - 1) * W := by
      intro h
      rcases hπ_prime.dvd_or_dvd h with h1 | hW
      · rcases hπ_prime.dvd_or_dvd h1 with hr' | hA'
        · exact hπ_irr.not_unit (isUnit_of_dvd_unit hr' hr_unit)
        · exact hπ_not_A (hπ_prime.dvd_of_dvd_pow hA')
      · exact hbW π hπ_irr hπ_b hW
    have hπe_B : π ^ e ∣ B := pow_dvd_of_prime_not_dvd hπ_prime hπ_not_coeff e B hπe_1
    have hle_nf := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero e hπ_irr.ne_zero) hB0).mp hπe_B
    have hnf_pow : UniqueFactorizationMonoid.normalizedFactors (π ^ e) = Multiset.replicate e π := by
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hπ_irr]
      have hnorm : normalize π = π :=
        UniqueFactorizationMonoid.normalize_normalized_factor π hπmem
      rw [hnorm, Multiset.nsmul_singleton]
    rw [hnf_pow] at hle_nf
    exact Multiset.le_count_iff_replicate_le.mpr hle_nf
  · rw [Multiset.count_eq_zero.mpr hπmem]
    exact Nat.zero_le _

/-- Every nonzero element of `R` is associate in `R` to `algebraMap RInf R b` where `b` has
no weight-`(0, 0)` irreducible factors. -/
private lemma exists_clean_rep {x : R} (hx : x ≠ 0) :
    ∃ b : RInf, b ≠ 0 ∧ Associated x (algebraMap RInf R b) ∧
      (∀ π : RInf, Irreducible π → π ∣ b → primeWeight π ≠ (0, 0)) := by
  classical
  rcases IsLocalization.mk'_surjective U x with ⟨a, u, rfl⟩
  have ha0 : a ≠ 0 := fun h => hx (by rw [h, IsLocalization.mk'_zero])
  let nf := UniqueFactorizationMonoid.normalizedFactors a
  let nfBad := nf.filter (fun p => primeWeight p = (0, 0))
  let nfGood := nf.filter (fun p => primeWeight p ≠ (0, 0))
  have hnf_split : nfBad + nfGood = nf := Multiset.filter_add_not _ nf
  have hass_a : Associated (nfBad.prod * nfGood.prod) a := by
    rw [← Multiset.prod_add, hnf_split]
    exact UniqueFactorizationMonoid.prod_normalizedFactors ha0
  rcases hass_a with ⟨v, hv⟩
  set b : RInf := nfGood.prod
  have hb0 : b ≠ 0 := fun h => ha0 (by rw [← hv, h, mul_zero, zero_mul])
  have hu_good : nfBad.prod ∈ U := by
    have hprod0 : nfBad.prod ≠ 0 := fun h => ha0 (by rw [← hv, h, zero_mul, zero_mul])
    refine ⟨hprod0, ?_⟩
    have aux : ∀ M : Multiset RInf, (∀ p ∈ M, Irreducible p ∧ primeWeight p = (0, 0)) →
        phi M.prod = (0, 0) := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; rw [Multiset.prod_zero]; exact phi_one
      | cons p M ih =>
        intro hM
        have hp := hM p (Multiset.mem_cons_self _ _)
        have hM0 : M.prod ≠ 0 := by
          intro h0
          rcases Multiset.prod_eq_zero_iff.mp h0 with hmem
          exact (hM 0 (Multiset.mem_cons_of_mem hmem)).1.ne_zero rfl
        rw [Multiset.prod_cons, phi_mul hp.1.ne_zero hM0, phi_irreducible hp.1, hp.2,
          ih (fun q hq => hM q (Multiset.mem_cons_of_mem hq)), padd_zero_left]
    exact aux nfBad fun p hp => by
      have hp' := Multiset.mem_filter.mp hp
      exact ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp'.1, hp'.2⟩
  refine ⟨b, hb0, ?_, ?_⟩
  · -- Show `Associated (mk' R a u) (algebraMap RInf R b)`
    have hunit : IsUnit (IsLocalization.mk' R (nfBad.prod * (v : RInf)) u) := by
      have hv_unit : IsUnit (algebraMap RInf R (v : RInf)) := v.isUnit.map (algebraMap RInf R)
      have hbad_unit : IsUnit (algebraMap RInf R nfBad.prod) :=
        IsLocalization.map_units R (⟨nfBad.prod, hu_good⟩ : U)
      have hu_unit : IsUnit (algebraMap RInf R (u : RInf)) := IsLocalization.map_units R u
      have hmk : IsLocalization.mk' R (nfBad.prod * (v : RInf)) u =
          algebraMap RInf R nfBad.prod * algebraMap RInf R (v : RInf) *
            (IsLocalization.mk' R 1 u) := by
        apply mul_right_cancel₀ hu_unit.ne_zero
        rw [IsLocalization.mk'_spec R (nfBad.prod * (v : RInf)) u, mul_assoc,
          IsLocalization.mk'_spec R 1 u, map_one, mul_one, ← map_mul]
      rw [hmk]
      refine (hbad_unit.mul hv_unit).mul ?_
      exact isUnit_of_mul_eq_one _ (algebraMap RInf R (u : RInf))
        (by rw [IsLocalization.mk'_spec R 1 u, map_one])
    rcases hunit with ⟨w, hw⟩
    refine ⟨w⁻¹, ?_⟩
    apply mul_right_cancel₀ w.ne_zero
    rw [mul_assoc, Units.inv_mul, mul_one, hw]
    have hu_unit : IsUnit (algebraMap RInf R (u : RInf)) := IsLocalization.map_units R u
    apply mul_right_cancel₀ hu_unit.ne_zero
    rw [IsLocalization.mk'_spec R a u, mul_assoc, IsLocalization.mk'_spec R (nfBad.prod * (v : RInf)) u,
      ← map_mul, ← hv]
    congr 1; ring
  · -- No irreducible factor of `b` has `primeWeight = (0, 0)`
    intro π hπ hπb
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hπ.ne_zero hb0).mp hπb
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hπ] at hle
    have hmem_b : normalize π ∈ UniqueFactorizationMonoid.normalizedFactors b :=
      Multiset.singleton_le.mp hle
    have hnf_b : UniqueFactorizationMonoid.normalizedFactors b = nfGood := by
      have aux : ∀ M : Multiset RInf,
          (∀ p ∈ M, p ∈ UniqueFactorizationMonoid.normalizedFactors a) →
          UniqueFactorizationMonoid.normalizedFactors M.prod = M := by
        intro M
        induction M using Multiset.induction_on with
        | empty => intro _; simp
        | cons p M ih =>
          intro hM
          have hp_mem := hM p (Multiset.mem_cons_self _ _)
          have hp_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp_mem
          have hp_norm := UniqueFactorizationMonoid.normalize_normalized_factor p hp_mem
          have hM0 : M.prod ≠ 0 := fun h0 =>
            (UniqueFactorizationMonoid.irreducible_of_normalized_factor 0
              (hM 0 (Multiset.mem_cons_of_mem (Multiset.prod_eq_zero_iff.mp h0)))).ne_zero rfl
          rw [Multiset.prod_cons, UniqueFactorizationMonoid.normalizedFactors_mul hp_irr.ne_zero hM0,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hp_irr, hp_norm,
            ih (fun q hq => hM q (Multiset.mem_cons_of_mem hq)), Multiset.singleton_add]
      exact aux nfGood fun p hp => (Multiset.mem_filter.mp hp).1
    rw [hnf_b] at hmem_b
    rw [← primeWeight_eq_of_associated (normalize_associated π)]
    exact (Multiset.mem_filter.mp hmem_b).2

private lemma splitVar_symm_C_irreducible (xV : V)
    (π : MvPolynomial {w : V // w ≠ xV} ℚ) (hπ : Irreducible π) :
    Irreducible ((splitVar xV).symm (Polynomial.C π)) := by
  have h1 : Irreducible (Polynomial.C π) := by
    constructor
    · intro hu; exact hπ.not_unit (Polynomial.isUnit_C.mp hu)
    · intro f g hfg
      have hne : Polynomial.C π ≠ 0 := Polynomial.C_ne_zero.mpr hπ.ne_zero
      have hf0 : f ≠ 0 := fun h => hne (by rw [hfg, h, zero_mul])
      have hg0 : g ≠ 0 := fun h => hne (by rw [hfg, h, mul_zero])
      have hsum : f.natDegree + g.natDegree = 0 := by
        rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, Polynomial.natDegree_C]
      have hfC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)
      have hgC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0)
      rw [hfC, hgC, ← map_mul] at hfg
      rcases hπ.isUnit_or_isUnit (Polynomial.C_injective hfg) with hu | hu
      · exact Or.inl (hfC ▸ hu.map Polynomial.C)
      · exact Or.inr (hgC ▸ hu.map Polynomial.C)
  exact (MulEquiv.irreducible_iff (splitVar xV).symm.toMulEquiv).mpr h1

private lemma splitVar_symm_C_dvd (xV : V)
    {d e : MvPolynomial {w : V // w ≠ xV} ℚ} {E : RInf}
    (hE : splitVar xV E = Polynomial.C e) (hdvd : d ∣ e) :
    (splitVar xV).symm (Polynomial.C d) ∣ E := by
  rcases hdvd with ⟨k, rfl⟩
  refine ⟨(splitVar xV).symm (Polynomial.C k), ?_⟩
  apply (splitVar xV).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, ← map_mul, hE]

private lemma not_mem_vars_multiset_prod {xV : V} (M : Multiset RInf)
    (hM : ∀ q ∈ M, xV ∉ q.vars) : xV ∉ M.prod.vars := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons q M ih =>
    intro hx
    rw [Multiset.prod_cons] at hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul q M.prod hx) with h1 | h2
    · exact hM q (Multiset.mem_cons_self _ _) h1
    · exact ih (fun t ht => hM t (Multiset.mem_cons_of_mem ht)) h2

/-- Core obstruction: if `b` has no weight-`(0, 0)` prime factors, `maxStage b < N`, `n + 2 ≤ N`,
and `phi b` exceeds `(0, n + 1)`, then `u * X (varY (N - 1)) - b * c` cannot equal a nonzero `r₀`
with `(phi r₀).1 = 0 ∧ (phi r₀).2 ≤ n` for any `u ∈ U` and `c ∈ RInf`. -/
private lemma no_small_rem {b : RInf} {n N : ℕ}
    (hb0 : b ≠ 0)
    (hb_clean : ∀ π : RInf, Irreducible π → π ∣ b → primeWeight π ≠ (0, 0))
    (hb_big : 1 ≤ (phi b).1 ∨ n + 2 ≤ (phi b).2)
    (hN_b : maxStage b < N) (hN_n : n + 2 ≤ N) :
    ∀ M : ℕ, ∀ u c r₀ : RInf,
      u ≠ 0 → phi u = (0, 0) →
      r₀ ≠ 0 → (phi r₀).1 = 0 → (phi r₀).2 ≤ n →
      u * X (varY (N - 1)) - b * c = r₀ →
      (UniqueFactorizationMonoid.normalizedFactors u).card +
        (UniqueFactorizationMonoid.normalizedFactors r₀).card ≤ M →
      False := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro u c r₀ hu0 hphi_u hr0 hphi_r1 hphi_r2 heq hcard
    set yV : V := varY (N - 1)
    have hyV_stage : yV.1 = N := by dsimp [yV, varY]; omega
    -- First show no irreducible factor of `b` divides `u * X yV`
    have hb_not_dvd_uXy : ∀ π : RInf, Irreducible π → π ∣ b → ¬ π ∣ u * X yV := by
      intro π hπ hπb hdiv
      have hπp : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
      rcases hπp.dvd_or_dvd hdiv with hπu | hπy
      · have hle := phi_le_of_dvd hπu hu0
        rw [phi_irreducible hπ, hphi_u] at hle
        exact hb_clean π hπ hπb (Prod.ext (Nat.eq_zero_of_le_zero hle.1) (Nat.eq_zero_of_le_zero hle.2))
      · have hXy_irr : Irreducible (X yV : RInf) := by
          have h1 : Irreducible (Polynomial.X : Polynomial (MvPolynomial {w : V // w ≠ yV} ℚ)) :=
            Polynomial.irreducible_X
          rw [← splitVar_X_self yV] at h1
          exact (MulEquiv.irreducible_iff (splitVar yV).toMulEquiv).mp h1
        rcases hXy_irr.dvd_iff.mp hπy with hu' | hass
        · exact hπ.not_unit hu'
        · have hy_mem : yV ∈ b.vars := by
            have h1 : yV ∈ π.vars := by
              rw [← vars_eq_of_associated hass, MvPolynomial.vars_X]
              exact Finset.mem_singleton_self _
            exact vars_subset_of_dvd hπb hb0 h1
          have hle := stage_le_maxStage hy_mem
          omega
    set F : Multiset RInf :=
      UniqueFactorizationMonoid.normalizedFactors u + UniqueFactorizationMonoid.normalizedFactors r₀
    by_cases hAllSmall : ∀ p ∈ F, maxStage p < N
    · -- All prime factors of `u` and `r₀` have stage `< N`, so `yV` does not occur in `u, r₀, b`.
      have hms_u : maxStage u < N := by
        rw [← maxStage_eq_of_associated (UniqueFactorizationMonoid.prod_normalizedFactors hu0)]
        have hle : maxStage (UniqueFactorizationMonoid.normalizedFactors u).prod ≤ N - 1 :=
          maxStage_prod_le _ _ fun p hp =>
            Nat.le_sub_one_of_lt (hAllSmall p (Multiset.mem_add.mpr (Or.inl hp)))
        omega
      have hms_r : maxStage r₀ < N := by
        rw [← maxStage_eq_of_associated (UniqueFactorizationMonoid.prod_normalizedFactors hr0)]
        have hle : maxStage (UniqueFactorizationMonoid.normalizedFactors r₀).prod ≤ N - 1 :=
          maxStage_prod_le _ _ fun p hp =>
            Nat.le_sub_one_of_lt (hAllSmall p (Multiset.mem_add.mpr (Or.inr hp)))
        omega
      have hu_not : yV ∉ u.vars := fun h => by have := stage_le_maxStage h; omega
      have hr_not : yV ∉ r₀.vars := fun h => by have := stage_le_maxStage h; omega
      have hb_not : yV ∉ b.vars := fun h => by have := stage_le_maxStage h; omega
      rcases exists_splitVar_eq_C_of_not_mem_vars hu_not with ⟨qu, hqu⟩
      rcases exists_splitVar_eq_C_of_not_mem_vars hr_not with ⟨qr, hqr⟩
      rcases exists_splitVar_eq_C_of_not_mem_vars hb_not with ⟨qb, hqb⟩
      have hsp := congr_arg (splitVar yV) heq
      rw [map_sub, map_mul, map_mul, hqu, hqb, hqr, splitVar_X_self] at hsp
      have hc1 := congr_arg (fun P => P.coeff 1) hsp
      dsimp only at hc1
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, if_pos rfl,
        Polynomial.coeff_C_mul, Polynomial.coeff_C, if_neg (by decide : (1 : ℕ) ≠ 0)] at hc1
      have hqu_eq : qu = qb * (splitVar yV c).coeff 1 := sub_eq_zero.mp hc1
      have hb_dvd_u : b ∣ u := by
        refine ⟨(splitVar yV).symm (Polynomial.C ((splitVar yV c).coeff 1)), ?_⟩
        apply (splitVar yV).injective
        rw [map_mul, hqb, AlgEquiv.apply_symm_apply, hqu, ← map_mul, hqu_eq]
      have hle := phi_le_of_dvd hb_dvd_u hu0
      rw [hphi_u] at hle
      omega
    · -- Some `p ∈ F` has `maxStage p ≥ N`; pick one with maximum `maxStage`.
      push_neg at hAllSmall
      rcases hAllSmall with ⟨p₀, hp₀F, hp₀N⟩
      have hF_ne : F.toFinset.Nonempty := ⟨p₀, Multiset.mem_toFinset.mpr hp₀F⟩
      rcases Finset.exists_max_image F.toFinset maxStage hF_ne with ⟨p, hp_fin, hp_max⟩
      have hpF : p ∈ F := Multiset.mem_toFinset.mp hp_fin
      have hpN : N ≤ maxStage p := le_trans hp₀N (hp_max p₀ (Multiset.mem_toFinset.mpr hp₀F))
      have hp_irr : Irreducible p := by
        rcases Multiset.mem_add.mp hpF with h | h
        · exact UniqueFactorizationMonoid.irreducible_of_normalized_factor p h
        · exact UniqueFactorizationMonoid.irreducible_of_normalized_factor p h
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      have hp_fst0 : (primeWeight p).1 = 0 := by
        rcases Multiset.mem_add.mp hpF with h | h
        · have hle := (le_msum_of_mem (f := primeWeight) h).1
          change (primeWeight p).1 ≤ (phi u).1 at hle
          rw [hphi_u] at hle; omega
        · have hle := (le_msum_of_mem (f := primeWeight) h).1
          change (primeWeight p).1 ≤ (phi r₀).1 at hle
          omega
      rcases primeWeight_ne_one_zero_spec hp_fst0 with
        ⟨j, a', b', hms_p, hb'0, hass_p, hphi_B', hpw_p⟩
      set A' : RInf := embR j a'
      set B' : RInf := embR j b'
      set xV : V := varQ j a' b'
      have hJ : N ≤ j + 1 := by omega
      have hB'0 : B' ≠ 0 := fun h => by
        dsimp only [B'] at h
        exact hb'0 (embR_injective j (h.trans (map_zero (embR j)).symm))
      have hsp_irr : Irreducible (specialPoly j a' b') := hass_p.irreducible_iff.mp hp_irr
      -- `xV` does not occur in `b`, `X yV`, `A'`, `B'`, nor any `q ∈ F` with `q ≠ p`
      have hx_not_b : xV ∉ b.vars := fun h => by
        have := stage_le_maxStage h; dsimp [xV, varQ] at this; omega
      have hx_not_y : xV ∉ (X yV : RInf).vars := fun h => by
        rw [MvPolynomial.vars_X, Finset.mem_singleton] at h
        have hne : ∀ {m₁ m₂ : ℕ} (a b : RStage m₁), varQ m₁ a b ≠ varY m₂ := by
          intro m₁ m₂ a b heq; cases heq
        exact hne a' b' h
      have hx_not_A' : xV ∉ A'.vars := fun h => by
        have := le_trans (stage_le_maxStage h) (maxStage_embR_le j a')
        dsimp [xV, varQ] at this; omega
      have hx_not_B' : xV ∉ B'.vars := fun h => by
        have := le_trans (stage_le_maxStage h) (maxStage_embR_le j b')
        dsimp [xV, varQ] at this; omega
      have hx_not_other : ∀ q ∈ F, ¬ Associated q p → xV ∉ q.vars := by
        intro q hqF hnot_ass hx_mem
        have hq_le : maxStage q ≤ j + 1 := by
          rw [← hms_p]; exact hp_max q (Multiset.mem_toFinset.mpr hqF)
        have hq_ge : j + 1 ≤ maxStage q := stage_le_maxStage hx_mem
        have hq_eq : maxStage q = j + 1 := le_antisymm hq_le hq_ge
        have hq_fst0 : (primeWeight q).1 = 0 := by
          rcases Multiset.mem_add.mp hqF with h | h
          · have hle := (le_msum_of_mem (f := primeWeight) h).1
            change (primeWeight q).1 ≤ (phi u).1 at hle
            rw [hphi_u] at hle; omega
          · have hle := (le_msum_of_mem (f := primeWeight) h).1
            change (primeWeight q).1 ≤ (phi r₀).1 at hle
            omega
        rcases primeWeight_ne_one_zero_spec hq_fst0 with ⟨j₂, a₂, b₂, hms_q, _, hass_q, _, _⟩
        have hj2 : j₂ = j := by omega
        subst j₂
        have hx_sp2 : xV ∈ (specialPoly j a₂ b₂).vars := by
          rw [← vars_eq_of_associated hass_q]; exact hx_mem
        rcases vars_specialPoly_subset a₂ b₂ xV hx_sp2 with hveq | hle
        · have hpair : (a', b') = (a₂, b₂) := @varQ_injective j (a', b') (a₂, b₂) hveq
          have ha_eq : a' = a₂ := congr_arg Prod.fst hpair
          have hb_eq : b' = b₂ := congr_arg Prod.snd hpair
          subst ha_eq; subst hb_eq
          exact hnot_ass (hass_q.trans hass_p.symm)
        · dsimp [xV, varQ] at hle; omega
      -- Split into Subcase 2a (p divides both u and r₀), 2b (only u), 2c (only r₀)
      by_cases hp_u : p ∈ UniqueFactorizationMonoid.normalizedFactors u
      · by_cases hp_r : p ∈ UniqueFactorizationMonoid.normalizedFactors r₀
        · -- Subcase 2a: cancel `p` from `u`, `c`, and `r₀`
          have hp_dvd_u : p ∣ u := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp_u
          have hp_dvd_r : p ∣ r₀ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp_r
          have hp_not_b : ¬ p ∣ b := fun h => by
            have hx_p : xV ∈ p.vars := by
              rw [vars_eq_of_associated hass_p]; exact varQ_mem_vars_specialPoly hb'0
            exact hx_not_b (vars_subset_of_dvd h hb0 hx_p)
          have hp_dvd_bc : p ∣ b * c := by
            have h1 : b * c = u * X yV - r₀ := by linear_combination -heq
            rw [h1]
            exact dvd_sub (dvd_mul_of_dvd_left hp_dvd_u _) hp_dvd_r
          have hp_dvd_c : p ∣ c := (hp_prime.dvd_or_dvd hp_dvd_bc).resolve_left hp_not_b
          rcases hp_dvd_u with ⟨u₁, hu₁⟩
          rcases hp_dvd_c with ⟨c₁, hc₁⟩
          rcases hp_dvd_r with ⟨r₁, hr₁⟩
          have hu₁0 : u₁ ≠ 0 := right_ne_zero_of_mul (hu₁ ▸ hu0)
          have hr₁0 : r₁ ≠ 0 := right_ne_zero_of_mul (hr₁ ▸ hr0)
          have hpw0 : primeWeight p = (0, 0) := by
            have hle := le_msum_of_mem (f := primeWeight) hp_u
            change (primeWeight p).1 ≤ (phi u).1 ∧ (primeWeight p).2 ≤ (phi u).2 at hle
            rw [hphi_u] at hle
            exact Prod.ext (Nat.eq_zero_of_le_zero hle.1) (Nat.eq_zero_of_le_zero hle.2)
          have hphi_u₁ : phi u₁ = (0, 0) := by
            have h1 := congr_arg phi hu₁
            rw [hphi_u, phi_mul hp_irr.ne_zero hu₁0, phi_irreducible hp_irr, hpw0, padd_zero_left] at h1
            exact h1.symm
          have hphi_r₁ : phi r₁ = phi r₀ := by
            have h1 := congr_arg phi hr₁
            rw [phi_mul hp_irr.ne_zero hr₁0, phi_irreducible hp_irr, hpw0, padd_zero_left] at h1
            exact h1.symm
          have heq₁ : u₁ * X yV - b * c₁ = r₁ := by
            apply mul_left_cancel₀ hp_irr.ne_zero
            calc p * (u₁ * X yV - b * c₁) = (p * u₁) * X yV - b * (p * c₁) := by ring
              _ = u * X yV - b * c := by rw [← hu₁, ← hc₁]
              _ = r₀ := heq
              _ = p * r₁ := hr₁
          have hcard_lt : (UniqueFactorizationMonoid.normalizedFactors u₁).card +
              (UniqueFactorizationMonoid.normalizedFactors r₁).card < M := by
            have hcu : (UniqueFactorizationMonoid.normalizedFactors u).card =
                1 + (UniqueFactorizationMonoid.normalizedFactors u₁).card := by
              rw [hu₁, UniqueFactorizationMonoid.normalizedFactors_mul hp_irr.ne_zero hu₁0,
                UniqueFactorizationMonoid.normalizedFactors_irreducible hp_irr, Multiset.card_add,
                Multiset.card_singleton]
            have hcr : (UniqueFactorizationMonoid.normalizedFactors r₀).card =
                1 + (UniqueFactorizationMonoid.normalizedFactors r₁).card := by
              rw [hr₁, UniqueFactorizationMonoid.normalizedFactors_mul hp_irr.ne_zero hr₁0,
                UniqueFactorizationMonoid.normalizedFactors_irreducible hp_irr, Multiset.card_add,
                Multiset.card_singleton]
            omega
          exact ih _ hcard_lt u₁ c₁ r₁ hu₁0 hphi_u₁ hr₁0
            (by rw [hphi_r₁]; exact hphi_r1) (by rw [hphi_r₁]; exact hphi_r2) heq₁ le_rfl
        · -- Subcase 2b: `p ∈ nf u`, `p ∉ nf r₀`
          have hpw0 : primeWeight p = (0, 0) := by
            have hle := le_msum_of_mem (f := primeWeight) hp_u
            change (primeWeight p).1 ≤ (phi u).1 ∧ (primeWeight p).2 ≤ (phi u).2 at hle
            rw [hphi_u] at hle
            exact Prod.ext (Nat.eq_zero_of_le_zero hle.1) (Nat.eq_zero_of_le_zero hle.2)
          have hphi_B'_eq : phi B' = (0, 1) :=
            (stepDown_eq_zero_iff (by omega : 1 ≤ j + 1) hphi_B').mp (hpw_p.symm.trans hpw0)
          -- Factor `u = specialPoly^r * u₀` with `xV ∉ u₀.vars` and `xV ∉ r₀.vars`
          let r := Multiset.count p (UniqueFactorizationMonoid.normalizedFactors u)
          have hr1 : 1 ≤ r := Multiset.one_le_count_iff_mem.mpr hp_u
          let nfU_rest := (UniqueFactorizationMonoid.normalizedFactors u).filter (· ≠ p)
          have hnfU_eq : Multiset.replicate r p + nfU_rest =
              UniqueFactorizationMonoid.normalizedFactors u := by
            ext q
            rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
            by_cases hqp : q = p
            · subst hqp; simp [r]
            · simp [hqp, Ne.symm hqp]
          have hu_ass : Associated (p ^ r * nfU_rest.prod) u := by
            rw [← Multiset.prod_replicate, ← Multiset.prod_add, hnfU_eq]
            exact UniqueFactorizationMonoid.prod_normalizedFactors hu0
          rcases hass_p with ⟨v₁, hv₁⟩
          rcases hu_ass with ⟨v₂, hv₂⟩
          set u₀ : RInf := nfU_rest.prod * (v₂ : RInf) * ((v₁⁻¹ : RInfˣ) : RInf) ^ r
          have hu_eq : specialPoly j a' b' ^ r * u₀ = u := by
            dsimp only [u₀]
            calc specialPoly j a' b' ^ r * (nfU_rest.prod * ↑v₂ * (↑v₁⁻¹) ^ r)
                = (p * ↑v₁) ^ r * (nfU_rest.prod * ↑v₂ * (↑v₁⁻¹) ^ r) := by rw [hv₁]
              _ = p ^ r * nfU_rest.prod * ↑v₂ * (↑v₁ * ↑v₁⁻¹) ^ r := by ring
              _ = u * 1 ^ r := by rw [hv₂, Units.mul_inv]
              _ = u := by simp
          have hx_not_u₀ : xV ∉ u₀.vars := by
            have hu₀_ass : Associated nfU_rest.prod u₀ :=
              ⟨v₂ * (v₁⁻¹) ^ r, by dsimp only [u₀]; push_cast; ring⟩
            rw [← vars_eq_of_associated hu₀_ass]
            refine not_mem_vars_multiset_prod nfU_rest fun q hq => ?_
            rcases Multiset.mem_filter.mp hq with ⟨hq_u, hq_ne⟩
            refine hx_not_other q (Multiset.mem_add.mpr (Or.inl hq_u)) fun hass => hq_ne ?_
            have hnq := UniqueFactorizationMonoid.normalize_normalized_factor q hq_u
            have hnp := UniqueFactorizationMonoid.normalize_normalized_factor p hp_u
            rw [← hnq, ← hnp]
            exact normalize_eq_normalize_iff.mpr hass.dvd_dvd
          have hx_not_r₀ : xV ∉ r₀.vars := by
            rw [← vars_eq_of_associated (UniqueFactorizationMonoid.prod_normalizedFactors hr0)]
            refine not_mem_vars_multiset_prod _ fun q hq => ?_
            refine hx_not_other q (Multiset.mem_add.mpr (Or.inr hq)) fun hass => hp_r ?_
            have hnq := UniqueFactorizationMonoid.normalize_normalized_factor q hq
            have hnp := UniqueFactorizationMonoid.normalize_normalized_factor p hp_u
            have hqp : q = p := by rw [← hnq, ← hnp]; exact normalize_eq_normalize_iff.mpr hass.dvd_dvd
            exact hqp ▸ hq
          -- Pull back through `splitVar xV` and apply `dvd_of_pow_sub_const_dvd`
          rcases exists_splitVar_eq_C_of_not_mem_vars hx_not_b with ⟨qb, hqb⟩
          rcases exists_splitVar_eq_C_of_not_mem_vars hx_not_A' with ⟨qA, hqA⟩
          rcases exists_splitVar_eq_C_of_not_mem_vars hx_not_B' with ⟨qB, hqB⟩
          rcases exists_splitVar_eq_C_of_not_mem_vars hx_not_u₀ with ⟨qu₀, hqu₀⟩
          rcases exists_splitVar_eq_C_of_not_mem_vars hx_not_y with ⟨qy, hqy⟩
          rcases exists_splitVar_eq_C_of_not_mem_vars hx_not_r₀ with ⟨qr₀, hqr₀⟩
          have hdvd_poly : Polynomial.C qb ∣
              (Polynomial.C qA - Polynomial.C qB * Polynomial.X) ^ r * Polynomial.C (qu₀ * qy) -
                Polynomial.C qr₀ := by
            refine ⟨splitVar xV c, ?_⟩
            have hrew : specialPoly j a' b' ^ r * (u₀ * X yV) - r₀ = b * c := by
              rw [← mul_assoc, hu_eq]; linear_combination heq
            have hsp_poly : splitVar xV (specialPoly j a' b') =
                Polynomial.C qA - Polynomial.C qB * Polynomial.X := by
              rw [specialPoly, map_sub, map_mul, hqA, hqB, splitVar_X_self]
            have hsp := congr_arg (splitVar xV) hrew
            rw [map_sub, map_mul (splitVar xV) (specialPoly j a' b' ^ r), map_pow, hsp_poly,
              map_mul (splitVar xV) u₀, hqu₀, hqy, hqr₀, map_mul (splitVar xV) b, hqb,
              ← map_mul Polynomial.C] at hsp
            exact hsp
          have hqb0 : qb ≠ 0 := fun h => hb0 ((splitVar xV).injective (by rw [hqb, h, map_zero, map_zero]))
          have hqB0 : qB ≠ 0 := fun h => hB'0 ((splitVar xV).injective (by rw [hqB, h, map_zero, map_zero]))
          have hqb_dvd_qB : qb ∣ qB := by
            refine dvd_of_pow_sub_const_dvd hr1 hqb0 hqB0 ?_ ?_ hdvd_poly
            · intro π hπ hπB hπA
              exact coprime_of_irreducible_specialPoly hb'0 hsp_irr _ (splitVar_symm_C_irreducible xV π hπ)
                (splitVar_symm_C_dvd xV hqB hπB) (splitVar_symm_C_dvd xV hqA hπA)
            · intro π hπ hπb hπW
              have hdvd_u₀y : (splitVar xV).symm (Polynomial.C π) ∣ u₀ * X yV :=
                splitVar_symm_C_dvd xV (by rw [map_mul, hqu₀, hqy, map_mul]) hπW
              have hdvd_uXy : (splitVar xV).symm (Polynomial.C π) ∣ u * X yV := by
                rw [← hu_eq, mul_assoc]
                exact dvd_mul_of_dvd_right hdvd_u₀y _
              exact hb_not_dvd_uXy _ (splitVar_symm_C_irreducible xV π hπ)
                (splitVar_symm_C_dvd xV hqb hπb) hdvd_uXy
          have hb_dvd_B' : b ∣ B' := by
            rcases hqb_dvd_qB with ⟨k, hk⟩
            refine ⟨(splitVar xV).symm (Polynomial.C k), ?_⟩
            apply (splitVar xV).injective
            rw [map_mul, hqb, AlgEquiv.apply_symm_apply, hqB, ← map_mul, hk]
          have hle := phi_le_of_dvd hb_dvd_B' hB'0
          rw [hphi_B'_eq] at hle
          omega
      · -- Subcase 2c: `p ∉ nf u`, `p ∈ nf r₀`
        have hp_r : p ∈ UniqueFactorizationMonoid.normalizedFactors r₀ :=
          (Multiset.mem_add.mp hpF).resolve_left hp_u
        let s := Multiset.count p (UniqueFactorizationMonoid.normalizedFactors r₀)
        have hs1 : 1 ≤ s := Multiset.one_le_count_iff_mem.mpr hp_r
        let nfR_rest := (UniqueFactorizationMonoid.normalizedFactors r₀).filter (· ≠ p)
        have hnfR_eq : Multiset.replicate s p + nfR_rest =
            UniqueFactorizationMonoid.normalizedFactors r₀ := by
          ext q
          rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
          by_cases hqp : q = p
          · subst hqp; simp [s]
          · simp [hqp, Ne.symm hqp]
        have hr_ass : Associated (p ^ s * nfR_rest.prod) r₀ := by
          rw [← Multiset.prod_replicate, ← Multiset.prod_add, hnfR_eq]
          exact UniqueFactorizationMonoid.prod_normalizedFactors hr0
        rcases hass_p with ⟨v₁, hv₁⟩
        rcases hr_ass with ⟨v₂, hv₂⟩
        set Q : RInf := nfR_rest.prod * (v₂ : RInf) * ((v₁⁻¹ : RInfˣ) : RInf) ^ s
        have hr_eq : specialPoly j a' b' ^ s * Q = r₀ := by
          dsimp only [Q]
          calc specialPoly j a' b' ^ s * (nfR_rest.prod * ↑v₂ * (↑v₁⁻¹) ^ s)
              = (p * ↑v₁) ^ s * (nfR_rest.prod * ↑v₂ * (↑v₁⁻¹) ^ s) := by rw [hv₁]
            _ = p ^ s * nfR_rest.prod * ↑v₂ * (↑v₁ * ↑v₁⁻¹) ^ s := by ring
            _ = r₀ * 1 ^ s := by rw [hv₂, Units.mul_inv]
            _ = r₀ := by simp
        have hx_not_Q : xV ∉ Q.vars := by
          have hQ_ass : Associated nfR_rest.prod Q :=
            ⟨v₂ * (v₁⁻¹) ^ s, by dsimp only [Q]; push_cast; ring⟩
          rw [← vars_eq_of_associated hQ_ass]
          refine not_mem_vars_multiset_prod nfR_rest fun q hq => ?_
          rcases Multiset.mem_filter.mp hq with ⟨hq_r, hq_ne⟩
          refine hx_not_other q (Multiset.mem_add.mpr (Or.inr hq_r)) fun hass => hq_ne ?_
          have hnq := UniqueFactorizationMonoid.normalize_normalized_factor q hq_r
          have hnp := UniqueFactorizationMonoid.normalize_normalized_factor p hp_r
          rw [← hnq, ← hnp]
          exact normalize_eq_normalize_iff.mpr hass.dvd_dvd
        have hx_not_u : xV ∉ u.vars := by
          rw [← vars_eq_of_associated (UniqueFactorizationMonoid.prod_normalizedFactors hu0)]
          refine not_mem_vars_multiset_prod _ fun q hq => ?_
          refine hx_not_other q (Multiset.mem_add.mpr (Or.inl hq)) fun hass => hp_u ?_
          have hnq := UniqueFactorizationMonoid.normalize_normalized_factor q hq
          have hnp := UniqueFactorizationMonoid.normalize_normalized_factor p hp_r
          have hqp : q = p := by rw [← hnq, ← hnp]; exact normalize_eq_normalize_iff.mpr hass.dvd_dvd
          exact hqp ▸ hq
        -- Pull back through `splitVar xV` and apply `dvd_of_pow_sub_const_dvd`
        rcases exists_splitVar_eq_C_of_not_mem_vars hx_not_b with ⟨qb, hqb⟩
        rcases exists_splitVar_eq_C_of_not_mem_vars hx_not_A' with ⟨qA, hqA⟩
        rcases exists_splitVar_eq_C_of_not_mem_vars hx_not_B' with ⟨qB, hqB⟩
        rcases exists_splitVar_eq_C_of_not_mem_vars hx_not_Q with ⟨qQ, hqQ⟩
        rcases exists_splitVar_eq_C_of_not_mem_vars hx_not_u with ⟨qu, hqu⟩
        rcases exists_splitVar_eq_C_of_not_mem_vars hx_not_y with ⟨qy, hqy⟩
        have hdvd_poly : Polynomial.C qb ∣
            (Polynomial.C qA - Polynomial.C qB * Polynomial.X) ^ s * Polynomial.C qQ -
              Polynomial.C (qu * qy) := by
          refine ⟨-(splitVar xV c), ?_⟩
          have hrew : specialPoly j a' b' ^ s * Q - u * X yV = b * (-c) := by
            rw [hr_eq]; linear_combination -heq
          have hsp_poly : splitVar xV (specialPoly j a' b') =
              Polynomial.C qA - Polynomial.C qB * Polynomial.X := by
            rw [specialPoly, map_sub, map_mul, hqA, hqB, splitVar_X_self]
          have hsp := congr_arg (splitVar xV) hrew
          rw [map_sub, map_mul (splitVar xV) (specialPoly j a' b' ^ s), map_pow, hsp_poly,
            hqQ, map_mul (splitVar xV) u, hqu, hqy, map_mul (splitVar xV) b, map_neg, hqb,
            ← map_mul Polynomial.C] at hsp
          exact hsp
        have hqb0 : qb ≠ 0 := fun h => hb0 ((splitVar xV).injective (by rw [hqb, h, map_zero, map_zero]))
        have hqB0 : qB ≠ 0 := fun h => hB'0 ((splitVar xV).injective (by rw [hqB, h, map_zero, map_zero]))
        have hqb_dvd_qB : qb ∣ qB := by
          refine dvd_of_pow_sub_const_dvd hs1 hqb0 hqB0 ?_ ?_ hdvd_poly
          · intro π hπ hπB hπA
            exact coprime_of_irreducible_specialPoly hb'0 hsp_irr _ (splitVar_symm_C_irreducible xV π hπ)
              (splitVar_symm_C_dvd xV hqB hπB) (splitVar_symm_C_dvd xV hqA hπA)
          · intro π hπ hπb hπQ
            have hπ_b : (splitVar xV).symm (Polynomial.C π) ∣ b := splitVar_symm_C_dvd xV hqb hπb
            have hπ_r : (splitVar xV).symm (Polynomial.C π) ∣ r₀ := by
              rw [← hr_eq]
              exact dvd_mul_of_dvd_right (splitVar_symm_C_dvd xV hqQ hπQ) _
            have hπ_uXy : (splitVar xV).symm (Polynomial.C π) ∣ u * X yV := by
              have h1 : u * X yV = b * c + r₀ := by linear_combination heq
              rw [h1]
              exact dvd_add (dvd_mul_of_dvd_left hπ_b c) hπ_r
            exact hb_not_dvd_uXy _ (splitVar_symm_C_irreducible xV π hπ) hπ_b hπ_uXy
        have hb_dvd_B' : b ∣ B' := by
          rcases hqb_dvd_qB with ⟨k, hk⟩
          refine ⟨(splitVar xV).symm (Polynomial.C k), ?_⟩
          apply (splitVar xV).injective
          rw [map_mul, hqb, AlgEquiv.apply_symm_apply, hqB, ← map_mul, hk]
        have hle_bB := phi_le_of_dvd hb_dvd_B' hB'0
        have hle_pr : (primeWeight p).1 ≤ 0 ∧ (primeWeight p).2 ≤ n := by
          have h1 := le_msum_of_mem (f := primeWeight) hp_r
          change (primeWeight p).1 ≤ (phi r₀).1 ∧ (primeWeight p).2 ≤ (phi r₀).2 at h1
          omega
        -- Case split on `phi B'` using `hpw_p : primeWeight p = stepDown (j + 1) (phi B')`
        rcases hBval : phi B' with ⟨kB, mB⟩
        rw [hBval] at hle_bB hpw_p hphi_B'
        match kB, mB with
        | 0, 0 => exact hphi_B' rfl
        | 0, mB + 1 =>
          rw [stepDown] at hpw_p
          rw [hpw_p] at hle_pr
          dsimp only at hle_pr hle_bB
          omega
        | 1, 0 =>
          rw [stepDown] at hpw_p
          rw [hpw_p] at hle_pr
          dsimp only at hle_pr
          omega
        | kB + 2, 0 =>
          rw [stepDown] at hpw_p
          rw [hpw_p] at hle_pr
          dsimp only at hle_pr
          omega
        | kB + 1, mB + 1 =>
          rw [stepDown] at hpw_p
          rw [hpw_p] at hle_pr
          dsimp only at hle_pr
          omega

/-- Main Motzkin bound: every nonzero element in `Motzkin (n + 1)` has `phiLoc ≤ (0, n)`. -/
lemma phiLoc_le_of_mem_motzkin :
    ∀ n : ℕ, ∀ x : R, x ≠ 0 → x ∈ Motzkin (n + 1) →
      (phiLoc x).1 = 0 ∧ (phiLoc x).2 ≤ n := by
  intro n
  induction n with
  | zero =>
    intro x hx0 hx
    have hu := isUnit_of_mem_motzkin_one hx0 hx
    rw [phiLoc_eq_zero_of_isUnit hu]
    exact ⟨rfl, le_rfl⟩
  | succ n ih =>
    intro x hx0 hx
    by_contra hnot
    have hbig : 1 ≤ (phiLoc x).1 ∨ n + 2 ≤ (phiLoc x).2 := by
      by_cases h1 : (phiLoc x).1 = 0
      · right; by_contra hle; exact hnot ⟨h1, by omega⟩
      · left; omega
    rcases exists_clean_rep hx0 with ⟨b, hb0, hass_xb, hb_clean⟩
    have hb_mem : algebraMap RInf R b ∈ Motzkin (n + 2) := motzkin_associated hass_xb hx
    have hphi_eq : phi b = phiLoc x := by
      rcases hass_xb with ⟨w, hw⟩
      rw [← phiLoc_algebraMap b, ← hw, phiLoc_mul hx0 w.ne_zero,
        phiLoc_eq_zero_of_isUnit w.isUnit, padd_zero_right]
    have hb_big : 1 ≤ (phi b).1 ∨ n + 2 ≤ (phi b).2 := hphi_eq.symm ▸ hbig
    rcases hb_mem with hb_prev | hb_step
    · have hprev := ih (algebraMap RInf R b)
        (fun h => hb0 (algebraMap_R_injective (by rw [h, map_zero]))) hb_prev
      rw [phiLoc_algebraMap] at hprev
      omega
    · set N : ℕ := max (maxStage b) (n + 1) + 1
      have hN_b : maxStage b < N := by omega
      have hN_n : n + 2 ≤ N := by omega
      rcases hb_step (algebraMap RInf R (X (varY (N - 1)))) with ⟨r, hr_mem, ⟨q, hq⟩⟩
      rcases IsLocalization.mk'_surjective U q with ⟨c, u, rfl⟩
      set r₀ : RInf := (u : RInf) * X (varY (N - 1)) - b * c
      have hr_eq : r = IsLocalization.mk' R r₀ u := by
        have hu_unit : IsUnit (algebraMap RInf R (u : RInf)) := IsLocalization.map_units R u
        apply mul_right_cancel₀ hu_unit.ne_zero
        have h1 : algebraMap RInf R (X (varY (N - 1))) - r =
            algebraMap RInf R b * IsLocalization.mk' R c u := hq
        have h2 : r * algebraMap RInf R (u : RInf) =
            algebraMap RInf R (X (varY (N - 1))) * algebraMap RInf R (u : RInf) -
              algebraMap RInf R b * (IsLocalization.mk' R c u * algebraMap RInf R (u : RInf)) := by
          linear_combination -h1 * algebraMap RInf R (u : RInf)
        rw [IsLocalization.mk'_spec R r₀ u, h2, IsLocalization.mk'_spec R c u,
          ← map_mul, ← map_mul, ← map_sub]
        congr 1
        dsimp only [r₀]; ring
      by_cases hr0 : r₀ = 0
      · -- `b * c = u * X yV` implies `b ∣ u`
        have hb_dvd : b ∣ (u : RInf) * X (varY (N - 1)) := ⟨c, by linear_combination hr0⟩
        have hyV_irr : Irreducible (X (varY (N - 1)) : RInf) := by
          have h1 : Irreducible (Polynomial.X : Polynomial (MvPolynomial {w : V // w ≠ varY (N - 1)} ℚ)) :=
            Polynomial.irreducible_X
          rw [← splitVar_X_self (varY (N - 1))] at h1
          exact (MulEquiv.irreducible_iff (splitVar (varY (N - 1))).toMulEquiv).mp h1
        have hnot_y_b : ¬ X (varY (N - 1)) ∣ b := fun h => by
          have hmem : varY (N - 1) ∈ b.vars :=
            vars_subset_of_dvd h hb0 (by rw [MvPolynomial.vars_X]; exact Finset.mem_singleton_self _)
          have hle := stage_le_maxStage hmem
          dsimp [varY] at hle; omega
        have hb_dvd_u : b ∣ (u : RInf) := by
          rcases hb_dvd with ⟨k, hk⟩
          have hy_prime : Prime (X (varY (N - 1)) : RInf) :=
            UniqueFactorizationMonoid.irreducible_iff_prime.mp hyV_irr
          have hy_dvd : X (varY (N - 1)) ∣ b * k := ⟨(u : RInf), by linear_combination -hk⟩
          have hy_k : X (varY (N - 1)) ∣ k := (hy_prime.dvd_or_dvd hy_dvd).resolve_left hnot_y_b
          rcases hy_k with ⟨k', rfl⟩
          refine ⟨k', ?_⟩
          exact mul_right_cancel₀ hyV_irr.ne_zero (by linear_combination hk)
        have hle := phi_le_of_dvd hb_dvd_u u.2.1
        rw [u.2.2] at hle
        omega
      · have hr_ne : r ≠ 0 := by
          rw [hr_eq]
          intro h0
          rcases (IsLocalization.mk'_eq_zero_iff r₀ u).mp h0 with ⟨d, hd⟩
          exact hr0 ((mul_eq_zero.mp hd).resolve_left d.2.1)
        have hphi_r := ih r hr_ne hr_mem
        rw [hr_eq, phiLoc_mk'] at hphi_r
        exact no_small_rem hb0 hb_clean hb_big hN_b hN_n _ (u : RInf) c r₀
          u.2.1 u.2.2 hr0 hphi_r.1 hphi_r.2 rfl le_rfl

lemma isEmpty_euclideanNormNat_R : IsEmpty (EuclideanNormNat R) := by
  refine ⟨fun h => ?_⟩
  let tR : R := algebraMap RInf R (X varT)
  have ht_irr : Irreducible (X varT : RInf) := by
    have h1 : Irreducible (Polynomial.X : Polynomial (MvPolynomial {w : V // w ≠ varT} ℚ)) :=
      Polynomial.irreducible_X
    rw [← splitVar_X_self varT] at h1
    exact (MulEquiv.irreducible_iff (splitVar varT).toMulEquiv).mp h1
  have ht0 : tR ≠ 0 := fun h0 =>
    ht_irr.ne_zero (algebraMap_R_injective (h0.trans (map_zero (algebraMap RInf R)).symm))
  have hmem := mem_motzkin_of_euclideanNormNat h tR
  have hbound := phiLoc_le_of_mem_motzkin (h.norm tR) tR ht0 hmem
  rw [phiLoc_algebraMap, phi_irreducible ht_irr, primeWeight_varT] at hbound
  exact Nat.one_ne_zero hbound.1

end NoNatNorm

end FateX85

/--
There exists a transfinite Euclidean domain such that it cannot be given a Euclidean norm taking value in \(\mathbb{N}\).-/
theorem exist_euclideanDomain_not_norm_nat :
    ∃ (R : Type) (_ : EuclideanDomain R), IsEmpty (EuclideanNormNat R) :=
  ⟨FateX85.R, FateX85.instEuclideanDomainR, FateX85.isEmpty_euclideanNormNat_R⟩
