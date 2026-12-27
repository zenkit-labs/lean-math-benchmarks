import Mathlib

namespace FateX25

noncomputable section

abbrev F2 := ZMod 2
abbrev RF := RatFunc F2

private lemma char2_add_self {A : Type*} [CommRing A] [Algebra F2 A] (x : A) : x + x = 0 := by
  have h2 : (2 : A) = 0 := by
    have h := map_natCast (algebraMap F2 A) 2
    have h0 : ((2 : ℕ) : F2) = 0 := by decide
    rw [h0, map_zero] at h
    exact h.symm
  calc x + x = (2 : A) * x := by ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private lemma char2_sub_eq_add {A : Type*} [CommRing A] [Algebra F2 A] (x y : A) : x - y = x + y := by
  have h := char2_add_self y
  have hneg : -y = y := eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -h)
  rw [sub_eq_add_neg, hneg]

private lemma ringEquiv_commutes_F2 (φ : RF ≃+* RF) (c : F2) :
    φ (algebraMap F2 RF c) = algebraMap F2 RF c := by
  fin_cases c <;> simp

def ringAutEquivAlgAut : (RF ≃+* RF) ≃* (RF ≃ₐ[F2] RF) where
  toFun φ := { φ with commutes' := ringEquiv_commutes_F2 φ }
  invFun φ := φ.toRingEquiv
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

private lemma algHom_apply_algebraMap_poly {L : Type*} [Field L] [Algebra F2 L]
    (f : RF →ₐ[F2] L) (p : Polynomial F2) :
    f (algebraMap (Polynomial F2) RF p) = Polynomial.aeval (f RatFunc.X) p := by
  induction p using Polynomial.induction_on' with
  | h_add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | h_monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C,
      AlgHom.commutes, Polynomial.aeval_C, Polynomial.aeval_X]

private lemma algHom_ext_X {L : Type*} [Field L] [Algebra F2 L]
    (f g : RF →ₐ[F2] L) (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  ext x
  induction x using RatFunc.induction_on with
  | f p q _ =>
    rw [map_div₀, map_div₀, algHom_apply_algebraMap_poly, algHom_apply_algebraMap_poly,
      algHom_apply_algebraMap_poly, algHom_apply_algebraMap_poly, hX]

private lemma algEquiv_ext_X (f g : RF ≃ₐ[F2] RF) (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  have h := algHom_ext_X f.toAlgHom g.toAlgHom hX
  ext x
  exact AlgHom.congr_fun h x

private lemma X_ne_zero : (RatFunc.X : RF) ≠ 0 := by
  rw [← RatFunc.algebraMap_X]
  exact RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero

private lemma X_add_one_ne_zero : (RatFunc.X + 1 : RF) ≠ 0 := by
  have h : (RatFunc.X + 1 : RF) = algebraMap (Polynomial F2) RF (Polynomial.X + 1) := by
    simp [RatFunc.algebraMap_X]
  rw [h]
  apply RatFunc.algebraMap_ne_zero
  intro h0
  have h1 := congr_arg (fun p => p.coeff 1) h0
  simp [Polynomial.coeff_one] at h1

private lemma poly_X_ne_one : (Polynomial.X : Polynomial F2) ≠ 1 := by
  intro h
  have h1 := congr_arg (fun p => p.coeff 1) h
  simp [Polynomial.coeff_one] at h1

-- Generator α : t ↦ t + 1
private def autAlpha : RF ≃ₐ[F2] RF :=
  AlgEquiv.ofAlgHom (RatFunc.laurent (1 : F2)) (RatFunc.laurent (1 : F2))
    (by
      apply algHom_ext_X
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        RatFunc.laurent_X, map_add, map_one]
      rw [add_assoc, char2_add_self (1 : RF), add_zero])
    (by
      apply algHom_ext_X
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        RatFunc.laurent_X, map_add, map_one]
      rw [add_assoc, char2_add_self (1 : RF), add_zero])

private lemma autAlpha_X : autAlpha RatFunc.X = RatFunc.X + 1 := by
  change RatFunc.laurent (1 : F2) RatFunc.X = RatFunc.X + 1
  simp [RatFunc.laurent_X]

private lemma poly_as_sum_range_of_le {K : Type*} [CommSemiring K]
    (P : Polynomial K) {m : ℕ} (hm : P.natDegree ≤ m) :
    P = ∑ k ∈ Finset.range (m + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
  ext n
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n ≤ m
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [Ne.symm hbn]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≠ n := by have := Finset.mem_range.mp hb; omega
    simp [hbn.symm]

-- Generator β : t ↦ t⁻¹
private lemma aeval_X_inv_ne_zero {p : Polynomial F2} (hp : p ≠ 0) :
    Polynomial.aeval (RatFunc.X⁻¹ : RF) p ≠ 0 := by
  intro h0
  let rev : Polynomial F2 :=
    ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (p.natDegree - i)
  have hrev_eq : algebraMap (Polynomial F2) RF rev =
      RatFunc.X ^ p.natDegree * Polynomial.aeval (RatFunc.X⁻¹ : RF) p := by
    have hsum := poly_as_sum_range_of_le p le_rfl
    conv_rhs => arg 2; rw [hsum]
    simp only [rev, map_sum, Finset.mul_sum, map_mul, map_pow, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, Polynomial.aeval_C, Polynomial.aeval_X]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmul : (RatFunc.X : RF) ^ p.natDegree * (RatFunc.X⁻¹ : RF) ^ i = (RatFunc.X : RF) ^ (p.natDegree - i) := by
      have h1 : (RatFunc.X : RF) ^ p.natDegree = (RatFunc.X : RF) ^ (p.natDegree - i) * (RatFunc.X : RF) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ X_ne_zero, one_pow, mul_one]
    calc algebraMap F2 RF (p.coeff i) * RatFunc.X ^ (p.natDegree - i)
        = algebraMap F2 RF (p.coeff i) * (RatFunc.X ^ p.natDegree * (RatFunc.X⁻¹ : RF) ^ i) := by rw [hmul]
      _ = RatFunc.X ^ p.natDegree * (algebraMap F2 RF (p.coeff i) * (RatFunc.X⁻¹ : RF) ^ i) := by ring
  rw [h0, mul_zero, ← map_zero (algebraMap (Polynomial F2) RF)] at hrev_eq
  have hrev0 : rev = 0 := RatFunc.algebraMap_injective F2 hrev_eq
  have hc0 : rev.coeff 0 = p.leadingCoeff := by
    simp only [rev, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single p.natDegree]
    · simp only [Nat.sub_self, ↓reduceIte, mul_one, Polynomial.leadingCoeff]
    · intro b hb hne
      have hle : b ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hpos : p.natDegree - b ≠ 0 := by omega
      simp only [if_neg (Ne.symm hpos), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  rw [hrev0, Polynomial.coeff_zero] at hc0
  exact Polynomial.leadingCoeff_ne_zero.mpr hp hc0.symm

private def autBetaHom : RF →ₐ[F2] RF :=
  RatFunc.liftAlgHom (Polynomial.aeval (RatFunc.X⁻¹ : RF)) (by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact aeval_X_inv_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hp))

private lemma autBetaHom_X : autBetaHom RatFunc.X = RatFunc.X⁻¹ := by
  have h : (RatFunc.X : RF) = algebraMap (Polynomial F2) RF Polynomial.X / algebraMap (Polynomial F2) RF 1 := by
    simp [RatFunc.algebraMap_X]
  rw [h, autBetaHom, RatFunc.liftAlgHom_apply_div]
  simp

private def autBeta : RF ≃ₐ[F2] RF :=
  AlgEquiv.ofAlgHom autBetaHom autBetaHom
    (by
      apply algHom_ext_X
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        autBetaHom_X, map_inv₀, inv_inv])
    (by
      apply algHom_ext_X
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        autBetaHom_X, map_inv₀, inv_inv])

private lemma autBeta_X : autBeta RatFunc.X = RatFunc.X⁻¹ := autBetaHom_X

-- Degree bound via splitting homEval over an arbitrary algebraically closed field C
private def homEval {K : Type*} [CommRing K] (m : ℕ) (P p q : Polynomial K) : Polynomial K :=
  ∑ k ∈ Finset.range (m + 1), Polynomial.C (P.coeff k) * p ^ k * q ^ (m - k)

private lemma map_homEval {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (m : ℕ) (P p q : Polynomial K) :
    (homEval m P p q).map f = homEval m (P.map f) (p.map f) (q.map f) := by
  simp only [homEval, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.coeff_map]

private lemma algebraMap_homEval {K : Type*} [Field K]
    (m : ℕ) (P p q : Polynomial K) (hdeg : P.natDegree ≤ m) (hq : q ≠ 0) :
    algebraMap (Polynomial K) (RatFunc K) (homEval m P p q) =
      (algebraMap (Polynomial K) (RatFunc K) q) ^ m *
        Polynomial.aeval (algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q) P := by
  have hP := poly_as_sum_range_of_le P hdeg
  conv_rhs => rw [hP]
  rw [map_sum, Finset.mul_sum]
  simp only [homEval, map_sum, map_mul, map_pow, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    Polynomial.aeval_C, Polynomial.aeval_X]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqRF : algebraMap (Polynomial K) (RatFunc K) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hpow : (algebraMap (Polynomial K) (RatFunc K) q) ^ m *
      (algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q) ^ k =
      (algebraMap (Polynomial K) (RatFunc K) p) ^ k * (algebraMap (Polynomial K) (RatFunc K) q) ^ (m - k) := by
    rw [div_pow]
    have hsplit : (algebraMap (Polynomial K) (RatFunc K) q) ^ m =
        (algebraMap (Polynomial K) (RatFunc K) q) ^ (m - k) * (algebraMap (Polynomial K) (RatFunc K) q) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [hsplit]
    field_simp [hqRF]
    ring
  calc algebraMap K (RatFunc K) (P.coeff k) * algebraMap (Polynomial K) (RatFunc K) p ^ k *
        algebraMap (Polynomial K) (RatFunc K) q ^ (m - k)
      = algebraMap K (RatFunc K) (P.coeff k) *
        (algebraMap (Polynomial K) (RatFunc K) p ^ k * algebraMap (Polynomial K) (RatFunc K) q ^ (m - k)) := by ring
    _ = algebraMap K (RatFunc K) (P.coeff k) *
        ((algebraMap (Polynomial K) (RatFunc K) q) ^ m *
          (algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q) ^ k) := by rw [← hpow]
    _ = algebraMap (Polynomial K) (RatFunc K) q ^ m *
        (algebraMap K (RatFunc K) (P.coeff k) *
          (algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q) ^ k) := by ring

private lemma homEval_eq_prod_roots {C : Type*} [Field C] [IsAlgClosed C]
    (m : ℕ) (P p q : Polynomial C) (hdeg : P.natDegree ≤ m) (hq : q ≠ 0) :
    homEval m P p q =
      Polynomial.C P.leadingCoeff * q ^ (m - P.natDegree) *
        (P.roots.map (fun r => p - Polynomial.C r * q)).prod := by
  apply RatFunc.algebraMap_injective C
  rw [algebraMap_homEval m P p q hdeg hq]
  have hsplits := IsAlgClosed.splits P
  have hPprod : P = Polynomial.C P.leadingCoeff * (P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
    Polynomial.eq_prod_roots_of_splits_id hsplits
  have hcard : P.roots.card = P.natDegree := Polynomial.splits_iff_card_roots.mp hsplits
  have hqRF : algebraMap (Polynomial C) (RatFunc C) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  conv_lhs => rw [hPprod]
  simp only [map_mul, map_pow, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    Polynomial.aeval_C, map_multiset_prod]
  have hsplit : (algebraMap (Polynomial C) (RatFunc C) q) ^ m =
      (algebraMap (Polynomial C) (RatFunc C) q) ^ (m - P.natDegree) *
      (algebraMap (Polynomial C) (RatFunc C) q) ^ P.roots.card := by
    rw [hcard, ← pow_add, Nat.sub_add_cancel hdeg]
  rw [hsplit]
  have hprod_mul : ∀ s : Multiset C,
      (algebraMap (Polynomial C) (RatFunc C) q) ^ s.card *
        (s.map (fun r => Polynomial.aeval (algebraMap (Polynomial C) (RatFunc C) p / algebraMap (Polynomial C) (RatFunc C) q)
          (Polynomial.X - Polynomial.C r))).prod =
      (s.map (fun r => algebraMap (Polynomial C) (RatFunc C) (p - Polynomial.C r * q))).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
      rw [mul_assoc, ← mul_assoc (algebraMap (Polynomial C) (RatFunc C) q ^ s.card),
        mul_comm (algebraMap (Polynomial C) (RatFunc C) q ^ s.card), mul_assoc, ih, ← mul_assoc]
      congr 1
      simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, RatFunc.algebraMap_C,
        ← RatFunc.algebraMap_eq_C]
      field_simp [hqRF]
      ring
  have hrew : (P.roots.map (fun r => Polynomial.X - Polynomial.C r)).map
      (Polynomial.aeval (algebraMap (Polynomial C) (RatFunc C) p / algebraMap (Polynomial C) (RatFunc C) q)) =
      P.roots.map (fun r => Polynomial.aeval (algebraMap (Polynomial C) (RatFunc C) p / algebraMap (Polynomial C) (RatFunc C) q)
        (Polynomial.X - Polynomial.C r)) := by
    rw [Multiset.map_map]; rfl
  have hrew2 : (P.roots.map (fun r => p - Polynomial.C r * q)).map (algebraMap (Polynomial C) (RatFunc C)) =
      P.roots.map (fun r => algebraMap (Polynomial C) (RatFunc C) (p - Polynomial.C r * q)) := by
    rw [Multiset.map_map]; rfl
  rw [hrew, hrew2]
  calc (algebraMap (Polynomial C) (RatFunc C) q ^ (m - P.natDegree) *
        algebraMap (Polynomial C) (RatFunc C) q ^ P.roots.card) *
        (algebraMap C (RatFunc C) P.leadingCoeff *
          (P.roots.map (fun r => Polynomial.aeval (algebraMap (Polynomial C) (RatFunc C) p / algebraMap (Polynomial C) (RatFunc C) q)
            (Polynomial.X - Polynomial.C r))).prod)
      = algebraMap C (RatFunc C) P.leadingCoeff *
        algebraMap (Polynomial C) (RatFunc C) q ^ (m - P.natDegree) *
        (algebraMap (Polynomial C) (RatFunc C) q ^ P.roots.card *
          (P.roots.map (fun r => Polynomial.aeval (algebraMap (Polynomial C) (RatFunc C) p / algebraMap (Polynomial C) (RatFunc C) q)
            (Polynomial.X - Polynomial.C r))).prod) := by ring
    _ = algebraMap C (RatFunc C) P.leadingCoeff *
        algebraMap (Polynomial C) (RatFunc C) q ^ (m - P.natDegree) *
        (P.roots.map (fun r => algebraMap (Polynomial C) (RatFunc C) (p - Polynomial.C r * q))).prod := by
      rw [hprod_mul]

-- Polymorphic algebraically closed degree-bound lemma (avoids unfolding AlgebraicClosure F2!)
private lemma deg_le_one_of_algClosed {C : Type*} [Field C] [IsAlgClosed C]
    {AC BC pC qC : Polynomial C}
    (hAC_ne0 : AC ≠ 0) (hBC_ne0 : BC ≠ 0) (hqC_ne0 : qC ≠ 0)
    (hcop_pqC : IsCoprime pC qC) (hcop_ABC : IsCoprime AC BC)
    (hhomC_eq : homEval (max AC.natDegree BC.natDegree) AC pC qC =
      Polynomial.X * homEval (max AC.natDegree BC.natDegree) BC pC qC)
    (hhomBC_ne0 : homEval (max AC.natDegree BC.natDegree) BC pC qC ≠ 0) :
    pC.natDegree ≤ 1 ∧ qC.natDegree ≤ 1 := by
  let m := max AC.natDegree BC.natDegree
  have hAm : AC.natDegree ≤ m := le_max_left _ _
  have hBm : BC.natDegree ≤ m := le_max_right _ _
  have hprodA := homEval_eq_prod_roots m AC pC qC hAm hqC_ne0
  have hprodB := homEval_eq_prod_roots m BC pC qC hBm hqC_ne0
  have hdegB0 : (homEval m BC pC qC).natDegree = 0 := by
    by_contra hdeg_ne
    have hdeg_pos : (homEval m BC pC qC).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hhomBC_ne0]
      intro h0
      exact hdeg_ne (WithBot.coe_eq_coe.mp h0)
    obtain ⟨z, hzB⟩ := IsAlgClosed.exists_root _ hdeg_pos
    have hzA : (homEval m AC pC qC).IsRoot z := by
      rw [Polynomial.IsRoot.def, hhomC_eq, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hzB, mul_zero]
    rw [Polynomial.IsRoot.def, hprodB] at hzB
    rw [Polynomial.IsRoot.def, hprodA] at hzA
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_sub] at hzB hzA
    have hlcA : AC.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hAC_ne0
    have hlcB : BC.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hBC_ne0
    by_cases hqz : qC.eval z = 0
    · have hpz : pC.eval z ≠ 0 := by
        intro hp0
        obtain ⟨u, v, huv⟩ := hcop_pqC
        have h1 := congr_arg (Polynomial.eval z) huv
        simp [hp0, hqz] at h1
      have hprod_ne : ∀ s : Multiset C, (s.map (fun r => pC.eval z - r * qC.eval z)).prod ≠ 0 := by
        intro s h0
        rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨r, _, hr⟩
        simp [hqz] at hr
        exact hpz hr
      have hqpowA : (qC.eval z) ^ (m - AC.natDegree) = 0 := by
        rcases mul_eq_zero.mp hzA with h1 | h2
        · exact (mul_eq_zero.mp h1).resolve_left hlcA
        · exact absurd h2 (hprod_ne AC.roots)
      have hqpowB : (qC.eval z) ^ (m - BC.natDegree) = 0 := by
        rcases mul_eq_zero.mp hzB with h1 | h2
        · exact (mul_eq_zero.mp h1).resolve_left hlcB
        · exact absurd h2 (hprod_ne BC.roots)
      have hA_lt : AC.natDegree < m := by
        by_contra hge
        have h0 : m - AC.natDegree = 0 := by omega
        rw [h0, pow_zero] at hqpowA; exact one_ne_zero hqpowA
      have hB_lt : BC.natDegree < m := by
        by_contra hge
        have h0 : m - BC.natDegree = 0 := by omega
        rw [h0, pow_zero] at hqpowB; exact one_ne_zero hqpowB
      exact lt_irrefl m (max_lt hA_lt hB_lt)
    · have hprodA0 : (AC.roots.map (fun r => pC.eval z - r * qC.eval z)).prod = 0 := by
        rcases mul_eq_zero.mp hzA with h1 | h2
        · exact absurd ((mul_eq_zero.mp h1).resolve_left hlcA) (pow_ne_zero _ hqz)
        · exact h2
      have hprodB0 : (BC.roots.map (fun r => pC.eval z - r * qC.eval z)).prod = 0 := by
        rcases mul_eq_zero.mp hzB with h1 | h2
        · exact absurd ((mul_eq_zero.mp h1).resolve_left hlcB) (pow_ne_zero _ hqz)
        · exact h2
      obtain ⟨rA, hrA_mem, hrA_eq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprodA0)
      obtain ⟨rB, hrB_mem, hrB_eq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprodB0)
      have hrA_val : rA = pC.eval z / qC.eval z :=
        (eq_div_iff hqz).mpr (sub_eq_zero.mp hrA_eq).symm
      have hrB_val : rB = pC.eval z / qC.eval z :=
        (eq_div_iff hqz).mpr (sub_eq_zero.mp hrB_eq).symm
      have hrootA : AC.eval (pC.eval z / qC.eval z) = 0 := by
        rw [← hrA_val]; exact (Polynomial.mem_roots hAC_ne0).mp hrA_mem
      have hrootB : BC.eval (pC.eval z / qC.eval z) = 0 := by
        rw [← hrB_val]; exact (Polynomial.mem_roots hBC_ne0).mp hrB_mem
      obtain ⟨u, v, huv⟩ := hcop_ABC
      have h1 := congr_arg (Polynomial.eval (pC.eval z / qC.eval z)) huv
      simp [hrootA, hrootB] at h1
  have hdegA1 : (homEval m AC pC qC).natDegree = 1 := by
    rw [hhomC_eq, Polynomial.natDegree_X_mul hhomBC_ne0, hdegB0]
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    have h0 : homEval m AC pC qC = Polynomial.C (AC.coeff 0) := by
      simp [homEval, hm_eq0]
    rw [h0, Polynomial.natDegree_C] at hdegA1
    omega
  have hex_deg0 : ∃ α β : C, (α ≠ 0 ∨ β ≠ 0) ∧
      (Polynomial.C α * pC + Polynomial.C β * qC).natDegree = 0 := by
    have hdvd_deg0 : ∀ f : Polynomial C, f ∣ homEval m BC pC qC → f.natDegree = 0 := by
      intro f ⟨g, hfg⟩
      have hf0 : f ≠ 0 := fun h0 => hhomBC_ne0 (by rw [hfg, h0, zero_mul])
      have hg0 : g ≠ 0 := fun h0 => hhomBC_ne0 (by rw [hfg, h0, mul_zero])
      have := congr_arg Polynomial.natDegree hfg
      rw [hdegB0, Polynomial.natDegree_mul hf0 hg0] at this
      omega
    by_cases hlt : BC.natDegree < m
    · refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
      simp only [map_zero, zero_mul, map_one, one_mul, zero_add]
      apply hdvd_deg0
      rw [hprodB]
      have hqdvd : qC ∣ qC ^ (m - BC.natDegree) := dvd_pow_self qC (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqdvd _) _
    · have hBpos : 0 < BC.roots.card := by
        rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits BC)]
        omega
      obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hBpos
      refine ⟨1, -r, Or.inl one_ne_zero, ?_⟩
      have hrew : Polynomial.C (1 : C) * pC + Polynomial.C (-r) * qC = pC - Polynomial.C r * qC := by
        simp [sub_eq_add_neg]
      rw [hrew]
      apply hdvd_deg0
      rw [hprodB]
      exact dvd_mul_of_dvd_right (Multiset.dvd_prod (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)) _
  have hex_deg1 : ∃ γ δ : C, (Polynomial.C γ * pC + Polynomial.C δ * qC).natDegree = 1 := by
    have hhomAC_ne0 : homEval m AC pC qC ≠ 0 := by
      rw [hhomC_eq]; exact mul_ne_zero Polynomial.X_ne_zero hhomBC_ne0
    have hprod_ne : ∀ (a b : Polynomial C), a * b = homEval m AC pC qC → a ≠ 0 ∧ b ≠ 0 := by
      intro a b hab
      exact ⟨fun h0 => hhomAC_ne0 (by rw [← hab, h0, zero_mul]),
             fun h0 => hhomAC_ne0 (by rw [← hab, h0, mul_zero])⟩
    have h1 := hprod_ne _ _ hprodA.symm
    have hqpow_ne : qC ^ (m - AC.natDegree) ≠ 0 := pow_ne_zero _ hqC_ne0
    have hroots_ne : (AC.roots.map (fun r => pC - Polynomial.C r * qC)).prod ≠ 0 := h1.2
    have hsum_deg : (m - AC.natDegree) * qC.natDegree +
        (AC.roots.map (fun r => pC - Polynomial.C r * qC)).prod.natDegree = 1 := by
      have hd := congr_arg Polynomial.natDegree hprodA
      rw [hdegA1, Polynomial.natDegree_mul h1.1 h1.2,
        Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hAC_ne0)) hqpow_ne,
        Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow] at hd
      exact hd.symm
    by_cases hq1 : (m - AC.natDegree) * qC.natDegree = 1
    · exact ⟨0, 1, by simpa using (mul_eq_one.mp hq1).2⟩
    · have hprod1 : (AC.roots.map (fun r => pC - Polynomial.C r * qC)).prod.natDegree = 1 := by omega
      have hfactor : ∀ s : Multiset (Polynomial C), s.prod ≠ 0 → s.prod.natDegree = 1 →
          ∃ f ∈ s, f.natDegree = 1 := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _ h0; simp at h0
        | cons f s ih =>
          intro hne hdeg
          rw [Multiset.prod_cons] at hne hdeg
          have hf0 : f ≠ 0 := left_ne_zero_of_mul hne
          have hs0 : s.prod ≠ 0 := right_ne_zero_of_mul hne
          rw [Polynomial.natDegree_mul hf0 hs0] at hdeg
          by_cases hf1 : f.natDegree = 1
          · exact ⟨f, Multiset.mem_cons_self _ _, hf1⟩
          · obtain ⟨g, hg, hg1⟩ := ih hs0 (by omega)
            exact ⟨g, Multiset.mem_cons_of_mem hg, hg1⟩
      obtain ⟨f, hf_mem, hf1⟩ := hfactor _ hroots_ne hprod1
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hf_mem
      refine ⟨1, -r, ?_⟩
      simpa [sub_eq_add_neg] using hf1
  obtain ⟨α, β, hαβ, hdeg_L0⟩ := hex_deg0
  obtain ⟨γ, δ, hdeg_L1⟩ := hex_deg1
  let L0 := Polynomial.C α * pC + Polynomial.C β * qC
  let L1 := Polynomial.C γ * pC + Polynomial.C δ * qC
  have hL0_deg : L0.natDegree = 0 := hdeg_L0
  have hL1_deg : L1.natDegree = 1 := hdeg_L1
  have hdet : α * δ - β * γ ≠ 0 := by
    intro hdet0
    have hL1_le0 : L1.natDegree ≤ 0 := by
      rcases hαβ with hα0 | hβ0
      · have hδ : γ / α * β = δ := by
          rw [div_mul_eq_mul_div, div_eq_iff hα0]
          linear_combination -hdet0
        have hγ : γ / α * α = γ := div_mul_cancel₀ γ hα0
        have hL1 : L1 = Polynomial.C (γ / α) * L0 := by
          simp only [L0, L1, mul_add, ← mul_assoc, ← map_mul, hγ, hδ]
        rw [hL1]
        exact le_trans Polynomial.natDegree_mul_le (by simp [hL0_deg])
      · have hγ : δ / β * α = γ := by
          rw [div_mul_eq_mul_div, div_eq_iff hβ0]
          linear_combination hdet0
        have hδ : δ / β * β = δ := div_mul_cancel₀ δ hβ0
        have hL1 : L1 = Polynomial.C (δ / β) * L0 := by
          simp only [L0, L1, mul_add, ← mul_assoc, ← map_mul, hγ, hδ]
        rw [hL1]
        exact le_trans Polynomial.natDegree_mul_le (by simp [hL0_deg])
    omega
  have hp_eq : Polynomial.C (α * δ - β * γ) * pC = Polynomial.C δ * L0 - Polynomial.C β * L1 := by
    simp only [L0, L1, map_sub, map_mul]; ring
  have hq_eq : Polynomial.C (α * δ - β * γ) * qC = Polynomial.C α * L1 - Polynomial.C γ * L0 := by
    simp only [L0, L1, map_sub, map_mul]; ring
  have hdeg_pC : pC.natDegree ≤ 1 := by
    rw [← Polynomial.natDegree_C_mul hdet, hp_eq]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le (by simp [hL0_deg])
    · exact le_trans Polynomial.natDegree_mul_le (by simp [hL1_deg])
  have hdeg_qC : qC.natDegree ≤ 1 := by
    rw [← Polynomial.natDegree_C_mul hdet, hq_eq]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le (by simp [hL1_deg])
    · exact le_trans Polynomial.natDegree_mul_le (by simp [hL0_deg])
  exact ⟨hdeg_pC, hdeg_qC⟩

private lemma aut_num_denom_natDegree_le_one (φ : RF ≃ₐ[F2] RF) :
    (φ RatFunc.X).num.natDegree ≤ 1 ∧ (φ RatFunc.X).denom.natDegree ≤ 1 := by
  let p := (φ RatFunc.X).num
  let q := (φ RatFunc.X).denom
  let A := (φ.symm RatFunc.X).num
  let B := (φ.symm RatFunc.X).denom
  have hq : q ≠ 0 := RatFunc.denom_ne_zero _
  have hB : B ≠ 0 := RatFunc.denom_ne_zero _
  have hφX_ne0 : φ RatFunc.X ≠ 0 := fun h0 => X_ne_zero (φ.injective (h0.trans (map_zero φ).symm))
  have hφsX_ne0 : φ.symm RatFunc.X ≠ 0 := fun h0 => X_ne_zero (φ.symm.injective (h0.trans (map_zero φ.symm).symm))
  have hp : p ≠ 0 := mt RatFunc.num_eq_zero_iff.mp hφX_ne0
  have hA : A ≠ 0 := mt RatFunc.num_eq_zero_iff.mp hφsX_ne0
  have hcop_pq : IsCoprime p q := RatFunc.isCoprime_num_denom _
  have hcop_AB : IsCoprime A B := RatFunc.isCoprime_num_denom _
  have hφ_poly : ∀ r : Polynomial F2, φ (algebraMap (Polynomial F2) RF r) = Polynomial.aeval (φ RatFunc.X) r :=
    fun r => algHom_apply_algebraMap_poly φ.toAlgHom r
  let m := max A.natDegree B.natDegree
  have hAm : A.natDegree ≤ m := le_max_left _ _
  have hBm : B.natDegree ≤ m := le_max_right _ _
  have hhom_eq : homEval m A p q = Polynomial.X * homEval m B p q := by
    apply RatFunc.algebraMap_injective F2
    rw [map_mul, RatFunc.algebraMap_X,
      algebraMap_homEval m A p q hAm hq, algebraMap_homEval m B p q hBm hq]
    have hpq : algebraMap (Polynomial F2) RF p / algebraMap (Polynomial F2) RF q = φ RatFunc.X :=
      RatFunc.num_div_denom _
    rw [hpq, ← hφ_poly A, ← hφ_poly B]
    have hAB_div : algebraMap (Polynomial F2) RF A / algebraMap (Polynomial F2) RF B = φ.symm RatFunc.X :=
      RatFunc.num_div_denom _
    have hφAB : φ (algebraMap (Polynomial F2) RF A) / φ (algebraMap (Polynomial F2) RF B) = RatFunc.X := by
      rw [← map_div₀, hAB_div, φ.apply_symm_apply]
    have hφB_ne0 : φ (algebraMap (Polynomial F2) RF B) ≠ 0 :=
      fun h0 => RatFunc.algebraMap_ne_zero hB (φ.injective (h0.trans (map_zero φ).symm))
    have hφA_eq : φ (algebraMap (Polynomial F2) RF A) = RatFunc.X * φ (algebraMap (Polynomial F2) RF B) :=
      (div_eq_iff hφB_ne0).mp hφAB
    rw [hφA_eq]; ring
  have hhomB_ne0 : homEval m B p q ≠ 0 := by
    intro h0
    have h1 := congr_arg (algebraMap (Polynomial F2) RF) h0
    rw [map_zero, algebraMap_homEval m B p q hBm hq, RatFunc.num_div_denom, ← hφ_poly B] at h1
    rcases mul_eq_zero.mp h1 with hq0 | hB0
    · exact pow_ne_zero m (RatFunc.algebraMap_ne_zero hq) hq0
    · exact RatFunc.algebraMap_ne_zero hB (φ.injective (hB0.trans (map_zero φ).symm))
  let i : F2 →+* AlgebraicClosure F2 := algebraMap F2 (AlgebraicClosure F2)
  have hi_inj : Function.Injective i := i.injective
  have hpC_deg : (p.map i).natDegree = p.natDegree := Polynomial.natDegree_map_eq_of_injective hi_inj _
  have hqC_deg : (q.map i).natDegree = q.natDegree := Polynomial.natDegree_map_eq_of_injective hi_inj _
  have hAC_deg : (A.map i).natDegree = A.natDegree := Polynomial.natDegree_map_eq_of_injective hi_inj _
  have hBC_deg : (B.map i).natDegree = B.natDegree := Polynomial.natDegree_map_eq_of_injective hi_inj _
  have hm_eq : max (A.map i).natDegree (B.map i).natDegree = m := by rw [hAC_deg, hBC_deg]
  have hres := deg_le_one_of_algClosed
    (AC := A.map i) (BC := B.map i) (pC := p.map i) (qC := q.map i)
    (Polynomial.map_ne_zero hA) (Polynomial.map_ne_zero hB) (Polynomial.map_ne_zero hq)
    (hcop_pq.map (Polynomial.mapRingHom i)) (hcop_AB.map (Polynomial.mapRingHom i))
    (by rw [hm_eq]; have := congr_arg (Polynomial.map i) hhom_eq; simpa [map_homEval] using this)
    (by rw [hm_eq, ← map_homEval]; exact Polynomial.map_ne_zero hhomB_ne0)
  rw [hpC_deg, hqC_deg] at hres
  exact hres

private lemma poly_F2_deg_le_one_cases (r : Polynomial F2) (hr : r.natDegree ≤ 1) :
    r = 0 ∨ r = 1 ∨ r = Polynomial.X ∨ r = Polynomial.X + 1 := by
  have hsum : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    have h1 := poly_as_sum_range_of_le r hr
    simp [Finset.sum_range_succ] at h1
    exact h1
  generalize hc0 : r.coeff 0 = c0 at hsum
  generalize hc1 : r.coeff 1 = c1 at hsum
  fin_cases c0 <;> fin_cases c1 <;> simp at hsum
  · exact Or.inl hsum
  · exact Or.inr (Or.inr (Or.inl hsum))
  · exact Or.inr (Or.inl hsum)
  · exact Or.inr (Or.inr (Or.inr (by rw [hsum, add_comm])))

private lemma aut_cases (φ : RF ≃ₐ[F2] RF) :
    φ = 1 ∨ φ = autAlpha ∨ φ = autBeta ∨
    φ = autAlpha * autBeta ∨ φ = autBeta * autAlpha ∨ φ = autAlpha * autBeta * autAlpha := by
  obtain ⟨hp_deg, hq_deg⟩ := aut_num_denom_natDegree_le_one φ
  have hq_ne0 : (φ RatFunc.X).denom ≠ 0 := RatFunc.denom_ne_zero _
  have hφX_ne0 : φ RatFunc.X ≠ 0 := fun h0 => X_ne_zero (φ.injective (h0.trans (map_zero φ).symm))
  have hφX_ne1 : φ RatFunc.X ≠ 1 := by
    intro h1
    have hX1 : (RatFunc.X : RF) = 1 := φ.injective (h1.trans (map_one φ).symm)
    rw [← RatFunc.algebraMap_X, ← map_one (algebraMap (Polynomial F2) RF)] at hX1
    exact poly_X_ne_one (RatFunc.algebraMap_injective F2 hX1)
  have hp_ne0 : (φ RatFunc.X).num ≠ 0 := mt RatFunc.num_eq_zero_iff.mp hφX_ne0
  have hdiv : φ RatFunc.X =
      algebraMap (Polynomial F2) RF (φ RatFunc.X).num / algebraMap (Polynomial F2) RF (φ RatFunc.X).denom :=
    (RatFunc.num_div_denom _).symm
  have hx := X_ne_zero
  have hx1 := X_add_one_ne_zero
  have hsum : (1 : RF) + (RatFunc.X + 1) = RatFunc.X := by
    calc (1 : RF) + (RatFunc.X + 1) = RatFunc.X + (1 + 1) := by ring
      _ = RatFunc.X + 0 := by rw [char2_add_self (1 : RF)]
      _ = RatFunc.X := add_zero _
  have hab_X : (autAlpha * autBeta) RatFunc.X = (RatFunc.X + 1)⁻¹ := by
    change autAlpha (autBeta RatFunc.X) = _
    rw [autBeta_X, map_inv₀, autAlpha_X]
  have hba_X : (autBeta * autAlpha) RatFunc.X = (RatFunc.X + 1) / RatFunc.X := by
    change autBeta (autAlpha RatFunc.X) = _
    rw [autAlpha_X, map_add, map_one, autBeta_X]; field_simp [hx]; ring
  have haba_X : (autAlpha * autBeta * autAlpha) RatFunc.X = RatFunc.X / (RatFunc.X + 1) := by
    change autAlpha (autBeta (autAlpha RatFunc.X)) = _
    rw [autAlpha_X, map_add, map_one, autBeta_X, map_add, map_one, map_inv₀, autAlpha_X]
    field_simp [hx1]; exact hsum
  rcases poly_F2_deg_le_one_cases _ hp_deg with hp0 | hp1 | hpX | hpX1 <;>
  rcases poly_F2_deg_le_one_cases _ hq_deg with hq0 | hq1 | hqX | hqX1
  · exact absurd hp0 hp_ne0
  · exact absurd hp0 hp_ne0
  · exact absurd hp0 hp_ne0
  · exact absurd hp0 hp_ne0
  · exact absurd hq0 hq_ne0
  · exfalso; rw [hp1, hq1, map_one, div_one] at hdiv; exact hφX_ne1 hdiv
  · right; right; left; apply algEquiv_ext_X
    rw [hdiv, hp1, hqX, autBeta_X, map_one, RatFunc.algebraMap_X, inv_eq_one_div]
  · right; right; right; left; apply algEquiv_ext_X
    rw [hdiv, hp1, hqX1, hab_X, map_one, map_add, map_one, RatFunc.algebraMap_X, inv_eq_one_div]
  · exact absurd hq0 hq_ne0
  · left; apply algEquiv_ext_X; rw [hdiv, hpX, hq1, map_one, div_one, RatFunc.algebraMap_X]; rfl
  · exfalso; rw [hpX, hqX, RatFunc.algebraMap_X, div_self hx] at hdiv; exact hφX_ne1 hdiv
  · right; right; right; right; right; apply algEquiv_ext_X
    rw [hdiv, hpX, hqX1, haba_X, map_add, map_one, RatFunc.algebraMap_X]
  · exact absurd hq0 hq_ne0
  · right; left; apply algEquiv_ext_X
    rw [hdiv, hpX1, hq1, autAlpha_X, map_add, map_one, div_one, RatFunc.algebraMap_X]
  · right; right; right; right; left; apply algEquiv_ext_X
    rw [hdiv, hpX1, hqX, hba_X, map_add, map_one, RatFunc.algebraMap_X]
  · exfalso; rw [hpX1, hqX1, map_add, map_one, RatFunc.algebraMap_X, div_self hx1] at hdiv; exact hφX_ne1 hdiv

-- Natural action of Aut(RF/F2) on the 3-element set {vEl 0, vEl 1, vEl 2}
private def vEl : Fin 3 → RF
  | 0 => RatFunc.X * (RatFunc.X + 1)
  | 1 => (RatFunc.X + 1) / RatFunc.X ^ 2
  | 2 => RatFunc.X / (RatFunc.X + 1) ^ 2

private lemma vEl_injective : Function.Injective vEl := by
  have hx := X_ne_zero
  have hx1 := X_add_one_ne_zero
  have h01 : vEl 0 ≠ vEl 1 := by
    intro h
    simp only [vEl] at h
    have h1 : (RatFunc.X : RF) ^ 3 * (RatFunc.X + 1) = RatFunc.X + 1 := by
      have := (eq_div_iff (pow_ne_zero 2 hx)).mp h
      linear_combination this
    have h2 : (RatFunc.X : RF) ^ 3 = 1 :=
      mul_right_cancel₀ hx1 (by rw [one_mul]; exact h1)
    have h3 : (Polynomial.X : Polynomial F2) ^ 3 = 1 := by
      apply RatFunc.algebraMap_injective F2
      simpa [RatFunc.algebraMap_X] using h2
    have h4 := congr_arg (fun p => p.coeff 3) h3
    simp [Polynomial.coeff_one] at h4
  have h02 : vEl 0 ≠ vEl 2 := by
    intro h
    simp only [vEl] at h
    have h1 : (RatFunc.X : RF) * (RatFunc.X + 1) ^ 3 = RatFunc.X := by
      have := (eq_div_iff (pow_ne_zero 2 hx1)).mp h
      linear_combination this
    have h2 : (RatFunc.X + 1 : RF) ^ 3 = 1 :=
      mul_left_cancel₀ hx (by rw [mul_one]; exact h1)
    have h3 : (Polynomial.X + 1 : Polynomial F2) ^ 3 = 1 := by
      apply RatFunc.algebraMap_injective F2
      simpa [RatFunc.algebraMap_X] using h2
    have h4 := congr_arg (fun p => p.eval (1 : F2)) h3
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h4
    exact absurd h4 (by decide)
  have h12 : vEl 1 ≠ vEl 2 := by
    intro h
    simp only [vEl] at h
    have h1 : (RatFunc.X + 1 : RF) ^ 3 = (RatFunc.X : RF) ^ 3 := by
      have := (div_eq_div_iff (pow_ne_zero 2 hx) (pow_ne_zero 2 hx1)).mp h
      linear_combination this
    have h3 : (Polynomial.X + 1 : Polynomial F2) ^ 3 = (Polynomial.X : Polynomial F2) ^ 3 := by
      apply RatFunc.algebraMap_injective F2
      simpa [RatFunc.algebraMap_X] using h1
    have h4 := congr_arg (fun p => p.eval 0) h3
    simp at h4
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h01
  · exact absurd hij h02
  · exact absurd hij.symm h01
  · rfl
  · exact absurd hij h12
  · exact absurd hij.symm h02
  · exact absurd hij.symm h12
  · rfl

private lemma autAlpha_vEl (i : Fin 3) : autAlpha (vEl i) = vEl (Equiv.swap 1 2 i) := by
  have hx1 : (RatFunc.X + 1 + 1 : RF) = RatFunc.X := by
    rw [add_assoc, char2_add_self (1 : RF), add_zero]
  match i with
  | 0 =>
    change autAlpha (RatFunc.X * (RatFunc.X + 1)) = vEl 0
    simp [vEl, autAlpha_X, hx1, mul_comm]
  | 1 =>
    change autAlpha ((RatFunc.X + 1) / RatFunc.X ^ 2) = vEl 2
    simp [vEl, autAlpha_X, hx1]
  | 2 =>
    change autAlpha (RatFunc.X / (RatFunc.X + 1) ^ 2) = vEl 1
    simp [vEl, autAlpha_X, hx1]

private lemma autBeta_vEl (i : Fin 3) : autBeta (vEl i) = vEl (Equiv.swap 0 1 i) := by
  have hx := X_ne_zero
  have hx1 := X_add_one_ne_zero
  match i with
  | 0 =>
    change autBeta (RatFunc.X * (RatFunc.X + 1)) = vEl 1
    simp only [vEl, map_mul, map_add, map_one, autBeta_X]
    field_simp [hx]; ring
  | 1 =>
    change autBeta ((RatFunc.X + 1) / RatFunc.X ^ 2) = vEl 0
    simp only [vEl, map_div₀, map_add, map_one, map_pow, autBeta_X]
    field_simp [hx]; ring
  | 2 =>
    change autBeta (RatFunc.X / (RatFunc.X + 1) ^ 2) = vEl 2
    simp only [vEl, map_div₀, map_pow, map_add, map_one, autBeta_X]
    have hrew : (RatFunc.X⁻¹ + 1 : RF) = (RatFunc.X + 1) / RatFunc.X := by
      field_simp [hx]; ring
    rw [hrew]
    field_simp [hx, hx1]
    ring

private lemma aut_preserves_vEl (φ : RF ≃ₐ[F2] RF) :
    ∃ p : Equiv.Perm (Fin 3), ∀ i : Fin 3, φ (vEl i) = vEl (p i) := by
  rcases aut_cases φ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, fun _ => rfl⟩
  · exact ⟨Equiv.swap 1 2, autAlpha_vEl⟩
  · exact ⟨Equiv.swap 0 1, autBeta_vEl⟩
  · refine ⟨Equiv.swap 1 2 * Equiv.swap 0 1, fun i => ?_⟩
    change autAlpha (autBeta (vEl i)) = vEl (Equiv.swap 1 2 (Equiv.swap 0 1 i))
    rw [autBeta_vEl, autAlpha_vEl]
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun i => ?_⟩
    change autBeta (autAlpha (vEl i)) = vEl (Equiv.swap 0 1 (Equiv.swap 1 2 i))
    rw [autAlpha_vEl, autBeta_vEl]
  · refine ⟨Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2, fun i => ?_⟩
    change autAlpha (autBeta (autAlpha (vEl i))) = vEl (Equiv.swap 1 2 (Equiv.swap 0 1 (Equiv.swap 1 2 i)))
    rw [autAlpha_vEl, autBeta_vEl, autAlpha_vEl]

private def actPerm (φ : RF ≃ₐ[F2] RF) : Equiv.Perm (Fin 3) :=
  Classical.choose (aut_preserves_vEl φ)

private lemma actPerm_spec (φ : RF ≃ₐ[F2] RF) (i : Fin 3) :
    φ (vEl i) = vEl (actPerm φ i) :=
  Classical.choose_spec (aut_preserves_vEl φ) i

private lemma actPerm_eq_iff (φ : RF ≃ₐ[F2] RF) (p : Equiv.Perm (Fin 3)) :
    actPerm φ = p ↔ ∀ i : Fin 3, φ (vEl i) = vEl (p i) := by
  constructor
  · rintro rfl; exact actPerm_spec φ
  · intro h
    exact Equiv.ext fun i => vEl_injective ((actPerm_spec φ i).symm.trans (h i))

private def actHom : (RF ≃ₐ[F2] RF) →* Equiv.Perm (Fin 3) where
  toFun := actPerm
  map_one' := (actPerm_eq_iff 1 1).mpr (fun _ => rfl)
  map_mul' φ ψ := (actPerm_eq_iff (φ * ψ) (actPerm φ * actPerm ψ)).mpr fun i => by
    change φ (ψ (vEl i)) = vEl (actPerm φ (actPerm ψ i))
    rw [actPerm_spec ψ i, actPerm_spec φ]

private lemma actHom_alpha : actHom autAlpha = Equiv.swap 1 2 :=
  (actPerm_eq_iff autAlpha (Equiv.swap 1 2)).mpr autAlpha_vEl

private lemma actHom_beta : actHom autBeta = Equiv.swap 0 1 :=
  (actPerm_eq_iff autBeta (Equiv.swap 0 1)).mpr autBeta_vEl

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  match x with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

private lemma actHom_bijective : Function.Bijective actHom := by
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro φ hφ
    rw [MonoidHom.mem_ker] at hφ
    rcases aut_cases φ with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [actHom_alpha] at hφ
      have h1 := Equiv.congr_fun hφ 1
      exact absurd h1 (by decide)
    · rw [actHom_beta] at hφ
      have h1 := Equiv.congr_fun hφ 0
      exact absurd h1 (by decide)
    · rw [map_mul, actHom_alpha, actHom_beta] at hφ
      have h1 := Equiv.congr_fun hφ 0
      exact absurd h1 (by decide)
    · rw [map_mul, actHom_beta, actHom_alpha] at hφ
      have h1 := Equiv.congr_fun hφ 0
      exact absurd h1 (by decide)
    · rw [map_mul, map_mul, actHom_alpha, actHom_beta] at hφ
      have h1 := Equiv.congr_fun hφ 0
      exact absurd h1 (by decide)
  · intro g
    have h01 : g 0 ≠ g 1 := fun h => absurd (g.injective h) (by decide)
    have h02 : g 0 ≠ g 2 := fun h => absurd (g.injective h) (by decide)
    have h12 : g 1 ≠ g 2 := fun h => absurd (g.injective h) (by decide)
    have h6 : g = 1 ∨ g = Equiv.swap 1 2 ∨ g = Equiv.swap 0 1 ∨
        g = Equiv.swap 1 2 * Equiv.swap 0 1 ∨ g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
        g = Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by
      rcases fin3_cases (g 0) with hg0 | hg0 | hg0 <;>
      rcases fin3_cases (g 1) with hg1 | hg1 | hg1 <;>
      rcases fin3_cases (g 2) with hg2 | hg2 | hg2
      all_goals try exact absurd (hg0.trans hg1.symm) h01
      all_goals try exact absurd (hg0.trans hg2.symm) h02
      all_goals try exact absurd (hg1.trans hg2.symm) h12
      · left; exact Equiv.ext fun x => by rcases fin3_cases x with rfl | rfl | rfl <;> simp [hg0, hg1, hg2]
      · right; left; exact Equiv.ext fun x => by rcases fin3_cases x with rfl | rfl | rfl <;> ((first | rw [hg0] | rw [hg1] | rw [hg2]); decide)
      · right; right; left; exact Equiv.ext fun x => by rcases fin3_cases x with rfl | rfl | rfl <;> ((first | rw [hg0] | rw [hg1] | rw [hg2]); decide)
      · right; right; right; right; left; exact Equiv.ext fun x => by rcases fin3_cases x with rfl | rfl | rfl <;> ((first | rw [hg0] | rw [hg1] | rw [hg2]); decide)
      · right; right; right; left; exact Equiv.ext fun x => by rcases fin3_cases x with rfl | rfl | rfl <;> ((first | rw [hg0] | rw [hg1] | rw [hg2]); decide)
      · right; right; right; right; right; exact Equiv.ext fun x => by rcases fin3_cases x with rfl | rfl | rfl <;> ((first | rw [hg0] | rw [hg1] | rw [hg2]); decide)
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, map_one actHom⟩
    · exact ⟨autAlpha, actHom_alpha⟩
    · exact ⟨autBeta, actHom_beta⟩
    · exact ⟨autAlpha * autBeta, by rw [map_mul, actHom_alpha, actHom_beta]⟩
    · exact ⟨autBeta * autAlpha, by rw [map_mul, actHom_beta, actHom_alpha]⟩
    · exact ⟨autAlpha * autBeta * autAlpha, by rw [map_mul, map_mul, actHom_alpha, actHom_beta]⟩

def algAutEquivS3 : (RF ≃ₐ[F2] RF) ≃* Equiv.Perm (Fin 3) :=
  MulEquiv.ofBijective actHom actHom_bijective

-- Part 2: Fixed field = F2(u)
private def uEl : RF := (RatFunc.X ^ 4 - RatFunc.X) ^ 3 / (RatFunc.X ^ 2 - RatFunc.X) ^ 5

private lemma uEl_simplified :
    uEl = (RatFunc.X ^ 2 + RatFunc.X + 1) ^ 3 / (RatFunc.X ^ 2 + RatFunc.X) ^ 2 := by
  unfold uEl
  have hsub1 : (RatFunc.X ^ 4 - RatFunc.X : RF) = (RatFunc.X ^ 2 + RatFunc.X) * (RatFunc.X ^ 2 + RatFunc.X + 1) := by
    rw [char2_sub_eq_add]
    have h2 : ∀ a : RF, a + a = 0 := char2_add_self
    calc (RatFunc.X ^ 4 + RatFunc.X : RF)
        = RatFunc.X ^ 4 + RatFunc.X + (RatFunc.X ^ 3 + RatFunc.X ^ 3) +
          (RatFunc.X ^ 2 + RatFunc.X ^ 2) := by
            rw [h2 (RatFunc.X ^ 3), h2 (RatFunc.X ^ 2)]; ring
      _ = (RatFunc.X ^ 2 + RatFunc.X) * (RatFunc.X ^ 2 + RatFunc.X + 1) := by ring
  have hsub2 : (RatFunc.X ^ 2 - RatFunc.X : RF) = RatFunc.X ^ 2 + RatFunc.X := char2_sub_eq_add _ _
  have hden_ne0 : (RatFunc.X ^ 2 + RatFunc.X : RF) ≠ 0 := by
    have hfac : (RatFunc.X ^ 2 + RatFunc.X : RF) = RatFunc.X * (RatFunc.X + 1) := by ring
    rw [hfac]
    exact mul_ne_zero X_ne_zero X_add_one_ne_zero
  rw [hsub1, hsub2, mul_pow]
  field_simp [hden_ne0]
  ring

private lemma autAlpha_uEl : autAlpha uEl = uEl := by
  rw [uEl_simplified]
  simp only [map_div₀, map_pow, map_add, map_one, autAlpha_X]
  have h2 : ∀ a : RF, a + a = 0 := char2_add_self
  have hq1 : (RatFunc.X + 1) ^ 2 + (RatFunc.X + 1) + 1 = (RatFunc.X ^ 2 + RatFunc.X + 1 : RF) := by
    calc (RatFunc.X + 1) ^ 2 + (RatFunc.X + 1) + 1
        = RatFunc.X ^ 2 + RatFunc.X + 1 + (RatFunc.X + RatFunc.X) + (1 + 1) := by ring
      _ = RatFunc.X ^ 2 + RatFunc.X + 1 := by rw [h2 RatFunc.X, h2 (1 : RF)]; ring
  have hq2 : (RatFunc.X + 1) ^ 2 + (RatFunc.X + 1) = (RatFunc.X ^ 2 + RatFunc.X : RF) := by
    calc (RatFunc.X + 1) ^ 2 + (RatFunc.X + 1)
        = RatFunc.X ^ 2 + RatFunc.X + (RatFunc.X + RatFunc.X) + (1 + 1) := by ring
      _ = RatFunc.X ^ 2 + RatFunc.X := by rw [h2 RatFunc.X, h2 (1 : RF)]; ring
  rw [hq1, hq2]

private lemma autBeta_uEl : autBeta uEl = uEl := by
  rw [uEl_simplified]
  simp only [map_div₀, map_pow, map_add, map_one, autBeta_X]
  have hx := X_ne_zero
  have hx1 := X_add_one_ne_zero
  have hden : (RatFunc.X ^ 2 + RatFunc.X : RF) ≠ 0 := by
    have : (RatFunc.X ^ 2 + RatFunc.X : RF) = RatFunc.X * (RatFunc.X + 1) := by ring
    rw [this]; exact mul_ne_zero hx hx1
  have h1 : ((RatFunc.X⁻¹ : RF) ^ 2 + RatFunc.X⁻¹ + 1) = (RatFunc.X ^ 2 + RatFunc.X + 1) / RatFunc.X ^ 2 := by
    field_simp [hx]; ring
  have h2 : ((RatFunc.X⁻¹ : RF) ^ 2 + RatFunc.X⁻¹) = (RatFunc.X + 1) / RatFunc.X ^ 2 := by
    field_simp [hx]; ring
  rw [h1, h2]
  field_simp [hx, hx1, hden]
  ring

private lemma uEl_mem_fixedField :
    uEl ∈ IntermediateField.fixedField (F := F2) (E := RF) ⊤ := by
  rw [IntermediateField.mem_fixedField_iff]
  intro φ _
  rcases aut_cases φ with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact autAlpha_uEl
  · exact autBeta_uEl
  · change autAlpha (autBeta uEl) = uEl; rw [autBeta_uEl, autAlpha_uEl]
  · change autBeta (autAlpha uEl) = uEl; rw [autAlpha_uEl, autBeta_uEl]
  · change autAlpha (autBeta (autAlpha uEl)) = uEl; rw [autAlpha_uEl, autBeta_uEl, autAlpha_uEl]

-- Polymorphic degree-6 bound (avoids unfolding IntermediateField.adjoin F2 {uEl}!)
private lemma finrank_le_six_of_root {L E : Type*} [Field L] [Field E] [Algebra L E]
    (x : E) (uL : L)
    (hroot : (x ^ 2 + x + 1) ^ 3 - algebraMap L E uL * (x ^ 2 + x) ^ 2 = 0)
    (htop : IntermediateField.adjoin L ({x} : Set E) = ⊤) :
    FiniteDimensional L E ∧ Module.finrank L E ≤ 6 := by
  let P : Polynomial L :=
    (Polynomial.X ^ 2 + Polynomial.X + 1) ^ 3 - Polynomial.C uL * (Polynomial.X ^ 2 + Polynomial.X) ^ 2
  have hd_X2X : (Polynomial.X ^ 2 + Polynomial.X : Polynomial L).degree = 2 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow 2
    · rw [Polynomial.degree_X_pow, Polynomial.degree_X]; decide
  have hd_X2X1 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial L).degree = 2 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact hd_X2X
    · rw [hd_X2X, Polynomial.degree_one]; decide
  have hdeg1 : ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial L) ^ 3).degree = 6 := by
    rw [Polynomial.degree_pow, hd_X2X1]; norm_num
  have hdeg2 : (Polynomial.C uL * (Polynomial.X ^ 2 + Polynomial.X) ^ 2).degree < 6 := by
    have hmul := Polynomial.degree_mul_le (Polynomial.C uL) ((Polynomial.X ^ 2 + Polynomial.X : Polynomial L) ^ 2)
    have hpow : ((Polynomial.X ^ 2 + Polynomial.X : Polynomial L) ^ 2).degree = 4 := by
      rw [Polynomial.degree_pow, hd_X2X]; norm_num
    have hC : (Polynomial.C uL).degree ≤ 0 := Polynomial.degree_C_le
    calc (Polynomial.C uL * (Polynomial.X ^ 2 + Polynomial.X) ^ 2).degree
        ≤ (Polynomial.C uL).degree + ((Polynomial.X ^ 2 + Polynomial.X : Polynomial L) ^ 2).degree := hmul
      _ ≤ 0 + 4 := by rw [hpow]; exact add_le_add_right hC 4
      _ < 6 := by norm_num
  have hP_monic : P.Monic := by
    have h1 : ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial L) ^ 3).Monic := by
      apply Polynomial.Monic.pow
      have ha : (Polynomial.X ^ 2 + Polynomial.X : Polynomial L).Monic := by
        apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
        rw [Polynomial.degree_X_pow, Polynomial.degree_X]; decide
      apply Polynomial.Monic.add_of_left ha
      rw [hd_X2X, Polynomial.degree_one]; decide
    exact h1.sub_of_left (by rw [hdeg1]; exact hdeg2)
  have hP_deg : P.natDegree = 6 := by
    have hdegP : P.degree = 6 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rw [hdeg1]; exact hdeg2), hdeg1]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdegP
  have hP_eval : Polynomial.aeval x P = 0 := by
    simpa [P, Polynomial.aeval_C] using hroot
  have hx_int : IsIntegral L x := ⟨P, hP_monic, hP_eval⟩
  haveI : FiniteDimensional L (IntermediateField.adjoin L ({x} : Set E)) :=
    IntermediateField.adjoin.finiteDimensional hx_int
  haveI : FiniteDimensional L (⊤ : IntermediateField L E) := htop ▸ inferInstance
  have hfin : FiniteDimensional L E :=
    Module.Finite.equiv (IntermediateField.topEquiv (F := L) (E := E)).toLinearEquiv
  have hrank : Module.finrank L E ≤ 6 := by
    have h1 : Module.finrank L (IntermediateField.adjoin L ({x} : Set E)) = (minpoly L x).natDegree :=
      IntermediateField.adjoin.finrank hx_int
    have h2 : Module.finrank L (IntermediateField.adjoin L ({x} : Set E)) = Module.finrank L E := by
      rw [htop]
      exact (IntermediateField.topEquiv (F := L) (E := E)).toLinearEquiv.finrank_eq
    rw [← h2, h1]
    calc (minpoly L x).natDegree
        ≤ P.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd L x hP_eval) hP_monic.ne_zero
      _ = 6 := hP_deg
  exact ⟨hfin, hrank⟩

private lemma intermediateField_eq_of_le_of_finrank {F E : Type*} [Field F] [Field E] [Algebra F E]
    (L M : IntermediateField F E) (hLM : L ≤ M)
    [FiniteDimensional L E] (hL : Module.finrank L E ≤ 6) (hM : Module.finrank M E = 6) :
    M = L := by
  letI : Algebra L M := (IntermediateField.inclusion hLM).toAlgebra
  haveI : IsScalarTower L M E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional L M := FiniteDimensional.left L M E
  haveI : FiniteDimensional M E := FiniteDimensional.right L M E
  have hmul : Module.finrank L M * Module.finrank M E = Module.finrank L E :=
    Module.finrank_mul_finrank L M E
  have hpos : 0 < Module.finrank L M := Module.finrank_pos
  have hLM_one : Module.finrank L M = 1 := by rw [hM] at hmul; omega
  apply le_antisymm _ hLM
  intro x hxM
  have hspan : (Submodule.span L ({(1 : M)} : Set M)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hLM_one]
    exact finrank_span_singleton (one_ne_zero : (1 : M) ≠ 0)
  have hx_mem : (⟨x, hxM⟩ : M) ∈ Submodule.span L ({(1 : M)} : Set M) := by
    rw [hspan]; exact Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hx_mem
  obtain ⟨c, hc⟩ := hx_mem
  have hval : (c : E) = x := by
    have := congr_arg Subtype.val hc
    simpa [Algebra.smul_def] using this
  rw [← hval]
  exact c.2

lemma fixedField_eq_adjoin_uEl :
    IntermediateField.fixedField (F := F2) (E := RF) ⊤ =
      IntermediateField.adjoin F2 {uEl} := by
  classical
  let L : IntermediateField F2 RF := IntermediateField.adjoin F2 {uEl}
  let M : IntermediateField F2 RF := IntermediateField.fixedField (F := F2) (E := RF) ⊤
  have hLM : L ≤ M := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact uEl_mem_fixedField
  haveI : Fintype (⊤ : Subgroup (RF ≃ₐ[F2] RF)) :=
    Fintype.ofEquiv (Equiv.Perm (Fin 3))
      ((algAutEquivS3.toEquiv.symm).trans
        { toFun := fun f => ⟨f, Subgroup.mem_top f⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
  have hcard_top : Fintype.card (⊤ : Subgroup (RF ≃ₐ[F2] RF)) = 6 := by
    have heq : Fintype.card (⊤ : Subgroup (RF ≃ₐ[F2] RF)) = Fintype.card (Equiv.Perm (Fin 3)) :=
      Fintype.card_congr
        ({ toFun := fun f => algAutEquivS3 f.1
           invFun := fun g => ⟨algAutEquivS3.symm g, Subgroup.mem_top _⟩
           left_inv := fun f => by ext; simp
           right_inv := fun g => by simp })
    rw [heq, Fintype.card_perm, Fintype.card_fin]; rfl
  have hfin_M : Module.finrank M RF = 6 := by
    have h1 := FixedPoints.finrank_eq_card (⊤ : Subgroup (RF ≃ₐ[F2] RF)) RF
    rw [hcard_top] at h1
    exact h1
  have huL : uEl ∈ L := IntermediateField.mem_adjoin_simple_self F2 uEl
  have hroot : (RatFunc.X ^ 2 + RatFunc.X + 1) ^ 3 - algebraMap L RF ⟨uEl, huL⟩ * (RatFunc.X ^ 2 + RatFunc.X) ^ 2 = 0 := by
    change (RatFunc.X ^ 2 + RatFunc.X + 1) ^ 3 - uEl * (RatFunc.X ^ 2 + RatFunc.X) ^ 2 = 0
    rw [uEl_simplified]
    have hden : (RatFunc.X ^ 2 + RatFunc.X : RF) ≠ 0 := by
      have : (RatFunc.X ^ 2 + RatFunc.X : RF) = RatFunc.X * (RatFunc.X + 1) := by ring
      rw [this]; exact mul_ne_zero X_ne_zero X_add_one_ne_zero
    field_simp [hden]
  have hadj_top : IntermediateField.adjoin L ({RatFunc.X} : Set RF) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    induction x using RatFunc.induction_on with
    | f p q _ =>
      have hpoly : ∀ r : Polynomial F2, algebraMap (Polynomial F2) RF r ∈ IntermediateField.adjoin L ({RatFunc.X} : Set RF) := by
        intro r
        induction r using Polynomial.induction_on' with
        | h_add r₁ r₂ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
        | h_monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
            RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C]
          refine mul_mem ?_ (pow_mem (IntermediateField.subset_adjoin L _ (Set.mem_singleton _)) n)
          exact IntermediateField.algebraMap_mem _ (algebraMap F2 L a)
      exact div_mem (hpoly p) (hpoly q)
  obtain ⟨hfin_L, hrank_L⟩ := finrank_le_six_of_root (RatFunc.X : RF) (⟨uEl, huL⟩ : L) hroot hadj_top
  exact intermediateField_eq_of_le_of_finrank L M hLM hrank_L hfin_M

end

end FateX25

/--
Prove that the automorphism group of $\mathbb{F}_2(t)$ is isomorphic to $S_3$, and its fixed field is
$\mathbb{F}_2(u)$ with $$u = \frac{(t^4-t)^3}{(t^2-t)^5} = \frac{(t^2+t+1)^3}{(t^2-t)^2}$$.
-/
theorem fixedField_eq_algebra_adjoin :
    Nonempty ((RatFunc (ZMod 2) ≃+* RatFunc (ZMod 2)) ≃* (Equiv.Perm (Fin 3))) ∧
    IntermediateField.fixedField (F := ZMod 2) (E := RatFunc (ZMod 2)) ⊤ =
    IntermediateField.adjoin (ZMod 2) {((.X ^ 4 - .X) ^ 3 / (.X ^ 2 - .X) ^ 5 : (RatFunc (ZMod 2)))} :=
  ⟨⟨FateX25.ringAutEquivAlgAut.trans FateX25.algAutEquivS3⟩, FateX25.fixedField_eq_adjoin_uEl⟩
