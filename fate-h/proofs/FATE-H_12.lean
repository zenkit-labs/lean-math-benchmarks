import Mathlib

open MatrixGroups

private abbrev F3 := ZMod 3
private abbrev SL23 := SL(2, ZMod 3)

private def rep : Fin 4 → F3 × F3
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (1, 2)

private def classOf (v : F3 × F3) : Fin 4 :=
  if v.1 = 0 then
    if v.2 = 0 then 0 else 1
  else if v.1 = 1 then
    if v.2 = 0 then 0 else if v.2 = 1 then 2 else 3
  else
    if v.2 = 0 then 0 else if v.2 = 1 then 3 else 2

private def matVec (M : SL23) (v : F3 × F3) : F3 × F3 :=
  ((M : Matrix (Fin 2) (Fin 2) F3) 0 0 * v.1 +
      (M : Matrix (Fin 2) (Fin 2) F3) 0 1 * v.2,
   (M : Matrix (Fin 2) (Fin 2) F3) 1 0 * v.1 +
      (M : Matrix (Fin 2) (Fin 2) F3) 1 1 * v.2)

private def actAux (M : SL23) (i : Fin 4) : Fin 4 :=
  classOf (matVec M (rep i))

private lemma classOf_scale (a b c : F3) (hc : c ≠ 0) :
    classOf (c * a, c * b) = classOf (a, b) := by
  revert a b c
  decide

private lemma exists_scale_rep (a b : F3) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ c : F3, c ≠ 0 ∧ (a, b) = (c * (rep (classOf (a, b))).1, c * (rep (classOf (a, b))).2) := by
  revert a b
  decide

private lemma rep_ne_zero (i : Fin 4) : (rep i).1 ≠ 0 ∨ (rep i).2 ≠ 0 := by
  revert i
  decide

private lemma classOf_rep (i : Fin 4) : classOf (rep i) = i := by
  revert i
  decide

private lemma matVec_one (v : F3 × F3) : matVec 1 v = v := by
  rcases v with ⟨x, y⟩
  simp [matVec]

private lemma matVec_mul (M N : SL23) (v : F3 × F3) :
    matVec (M * N) v = matVec M (matVec N v) := by
  ext <;>
    simp only [matVec, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private lemma matVec_scale (M : SL23) (c : F3) (v : F3 × F3) :
    matVec M (c * v.1, c * v.2) = (c * (matVec M v).1, c * (matVec M v).2) := by
  ext <;> dsimp only [matVec] <;> ring

private lemma matVec_ne_zero (M : SL23) (v : F3 × F3) (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    (matVec M v).1 ≠ 0 ∨ (matVec M v).2 ≠ 0 := by
  by_contra h
  push_neg at h
  have h0 : matVec M v = (0, 0) := Prod.ext h.1 h.2
  have hv0 : v = (0, 0) := by
    calc v = matVec 1 v := (matVec_one v).symm
      _ = matVec (M⁻¹ * M) v := by rw [inv_mul_cancel]
      _ = matVec M⁻¹ (matVec M v) := matVec_mul M⁻¹ M v
      _ = matVec M⁻¹ (0, 0) := by rw [h0]
      _ = (0, 0) := by simp [matVec]
  rcases hv with h1 | h2
  · exact h1 (congrArg Prod.fst hv0)
  · exact h2 (congrArg Prod.snd hv0)

private lemma actAux_one (i : Fin 4) : actAux 1 i = i := by
  simp [actAux, matVec_one, classOf_rep]

private lemma actAux_mul (M N : SL23) (i : Fin 4) :
    actAux (M * N) i = actAux M (actAux N i) := by
  dsimp only [actAux]
  rw [matVec_mul]
  have hne := matVec_ne_zero N (rep i) (rep_ne_zero i)
  generalize matVec N (rep i) = v at hne ⊢
  rcases v with ⟨x, y⟩
  obtain ⟨c, hc, hscale⟩ := exists_scale_rep x y hne
  conv_lhs => rw [hscale]
  rw [matVec_scale]
  exact classOf_scale _ _ c hc

private noncomputable def actPerm (M : SL23) : Equiv.Perm (Fin 4) where
  toFun := actAux M
  invFun := actAux M⁻¹
  left_inv i := by
    have h := actAux_mul M⁻¹ M i
    simpa [actAux_one] using h.symm
  right_inv i := by
    have h := actAux_mul M M⁻¹ i
    simpa [actAux_one] using h.symm

private noncomputable def actHom : SL23 →* Equiv.Perm (Fin 4) where
  toFun := actPerm
  map_one' := Equiv.ext fun i => actAux_one i
  map_mul' M N := Equiv.ext fun i => actAux_mul M N i

private def E1 : SL23 := ⟨!![1, 1; 0, 1], by decide⟩
private def E2 : SL23 := ⟨!![1, 0; 1, 1], by decide⟩
private def E1inv : SL23 := ⟨!![1, 2; 0, 1], by decide⟩
private def Smat : SL23 := ⟨!![0, 2; 1, 0], by decide⟩
private def negI : SL23 := ⟨!![2, 0; 0, 2], by decide⟩

private def E1pow (k : F3) : SL23 :=
  ⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two]⟩

private lemma E1_pow_three : E1 ^ 3 = 1 := by
  rw [pow_succ, pow_succ, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E1, Matrix.mul_apply, Fin.sum_univ_two]
  decide

private lemma E2_pow_three : E2 ^ 3 = 1 := by
  rw [pow_succ, pow_succ, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E2, Matrix.mul_apply, Fin.sum_univ_two]
  decide

private lemma E1_inv_eq : E1⁻¹ = E1inv := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E1, E1inv, Matrix.mul_apply, Fin.sum_univ_two]
  decide

private lemma Smat_eq : Smat = E1⁻¹ * E2 * E1⁻¹ := by
  rw [E1_inv_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Smat, E1inv, E2, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals decide

private lemma negI_eq : negI = Smat * Smat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negI, Smat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma E1pow_mem_closure (k : F3) : E1pow k ∈ Subgroup.closure ({E1, E2} : Set SL23) := by
  have h1 : E1 ∈ Subgroup.closure ({E1, E2} : Set SL23) := Subgroup.subset_closure (by simp)
  fin_cases k
  · change E1pow 0 ∈ Subgroup.closure ({E1, E2} : Set SL23)
    have h0 : E1pow 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E1pow]
    rw [h0]; exact Subgroup.one_mem _
  · change E1pow 1 ∈ Subgroup.closure ({E1, E2} : Set SL23)
    have h1' : E1pow 1 = E1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E1pow, E1]
    rw [h1']; exact h1
  · change E1pow 2 ∈ Subgroup.closure ({E1, E2} : Set SL23)
    have h2' : E1pow 2 = E1 * E1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E1pow, E1, Matrix.mul_apply, Fin.sum_univ_two]
      decide
    rw [h2']; exact Subgroup.mul_mem _ h1 h1

private lemma zmod3_mul_eq_one (a d : F3) (h : a * d = 1) :
    (a = 1 ∧ d = 1) ∨ (a = 2 ∧ d = 2) := by
  revert a d
  decide

private lemma zmod3_two_mul_two (b : F3) : (2 : F3) * (2 * b) = b := by
  revert b
  decide

private lemma mem_closure_of_lower_left_zero (M : SL23)
    (hc : (M : Matrix (Fin 2) (Fin 2) F3) 1 0 = 0) :
    M ∈ Subgroup.closure ({E1, E2} : Set SL23) := by
  let H := Subgroup.closure ({E1, E2} : Set SL23)
  have h1 : E1 ∈ H := Subgroup.subset_closure (by simp)
  have h2 : E2 ∈ H := Subgroup.subset_closure (by simp)
  have hS : Smat ∈ H := by
    rw [Smat_eq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ h1) h2) (Subgroup.inv_mem _ h1)
  have hnegI : negI ∈ H := by
    rw [negI_eq]
    exact Subgroup.mul_mem _ hS hS
  set a : F3 := (M : Matrix (Fin 2) (Fin 2) F3) 0 0
  set b : F3 := (M : Matrix (Fin 2) (Fin 2) F3) 0 1
  set d : F3 := (M : Matrix (Fin 2) (Fin 2) F3) 1 1
  have hdet : a * d = 1 := by
    have hd := M.prop
    rw [Matrix.det_fin_two] at hd
    simp only [a, d, hc, mul_zero, sub_zero] at hd
    exact hd
  rcases zmod3_mul_eq_one a d hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · have hMeq : M = E1pow b := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E1pow, a, b, d, ha, hd, hc]
    rw [hMeq]
    exact E1pow_mem_closure b
  · have hMeq : M = negI * E1pow (2 * b) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [negI, E1pow, Matrix.mul_apply, Fin.sum_univ_two, a, b, d, ha, hd, hc]
      exact (zmod3_two_mul_two b).symm
    rw [hMeq]
    exact Subgroup.mul_mem _ hnegI (E1pow_mem_closure (2 * b))

private lemma mem_closure_all (M : SL23) :
    M ∈ Subgroup.closure ({E1, E2} : Set SL23) := by
  let H := Subgroup.closure ({E1, E2} : Set SL23)
  set a : F3 := (M : Matrix (Fin 2) (Fin 2) F3) 0 0
  set c : F3 := (M : Matrix (Fin 2) (Fin 2) F3) 1 0
  by_cases hc : c = 0
  · exact mem_closure_of_lower_left_zero M hc
  · let t : F3 := -(a * c⁻¹)
    let M' : SL23 := Smat * E1pow t * M
    have hM'c : (M' : Matrix (Fin 2) (Fin 2) F3) 1 0 = 0 := by
      simp only [M', Smat, E1pow, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
      simp only [one_mul, zero_mul, add_zero, zero_add]
      change a + t * c = 0
      simp only [t, neg_mul]
      rw [mul_assoc, inv_mul_cancel₀ hc, mul_one, add_neg_cancel]
    have hM' : M' ∈ H := mem_closure_of_lower_left_zero M' hM'c
    have h1 : E1 ∈ H := Subgroup.subset_closure (by simp)
    have h2 : E2 ∈ H := Subgroup.subset_closure (by simp)
    have hS : Smat ∈ H := by
      rw [Smat_eq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ h1) h2) (Subgroup.inv_mem _ h1)
    have hE1t : E1pow t ∈ H := E1pow_mem_closure t
    have hMeq : M = (Smat * E1pow t)⁻¹ * M' := by
      dsimp only [M']
      group
    rw [hMeq]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mul_mem _ hS hE1t)) hM'

private lemma actHom_mem_alternating (M : SL23) : actHom M ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  let f : SL23 →* ℤˣ := Equiv.Perm.sign.comp actHom
  have hunit : ∀ u : ℤˣ, u ^ 3 = 1 → u = 1 := by
    intro u hu
    rcases Int.units_eq_one_or u with rfl | rfl
    · rfl
    · exfalso
      have hval := congrArg Units.val hu
      norm_num at hval
  have hE1 : f E1 = 1 := hunit (f E1) (by rw [← map_pow, E1_pow_three, map_one])
  have hE2 : f E2 = 1 := hunit (f E2) (by rw [← map_pow, E2_pow_three, map_one])
  have hle : Subgroup.closure ({E1, E2} : Set SL23) ≤ f.ker := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hE1
    · exact hE2
  exact hle (mem_closure_all M)

private noncomputable def actAltHom : SL23 →* alternatingGroup (Fin 4) :=
  actHom.codRestrict (alternatingGroup (Fin 4)) actHom_mem_alternating

private lemma scalar_of_fix_pts (a b c d : F3) (hdet : a * d - b * c = 1)
    (h0 : classOf (a * 1 + b * 0, c * 1 + d * 0) = 0)
    (h1 : classOf (a * 0 + b * 1, c * 0 + d * 1) = 1)
    (h2 : classOf (a * 1 + b * 1, c * 1 + d * 1) = 2) :
    b = 0 ∧ c = 0 ∧ a = d := by
  revert a b c d
  decide

private lemma actAltHom_ker : actAltHom.ker = Subgroup.center SL23 := by
  ext M
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  set a : F3 := (M : Matrix (Fin 2) (Fin 2) F3) 0 0
  set b : F3 := (M : Matrix (Fin 2) (Fin 2) F3) 0 1
  set c : F3 := (M : Matrix (Fin 2) (Fin 2) F3) 1 0
  set d : F3 := (M : Matrix (Fin 2) (Fin 2) F3) 1 1
  constructor
  · intro hM
    have hact : actHom M = 1 := congrArg Subtype.val hM
    have hfix : ∀ i : Fin 4, actAux M i = i := fun i => congrArg (fun σ => σ i) hact
    have hdet : a * d - b * c = 1 := by
      have hd := M.prop
      rwa [Matrix.det_fin_two] at hd
    have ⟨hb, hc, had⟩ := scalar_of_fix_pts a b c d hdet (hfix 0) (hfix 1) (hfix 2)
    intro N
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    · change (N : Matrix (Fin 2) (Fin 2) F3) 0 0 * a + (N : Matrix (Fin 2) (Fin 2) F3) 0 1 * c =
        a * (N : Matrix (Fin 2) (Fin 2) F3) 0 0 + b * (N : Matrix (Fin 2) (Fin 2) F3) 1 0
      rw [hb, hc]; ring
    · change (N : Matrix (Fin 2) (Fin 2) F3) 0 0 * b + (N : Matrix (Fin 2) (Fin 2) F3) 0 1 * d =
        a * (N : Matrix (Fin 2) (Fin 2) F3) 0 1 + b * (N : Matrix (Fin 2) (Fin 2) F3) 1 1
      rw [hb, had]; ring
    · change (N : Matrix (Fin 2) (Fin 2) F3) 1 0 * a + (N : Matrix (Fin 2) (Fin 2) F3) 1 1 * c =
        c * (N : Matrix (Fin 2) (Fin 2) F3) 0 0 + d * (N : Matrix (Fin 2) (Fin 2) F3) 1 0
      rw [hc, had]; ring
    · change (N : Matrix (Fin 2) (Fin 2) F3) 1 0 * b + (N : Matrix (Fin 2) (Fin 2) F3) 1 1 * d =
        c * (N : Matrix (Fin 2) (Fin 2) F3) 0 1 + d * (N : Matrix (Fin 2) (Fin 2) F3) 1 1
      rw [hb, hc]; ring
  · intro hcenter
    have hE1 : E1 * M = M * E1 := hcenter E1
    have hE2 : E2 * M = M * E2 := hcenter E2
    have h10 : a + c = a := by
      have h := congrArg (fun X : SL23 => (X : Matrix (Fin 2) (Fin 2) F3) 0 0) hE1
      simp only [E1, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.head_fin_const] at h
      simpa [a, c] using h
    have hc : c = 0 := by
      have := add_left_cancel (h10.trans (add_zero a).symm)
      exact this
    have h01 : b + d = a + b := by
      have h := congrArg (fun X : SL23 => (X : Matrix (Fin 2) (Fin 2) F3) 0 1) hE1
      simp only [E1, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.head_fin_const] at h
      simpa [a, b, d] using h
    have had : d = a := by
      rw [add_comm a b] at h01
      exact add_left_cancel h01
    have h20 : a = a + b := by
      have h := congrArg (fun X : SL23 => (X : Matrix (Fin 2) (Fin 2) F3) 0 0) hE2
      simp only [E2, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.head_fin_const] at h
      simpa [a, b] using h
    have hb : b = 0 := by
      have := add_left_cancel ((add_zero a).trans h20)
      exact this.symm
    have ha : a ≠ 0 := by
      intro ha0
      have hd := M.prop
      rw [Matrix.det_fin_two] at hd
      change a * d - b * c = 1 at hd
      rw [ha0, zero_mul, hc, mul_zero, sub_zero] at hd
      exact zero_ne_one hd
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change actAux M i = i
    dsimp only [actAux, matVec]
    change classOf (a * (rep i).1 + b * (rep i).2, c * (rep i).1 + d * (rep i).2) = i
    rw [hb, hc, had]
    simp only [zero_mul, add_zero, zero_add]
    rw [classOf_scale _ _ a ha, classOf_rep]

/--
Prove that \( SL_2(\mathbb{F}_3) / Z(SL_2(\mathbb{F}_3)) < A_4 \).
-/
theorem exists_sl_quot_center_monoidHom_alternatingGroup :
    ∃ φ : SL(2,ZMod 3) ⧸ Subgroup.center SL(2,ZMod 3) →* alternatingGroup (Fin 4),
    Function.Injective φ := by
  refine ⟨QuotientGroup.lift (Subgroup.center SL23) actAltHom (by rw [actAltHom_ker]), ?_⟩
  intro x y
  refine QuotientGroup.induction_on x (fun g => ?_)
  refine QuotientGroup.induction_on y (fun h => ?_)
  intro hxy
  simp only [QuotientGroup.lift_mk] at hxy
  have hker : g⁻¹ * h ∈ actAltHom.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
  rw [actAltHom_ker] at hker
  exact QuotientGroup.eq.mpr hker
