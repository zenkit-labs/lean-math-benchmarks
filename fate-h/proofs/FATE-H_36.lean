import Mathlib

open Polynomial IntermediateField

private lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x
  decide

private def D4 : Subgroup (Equiv.Perm (ZMod 4)) where
  carrier := { π | ∀ i : ZMod 4, π (i + 2) = π i + 2 }
  one_mem' _ := rfl
  mul_mem' {a b} ha hb i := by
    change a (b (i + 2)) = a (b i) + 2
    rw [hb i, ha (b i)]
  inv_mem' {a} ha i := by
    apply a.injective
    rw [a.apply_inv_self, ha, a.apply_inv_self]

private def dihedralToPermAux : DihedralGroup 4 → Equiv.Perm (ZMod 4)
  | DihedralGroup.r i =>
      { toFun := fun x => x - i
        invFun := fun x => x + i
        left_inv := fun x => by ring
        right_inv := fun x => by ring }
  | DihedralGroup.sr i =>
      { toFun := fun x => i - x
        invFun := fun x => i - x
        left_inv := fun x => by ring
        right_inv := fun x => by ring }

private def dihedralToD4 : DihedralGroup 4 →* D4 where
  toFun g := ⟨dihedralToPermAux g, by
    have h2 : (-2 : ZMod 4) = 2 := by decide
    rcases g with i | i <;> intro x <;> dsimp [dihedralToPermAux]
    · ring
    · calc i - (x + 2) = (i - x) + (-2) := by ring
        _ = (i - x) + 2 := by rw [h2]⟩
  map_one' := by
    ext x
    change x - 0 = x
    ring
  map_mul' g h := by
    ext x
    rcases g with i | i <;> rcases h with j | j <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
        dihedralToPermAux, Equiv.coe_fn_mk] <;> ring

private lemma dihedralToD4_bijective : Function.Bijective dihedralToD4 := by
  constructor
  · intro g h hgh
    have h0 := congrArg (fun π : D4 => π.1 0) hgh
    have h1 := congrArg (fun π : D4 => π.1 1) hgh
    rcases g with i | i <;> rcases h with j | j <;>
      simp only [dihedralToD4, MonoidHom.coe_mk, OneHom.coe_mk, dihedralToPermAux,
        Equiv.coe_fn_mk, zero_sub, sub_zero] at h0 h1
    · exact congrArg DihedralGroup.r (neg_inj.mp h0)
    · exfalso
      have hdiff : (1 : ZMod 4) = -1 := by
        calc (1 : ZMod 4) = (1 - i) - (-i) := by ring
          _ = (j - 1) - j := by rw [h1, h0]
          _ = -1 := by ring
      exact absurd hdiff (by decide)
    · exfalso
      have hdiff : (-1 : ZMod 4) = 1 := by
        calc (-1 : ZMod 4) = (i - 1) - i := by ring
          _ = (1 - j) - (-j) := by rw [h1, h0]
          _ = 1 := by ring
      exact absurd hdiff (by decide)
    · exact congrArg DihedralGroup.sr h0
  · rintro ⟨π, hπ⟩
    have hne0 : π 1 ≠ π 0 := fun h => absurd (π.injective h) (by decide)
    have hne2 : π 1 ≠ π 0 + 2 := by
      intro h
      have h2 : π 2 = π 0 + 2 := by simpa using hπ 0
      exact absurd (π.injective (h.trans h2.symm)) (by decide)
    have hd : π 1 - π 0 = 1 ∨ π 1 - π 0 = 3 := by
      rcases zmod4_cases (π 1 - π 0) with h | h | h | h
      · exact absurd (sub_eq_zero.mp h) hne0
      · exact Or.inl h
      · exact absurd (by linear_combination h : π 1 = π 0 + 2) hne2
      · exact Or.inr h
    rcases hd with h1 | h3
    · refine ⟨DihedralGroup.r (-π 0), Subtype.ext (Equiv.ext fun x => ?_)⟩
      change x - (-π 0) = π x
      have hp1 : π 1 = π 0 + 1 := by linear_combination h1
      have hp2 : π 2 = π 0 + 2 := by simpa using hπ 0
      have hp3 : π 3 = π 0 + 3 := by
        calc π 3 = π (1 + 2) := congrArg π (by decide)
          _ = π 1 + 2 := hπ 1
          _ = π 0 + 3 := by rw [hp1]; ring
      rcases zmod4_cases x with rfl | rfl | rfl | rfl
      · ring
      · rw [hp1]; ring
      · rw [hp2]; ring
      · rw [hp3]; ring
    · refine ⟨DihedralGroup.sr (π 0), Subtype.ext (Equiv.ext fun x => ?_)⟩
      change π 0 - x = π x
      have hp1 : π 1 = π 0 - 1 := by
        have h31 : (3 : ZMod 4) = -1 := by decide
        rw [h31] at h3
        linear_combination h3
      have hp2 : π 2 = π 0 - 2 := by
        have h22 : (-2 : ZMod 4) = 2 := by decide
        calc π 2 = π (0 + 2) := by simp
          _ = π 0 + 2 := hπ 0
          _ = π 0 - 2 := by rw [sub_eq_add_neg, h22]
      have hp3 : π 3 = π 0 - 3 := by
        have h31 : (-3 : ZMod 4) = 1 := by decide
        calc π 3 = π (1 + 2) := congrArg π (by decide)
          _ = π 1 + 2 := hπ 1
          _ = π 0 + 1 := by rw [hp1]; ring
          _ = π 0 - 3 := by rw [sub_eq_add_neg, h31]
      rcases zmod4_cases x with rfl | rfl | rfl | rfl
      · ring
      · rw [hp1]
      · rw [hp2]
      · rw [hp3]

private lemma card_dihedralGroup4 : Fintype.card (DihedralGroup 4) = 8 := by
  let e : DihedralGroup 4 ≃ ZMod 4 ⊕ ZMod 4 :=
    { toFun := fun g => match g with | DihedralGroup.r i => Sum.inl i | DihedralGroup.sr i => Sum.inr i
      invFun := fun s => match s with | Sum.inl i => DihedralGroup.r i | Sum.inr i => DihedralGroup.sr i
      left_inv := fun g => by cases g <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum, ZMod.card]

private def ord2Subgroup {G : Type*} [Group G] (g : G) (hg : g * g = 1) : Subgroup G where
  carrier := {1, g}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hg]
  inv_mem' := by
    rintro a (rfl | rfl)
    · left; simp
    · right; exact inv_eq_of_mul_eq_one_right hg

private def rotSubgroup : Subgroup (DihedralGroup 4) where
  carrier := { x | match x with | DihedralGroup.r _ => True | DihedralGroup.sr _ => False }
  one_mem' := trivial
  mul_mem' {a b} ha hb := by
    rcases a with i | i <;> rcases b with j | j <;> simp_all
  inv_mem' {a} ha := by
    rcases a with i | i <;> simp_all

private def v4Subgroup (a : ZMod 4) : Subgroup (DihedralGroup 4) where
  carrier := {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr a, DihedralGroup.sr (a + 2)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h22 : (2 + 2 : ZMod 4) = 0 := by decide
    have h2sub : (a - (a + 2) : ZMod 4) = 2 := by
      calc a - (a + 2) = (-2 : ZMod 4) := by ring
        _ = 2 := by decide
    have h2sub' : ((a + 2) - a : ZMod 4) = 2 := by ring
    have ha22 : (a + 2 + 2 : ZMod 4) = a := by
      calc a + 2 + 2 = a + (2 + 2) := by ring
        _ = a := by rw [h22, add_zero]
    have ha2sub : (a - 2 : ZMod 4) = a + 2 := by
      calc a - 2 = a + (-2 : ZMod 4) := by ring
        _ = a + 2 := by rw [show (-2 : ZMod 4) = 2 by decide]
    have ha2sub' : (a + 2 - 2 : ZMod 4) = a := by ring
    rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp [h22, h2sub, h2sub', ha22, ha2sub, ha2sub']
  inv_mem' := by
    have hneg2 : (-2 : ZMod 4) = 2 := by decide
    rintro x (rfl | rfl | rfl | rfl) <;> simp [hneg2]

private def d4Subgroup : Fin 10 → Subgroup (DihedralGroup 4)
  | 0 => ⊥
  | 1 => ord2Subgroup (DihedralGroup.r 2) (by
      rw [DihedralGroup.r_mul_r]
      exact congrArg DihedralGroup.r (by decide))
  | 2 => ord2Subgroup (DihedralGroup.sr 0) (by simp; rfl)
  | 3 => ord2Subgroup (DihedralGroup.sr 1) (by simp; rfl)
  | 4 => ord2Subgroup (DihedralGroup.sr 2) (by simp; rfl)
  | 5 => ord2Subgroup (DihedralGroup.sr 3) (by simp; rfl)
  | 6 => rotSubgroup
  | 7 => v4Subgroup 0
  | 8 => v4Subgroup 1
  | 9 => ⊤

private noncomputable def classifyD4 (H : Subgroup (DihedralGroup 4)) : Fin 10 := by
  classical
  exact
    if DihedralGroup.r 1 ∈ H then
      if DihedralGroup.sr 0 ∈ H then 9 else 6
    else if DihedralGroup.r 2 ∈ H then
      if DihedralGroup.sr 0 ∈ H then 7
      else if DihedralGroup.sr 1 ∈ H then 8
      else 1
    else if DihedralGroup.sr 0 ∈ H then 2
    else if DihedralGroup.sr 1 ∈ H then 3
    else if DihedralGroup.sr 2 ∈ H then 4
    else if DihedralGroup.sr 3 ∈ H then 5
    else 0

private lemma classifyD4_d4Subgroup (k : Fin 10) : classifyD4 (d4Subgroup k) = k := by
  fin_cases k
  · dsimp only [classifyD4, d4Subgroup]
    simp only [Subgroup.mem_bot]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide)]
    rfl
  · dsimp only [classifyD4, d4Subgroup, ord2Subgroup]
    simp only [Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide)]
    rfl
  · dsimp only [classifyD4, d4Subgroup, ord2Subgroup]
    simp only [Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    rfl
  · dsimp only [classifyD4, d4Subgroup, ord2Subgroup]
    simp only [Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    rfl
  · dsimp only [classifyD4, d4Subgroup, ord2Subgroup]
    simp only [Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_pos (by decide)]
    rfl
  · dsimp only [classifyD4, d4Subgroup, ord2Subgroup]
    simp only [Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_pos (by decide)]
    rfl
  · dsimp only [classifyD4, d4Subgroup, rotSubgroup]
    simp only [Subgroup.mem_mk, Set.mem_setOf_eq]
    rw [if_pos trivial, if_neg not_false]
    rfl
  · dsimp only [classifyD4, d4Subgroup, v4Subgroup]
    simp only [Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [if_neg (by decide), if_pos (by decide), if_pos (by decide)]
    rfl
  · dsimp only [classifyD4, d4Subgroup, v4Subgroup]
    simp only [Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_pos (by decide)]
    rfl
  · dsimp only [classifyD4, d4Subgroup]
    simp only [Subgroup.mem_top]
    rw [if_pos trivial, if_pos trivial]
    rfl

private lemma d4Subgroup_classifyD4 (H : Subgroup (DihedralGroup 4)) :
    d4Subgroup (classifyD4 H) = H := by
  have h0 : DihedralGroup.r 0 ∈ H := H.one_mem
  have hr3_iff : DihedralGroup.r 3 ∈ H ↔ DihedralGroup.r 1 ∈ H := by
    constructor <;> (intro h; simpa using H.inv_mem h)
  by_cases hr1 : DihedralGroup.r 1 ∈ H
  · have hr2 : DihedralGroup.r 2 ∈ H := by simpa using H.mul_mem hr1 hr1
    have hr3 : DihedralGroup.r 3 ∈ H := hr3_iff.mpr hr1
    have hsr_all : DihedralGroup.sr 0 ∈ H ↔ ∃ j : ZMod 4, DihedralGroup.sr j ∈ H := by
      constructor
      · intro h; exact ⟨0, h⟩
      · rintro ⟨j, hj⟩
        have hrot : DihedralGroup.r (-j) ∈ H := by
          rcases zmod4_cases (-j) with h | h | h | h <;> rw [h] <;> assumption
        have hm := H.mul_mem hj hrot
        simpa using hm
    by_cases hs0 : DihedralGroup.sr 0 ∈ H
    · have hcls : classifyD4 H = 9 := by simp [classifyD4, hr1, hs0]
      rw [hcls]
      ext x
      simp only [d4Subgroup, Subgroup.mem_top, true_iff]
      rcases x with i | i
      · rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> assumption
      · have hrot : DihedralGroup.r i ∈ H := by
          rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> assumption
        simpa using H.mul_mem hs0 hrot
    · have hcls : classifyD4 H = 6 := by simp [classifyD4, hr1, hs0]
      rw [hcls]
      have hnsr : ∀ j : ZMod 4, DihedralGroup.sr j ∉ H := fun j hj => hs0 (hsr_all.mpr ⟨j, hj⟩)
      ext x
      rcases x with i | i
      · simp only [d4Subgroup, rotSubgroup, Subgroup.mem_mk, Set.mem_setOf_eq, true_iff]
        rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> assumption
      · simp only [d4Subgroup, rotSubgroup, Subgroup.mem_mk, Set.mem_setOf_eq, false_iff]
        exact hnsr i
  · have hr3 : DihedralGroup.r 3 ∉ H := fun h => hr1 (hr3_iff.mp h)
    by_cases hr2 : DihedralGroup.r 2 ∈ H
    · have hs02 : DihedralGroup.sr 0 ∈ H ↔ DihedralGroup.sr 2 ∈ H := by
        constructor <;> (intro h; simpa using H.mul_mem h hr2)
      have hs13 : DihedralGroup.sr 1 ∈ H ↔ DihedralGroup.sr 3 ∈ H := by
        constructor <;> (intro h; simpa using H.mul_mem h hr2)
      by_cases hs0 : DihedralGroup.sr 0 ∈ H
      · have hcls : classifyD4 H = 7 := by simp [classifyD4, hr1, hr2, hs0]
        rw [hcls]
        have hs2 : DihedralGroup.sr 2 ∈ H := hs02.mp hs0
        have hs1 : DihedralGroup.sr 1 ∉ H := fun h => hr1 (by simpa using H.mul_mem hs0 h)
        have hs3 : DihedralGroup.sr 3 ∉ H := fun h => hs1 (hs13.mpr h)
        ext x
        rcases x with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
          (simp only [d4Subgroup, v4Subgroup, Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff];
           first | exact iff_of_true (by decide) (by assumption) | exact iff_of_false (by decide) (by assumption))
      · have hs2 : DihedralGroup.sr 2 ∉ H := fun h => hs0 (hs02.mpr h)
        by_cases hs1 : DihedralGroup.sr 1 ∈ H
        · have hcls : classifyD4 H = 8 := by simp [classifyD4, hr1, hr2, hs0, hs1]
          rw [hcls]
          have hs3 : DihedralGroup.sr 3 ∈ H := hs13.mp hs1
          ext x
          rcases x with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
            (simp only [d4Subgroup, v4Subgroup, Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff];
             first | exact iff_of_true (by decide) (by assumption) | exact iff_of_false (by decide) (by assumption))
        · have hcls : classifyD4 H = 1 := by simp [classifyD4, hr1, hr2, hs0, hs1]
          rw [hcls]
          have hs3 : DihedralGroup.sr 3 ∉ H := fun h => hs1 (hs13.mpr h)
          ext x
          rcases x with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
            (simp only [d4Subgroup, ord2Subgroup, Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff];
             first | exact iff_of_true (by decide) (by assumption) | exact iff_of_false (by decide) (by assumption))
    · have hno_two : ∀ i j : ZMod 4, i ≠ j → DihedralGroup.sr i ∈ H → DihedralGroup.sr j ∉ H := by
        intro i j hij hi hj
        have hm : DihedralGroup.r (j - i) ∈ H := by simpa using H.mul_mem hi hj
        rcases zmod4_cases (j - i) with h | h | h | h
        · exact hij (sub_eq_zero.mp h).symm
        · rw [h] at hm; exact hr1 hm
        · rw [h] at hm; exact hr2 hm
        · rw [h] at hm; exact hr3 hm
      by_cases hs0 : DihedralGroup.sr 0 ∈ H
      · have hcls : classifyD4 H = 2 := by simp [classifyD4, hr1, hr2, hs0]
        rw [hcls]
        have hs1 := hno_two 0 1 (by decide) hs0
        have hs2 := hno_two 0 2 (by decide) hs0
        have hs3 := hno_two 0 3 (by decide) hs0
        ext x
        rcases x with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
          (simp only [d4Subgroup, ord2Subgroup, Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff];
           first | exact iff_of_true (by decide) (by assumption) | exact iff_of_false (by decide) (by assumption))
      · by_cases hs1 : DihedralGroup.sr 1 ∈ H
        · have hcls : classifyD4 H = 3 := by simp [classifyD4, hr1, hr2, hs0, hs1]
          rw [hcls]
          have hs2 := hno_two 1 2 (by decide) hs1
          have hs3 := hno_two 1 3 (by decide) hs1
          ext x
          rcases x with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
            (simp only [d4Subgroup, ord2Subgroup, Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff];
             first | exact iff_of_true (by decide) (by assumption) | exact iff_of_false (by decide) (by assumption))
        · by_cases hs2 : DihedralGroup.sr 2 ∈ H
          · have hcls : classifyD4 H = 4 := by simp [classifyD4, hr1, hr2, hs0, hs1, hs2]
            rw [hcls]
            have hs3 := hno_two 2 3 (by decide) hs2
            ext x
            rcases x with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
              (simp only [d4Subgroup, ord2Subgroup, Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff];
               first | exact iff_of_true (by decide) (by assumption) | exact iff_of_false (by decide) (by assumption))
          · by_cases hs3 : DihedralGroup.sr 3 ∈ H
            · have hcls : classifyD4 H = 5 := by simp [classifyD4, hr1, hr2, hs0, hs1, hs2, hs3]
              rw [hcls]
              ext x
              rcases x with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
                (simp only [d4Subgroup, ord2Subgroup, Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff];
                 first | exact iff_of_true (by decide) (by assumption) | exact iff_of_false (by decide) (by assumption))
            · have hcls : classifyD4 H = 0 := by simp [classifyD4, hr1, hr2, hs0, hs1, hs2, hs3]
              rw [hcls]
              ext x
              rcases x with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
                (simp only [d4Subgroup, Subgroup.mem_bot];
                 first | exact iff_of_true (by decide) (by assumption) | exact iff_of_false (by decide) (by assumption))

private noncomputable def subgroupD4EquivFin10 : Subgroup (DihedralGroup 4) ≃ Fin 10 where
  toFun := classifyD4
  invFun := d4Subgroup
  left_inv := d4Subgroup_classifyD4
  right_inv := classifyD4_d4Subgroup

private lemma natDegree_fZ : (X ^ 4 - X ^ 2 - 1 : ℤ[X]).natDegree = 4 := by
  have hlt : (X ^ 2 + 1 : ℤ[X]).natDegree < (X ^ 4 : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (natDegree_add_le _ _) (by simp)
  have heq : (X ^ 4 - X ^ 2 - 1 : ℤ[X]) = X ^ 4 - (X ^ 2 + 1) := by ring
  rw [heq, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma monic_fZ : (X ^ 4 - X ^ 2 - 1 : ℤ[X]).Monic := by
  rw [Monic, leadingCoeff, natDegree_fZ]
  simp only [coeff_sub, coeff_X_pow, coeff_one]
  norm_num

private lemma int_X4_sub_X2_sub_1_no_root (c : ℤ) : c ^ 4 - c ^ 2 - 1 ≠ 0 := by
  intro h
  have h2 : c ^ 2 * (c ^ 2 - 1) = 1 := by linear_combination h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with hc | hc <;> (rw [hc] at h2; norm_num at h2)

private lemma int_quad_factor_contra (a b c d : ℤ)
    (hc3 : 0 = a + c) (hc2 : -1 = b + d + a * c) (hc1 : 0 = a * d + b * c) (hc0 : -1 = b * d) :
    False := by
  have hbd : b * (-d) = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hbd with rfl | rfl
  · have hd : d = -1 := by linarith
    subst hd
    have ha : a = 0 := by linarith
    have hc : c = 0 := by linarith
    subst ha; subst hc; norm_num at hc2
  · have hd : d = 1 := by linarith
    subst hd
    have ha : a = 0 := by linarith
    have hc : c = 0 := by linarith
    subst ha; subst hc; norm_num at hc2

private lemma irreducible_fZ : Irreducible (X ^ 4 - X ^ 2 - 1 : ℤ[X]) := by
  set fZ : ℤ[X] := X ^ 4 - X ^ 2 - 1
  have hdeg_fZ : fZ.natDegree = 4 := natDegree_fZ
  have hmonic_fZ : fZ.Monic := monic_fZ
  have hfZ_ne : fZ ≠ 0 := hmonic_fZ.ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  · intro g h hgh
    have hg0 : g ≠ 0 := fun hg => hfZ_ne (by simp [hgh, hg])
    have hh0 : h ≠ 0 := fun hh => hfZ_ne (by simp [hgh, hh])
    have hdeg_sum : g.natDegree + h.natDegree = 4 := by
      rw [← natDegree_mul hg0 hh0, ← hgh, hdeg_fZ]
    have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hgh]
      exact hmonic_fZ.leadingCoeff
    have hunit_of_deg0 : ∀ p : ℤ[X], p.leadingCoeff ∣ 1 → p.natDegree = 0 → IsUnit p := by
      intro p hp hd
      rw [eq_C_of_natDegree_eq_zero hd]
      have hlc_eq : p.coeff 0 = p.leadingCoeff := by rw [leadingCoeff, hd]
      rw [hlc_eq]
      exact (isUnit_of_dvd_one hp).map C
    by_cases hgd : g.natDegree = 0
    · exact Or.inl (hunit_of_deg0 g ⟨h.leadingCoeff, hlc.symm⟩ hgd)
    by_cases hhd : h.natDegree = 0
    · exact Or.inr (hunit_of_deg0 h ⟨g.leadingCoeff, by linarith⟩ hhd)
    exfalso
    set s : ℤ := g.leadingCoeff
    have hs_sq : s * s = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hlc with hs | hs <;> simp [hs]
    have hsh : h.leadingCoeff = s := by
      have : s * (s * h.leadingCoeff) = s * 1 := congrArg (s * ·) hlc
      rw [← mul_assoc, hs_sq, one_mul, mul_one] at this
      exact this
    set g' : ℤ[X] := C s * g
    set h' : ℤ[X] := C s * h
    have hgh' : fZ = g' * h' := by
      dsimp [g', h']
      calc fZ = g * h := hgh
        _ = C (s * s) * (g * h) := by rw [hs_sq, map_one, one_mul]
        _ = C s * g * (C s * h) := by rw [map_mul]; ring
    have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs_sq
    have hg'_deg : g'.natDegree = g.natDegree := by dsimp [g']; rw [natDegree_C_mul hs0]
    have hh'_deg : h'.natDegree = h.natDegree := by dsimp [h']; rw [natDegree_C_mul hs0]
    have hg'_monic : g'.Monic := by
      rw [Monic, leadingCoeff, hg'_deg]
      dsimp [g']
      rw [coeff_C_mul, ← leadingCoeff, hs_sq]
    have hh'_monic : h'.Monic := by
      rw [Monic, leadingCoeff, hh'_deg]
      dsimp [h']
      rw [coeff_C_mul, ← leadingCoeff, hsh, hs_sq]
    have hno_root : ∀ c : ℤ, fZ.eval c ≠ 0 := by
      intro c hc
      exact int_X4_sub_X2_sub_1_no_root c (by simpa [fZ] using hc)
    have hno_deg1 : ∀ p : ℤ[X], p.Monic → p.natDegree = 1 → p ∣ fZ → False := by
      intro p hpm hpd hpdvd
      let c0 : ℤ := p.coeff 0
      have hpeq : p = X + C c0 := by
        ext k
        match k with
        | 0 => simp only [c0, coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
        | 1 =>
          have h1 : p.coeff 1 = 1 := by rw [← hpd, ← leadingCoeff]; exact hpm.leadingCoeff
          simp only [h1, coeff_add, coeff_X_one, coeff_C, one_ne_zero, ↓reduceIte, add_zero]
        | k + 2 =>
          have hk : p.coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [hk, coeff_add, coeff_X, coeff_C]
          norm_num
      have hroot : p.eval (-c0) = 0 := by
        rw [hpeq]
        simp only [eval_add, eval_X, eval_C]
        ring
      rcases hpdvd with ⟨q, hq⟩
      apply hno_root (-c0)
      rw [hq, eval_mul, hroot, zero_mul]
    have hcases : g'.natDegree = 1 ∨ h'.natDegree = 1 ∨ (g'.natDegree = 2 ∧ h'.natDegree = 2) := by
      omega
    rcases hcases with hg1 | hh1 | ⟨hg2, hh2⟩
    · exact hno_deg1 g' hg'_monic hg1 ⟨h', hgh'⟩
    · exact hno_deg1 h' hh'_monic hh1 ⟨g', by rw [mul_comm]; exact hgh'⟩
    · set a := g'.coeff 1
      set b := g'.coeff 0
      set c := h'.coeff 1
      set d := h'.coeff 0
      have hquad : ∀ (p : ℤ[X]), p.Monic → p.natDegree = 2 →
          p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
        intro p hpm hpd
        ext k
        match k with
        | 0 => simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero]
               norm_num
        | 1 => simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_one, mul_one, coeff_C]
               norm_num
        | 2 =>
          have h2 : p.coeff 2 = 1 := by rw [← hpd, ← leadingCoeff]; exact hpm.leadingCoeff
          simp only [h2, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
          norm_num
        | k + 3 =>
          have hk : p.coeff (k + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [hk, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
          have h1 : k + 3 ≠ 2 := by omega
          have h2 : 1 ≠ k + 3 := by omega
          have h3 : k + 3 ≠ 0 := by omega
          simp [h1, h2, h3]
      have hg'_eq : g' = X ^ 2 + C a * X + C b := hquad g' hg'_monic hg2
      have hh'_eq : h' = X ^ 2 + C c * X + C d := hquad h' hh'_monic hh2
      rw [hg'_eq, hh'_eq] at hgh'
      have hexp : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) =
          X ^ 4 + C (a + c) * X ^ 3 + C (b + d + a * c) * X ^ 2 + C (a * d + b * c) * X + C (b * d) := by
        simp only [map_add, map_mul]
        ring
      rw [hexp] at hgh'
      have hc3 : (0 : ℤ) = a + c := by
        have h := congrArg (fun P => P.coeff 3) hgh'
        simp only [fZ, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one] at h
        norm_num at h
        exact h
      have hc2 : (-1 : ℤ) = b + d + a * c := by
        have h := congrArg (fun P => P.coeff 2) hgh'
        simp only [fZ, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one] at h
        norm_num at h
        exact h
      have hc1 : (0 : ℤ) = a * d + b * c := by
        have h := congrArg (fun P => P.coeff 1) hgh'
        simp only [fZ, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one] at h
        norm_num at h
        exact h
      have hc0 : (-1 : ℤ) = b * d := by
        have h := congrArg (fun P => P.coeff 0) hgh'
        simp only [fZ, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one] at h
        norm_num at h
        exact h
      exact int_quad_factor_contra a b c d hc3 hc2 hc1 hc0

private lemma irreducible_fQ : Irreducible (X ^ 4 - X ^ 2 - 1 : ℚ[X]) := by
  have hmap : (X ^ 4 - X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom ℚ) = (X ^ 4 - X ^ 2 - 1 : ℚ[X]) := by
    simp
  rw [← hmap]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic_fZ.isPrimitive).mp irreducible_fZ

private lemma monic_fQ : (X ^ 4 - X ^ 2 - 1 : ℚ[X]).Monic := by
  have hmap : (X ^ 4 - X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom ℚ) = (X ^ 4 - X ^ 2 - 1 : ℚ[X]) := by
    simp
  rw [← hmap]
  exact monic_fZ.map _

private lemma natDegree_fQ : (X ^ 4 - X ^ 2 - 1 : ℚ[X]).natDegree = 4 := by
  have hmap : (X ^ 4 - X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom ℚ) = (X ^ 4 - X ^ 2 - 1 : ℚ[X]) := by
    simp
  rw [← hmap, monic_fZ.natDegree_map, natDegree_fZ]

private lemma exists_roots_fQ (K : Type*) [Field K] [Algebra ℚ K]
    [IsSplittingField ℚ K (X ^ 4 - X ^ 2 - 1 : ℚ[X])] :
    ∃ α β : K, α ^ 4 - α ^ 2 - 1 = 0 ∧ β ^ 2 = 1 - α ^ 2 ∧
      (X ^ 4 - X ^ 2 - 1 : ℚ[X]).map (algebraMap ℚ K) =
        (X - C α) * (X - C (-α)) * (X - C β) * (X - C (-β)) := by
  let f : ℚ[X] := X ^ 4 - X ^ 2 - 1
  have hf_monic : f.Monic := monic_fQ
  have hf_deg : f.natDegree = 4 := natDegree_fQ
  have hsplits : Splits (RingHom.id K) (f.map (algebraMap ℚ K)) :=
    (splits_id_iff_splits (algebraMap ℚ K)).mpr (IsSplittingField.splits K f)
  have hdeg_fK : (f.map (algebraMap ℚ K)).degree ≠ 0 := by
    rw [hf_monic.degree_map, degree_eq_natDegree hf_monic.ne_zero, hf_deg]
    decide
  obtain ⟨α, hα_root⟩ := exists_root_of_splits (RingHom.id K) hsplits hdeg_fK
  have hα_eval : (f.map (algebraMap ℚ K)).eval α = 0 := hα_root
  have hα : α ^ 4 - α ^ 2 - 1 = 0 := by
    dsimp only [f] at hα_eval
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      eval_sub, eval_pow, eval_X, eval_one] at hα_eval
    exact hα_eval
  let g2 : K[X] := X ^ 2 - C (1 - α ^ 2)
  have hfK_factor2 : f.map (algebraMap ℚ K) = (X ^ 2 - C (α ^ 2)) * g2 := by
    have h1 : α ^ 4 - α ^ 2 = 1 := by linear_combination hα
    have hmul : (X ^ 2 - C (α ^ 2)) * g2 = X ^ 4 - C (α ^ 2 + (1 - α ^ 2)) * X ^ 2 + C (α ^ 2 * (1 - α ^ 2)) := by
      dsimp only [g2]
      simp only [map_add, map_sub, map_mul, map_one]
      ring
    rw [hmul]
    dsimp only [f]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    rw [show α ^ 2 + (1 - α ^ 2) = 1 by ring, show α ^ 2 * (1 - α ^ 2) = -1 by linear_combination -h1]
    simp only [map_one, map_neg, one_mul]
    ring
  have hg2_splits : Splits (RingHom.id K) g2 :=
    splits_of_splits_of_dvd (RingHom.id K) (hf_monic.map _).ne_zero hsplits
      ⟨X ^ 2 - C (α ^ 2), by rw [mul_comm]; exact hfK_factor2⟩
  have hg2_deg : g2.degree ≠ 0 := by
    have hlt : (C (1 - α ^ 2) : K[X]).natDegree < (X ^ 2 : K[X]).natDegree := by
      rw [natDegree_C, natDegree_X_pow]
      norm_num
    have hd : g2.natDegree = 2 := by
      dsimp only [g2]
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    rw [degree_eq_natDegree (by intro h0; simp [h0] at hd), hd]
    decide
  obtain ⟨β, hβ_root⟩ := exists_root_of_splits (RingHom.id K) hg2_splits hg2_deg
  have hβ_eval : g2.eval β = 0 := hβ_root
  have hβ : β ^ 2 = 1 - α ^ 2 := by
    dsimp only [g2] at hβ_eval
    simp only [eval_sub, eval_pow, eval_X, eval_C] at hβ_eval
    linear_combination hβ_eval
  refine ⟨α, β, hα, hβ, ?_⟩
  rw [hfK_factor2]
  dsimp only [g2]
  rw [← hβ]
  simp only [map_neg, map_pow]
  ring

private lemma minpoly_X2_add_one_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    {ι : K} (hι_sq : ι ^ 2 = -1) (hno : ∀ c : F, algebraMap F K c ≠ ι) :
    minpoly F ι = X ^ 2 + 1 := by
  have hd : (X ^ 2 + 1 : F[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, natDegree_X_pow]; norm_num),
      natDegree_X_pow]
  have hmon : (X ^ 2 + 1 : F[X]).Monic := by
    rw [Monic, leadingCoeff, hd]
    simp only [coeff_add, coeff_X_pow, coeff_one]
    norm_num
  have hirr : Irreducible (X ^ 2 + 1 : F[X]) := by
    refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro p q hpq
    have hp0 : p ≠ 0 := fun h0 => hmon.ne_zero (by simp [hpq, h0])
    have hq0 : q ≠ 0 := fun h0 => hmon.ne_zero (by simp [hpq, h0])
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hd]
    by_cases hp : p.natDegree = 0
    · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hp0, hp]; rfl))
    by_cases hq : q.natDegree = 0
    · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq0, hq]; rfl))
    exfalso
    have hp1 : p.natDegree = 1 := by omega
    have hp_eq : p = C (p.coeff 1) * X + C (p.coeff 0) := eq_X_add_C_of_natDegree_le_one (by omega)
    have hp1_ne : p.coeff 1 ≠ 0 := by
      rw [← hp1, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hp0
    let c : F := -p.coeff 0 / p.coeff 1
    have hpc : p.eval c = 0 := by
      rw [hp_eq]
      simp only [c, eval_add, eval_mul, eval_C, eval_X]
      field_simp [hp1_ne]
      ring
    have hrt : (X ^ 2 + 1 : F[X]).eval c = 0 := by
      rw [hpq, eval_mul, hpc, zero_mul]
    have hc2 : (algebraMap F K c) ^ 2 = -1 := by
      have hce : c ^ 2 + 1 = 0 := by simpa using hrt
      have hck : (algebraMap F K c) ^ 2 + 1 = 0 := by
        have h := congrArg (algebraMap F K) hce
        rw [map_add, map_pow, map_one, map_zero] at h
        exact h
      linear_combination hck
    have hfac : (algebraMap F K c - ι) * (algebraMap F K c + ι) = 0 := by
      linear_combination hc2 - hι_sq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact hno c (by linear_combination hsub)
    · exact hno (-c) (by rw [map_neg]; linear_combination -hadd)
  have hι_aeval : aeval ι (X ^ 2 + 1 : F[X]) = 0 := by
    rw [aeval_def, eval₂_add, eval₂_X_pow, eval₂_one, hι_sq, neg_add_cancel]
  exact (minpoly.eq_of_irreducible_of_monic hirr hι_aeval hmon).symm

private lemma finrank_splittingField_eq_eight (K : Type*) [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsSplittingField ℚ K (X ^ 4 - X ^ 2 - 1 : ℚ[X])]
    (α β : K) (hα : α ^ 4 - α ^ 2 - 1 = 0) (hβ : β ^ 2 = 1 - α ^ 2)
    (hfK_factor4 : (X ^ 4 - X ^ 2 - 1 : ℚ[X]).map (algebraMap ℚ K) =
      (X - C α) * (X - C (-α)) * (X - C β) * (X - C (-β))) :
    Module.finrank ℚ K = 8 := by
  let f : ℚ[X] := X ^ 4 - X ^ 2 - 1
  have hf_irr : Irreducible f := irreducible_fQ
  have hf_monic : f.Monic := monic_fQ
  have hf_deg : f.natDegree = 4 := natDegree_fQ
  have hα_aeval : aeval α f = 0 := by
    dsimp only [f]
    simp only [map_sub, map_pow, map_one, aeval_X]
    exact hα
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hα
    norm_num at hα
  set E : IntermediateField ℚ K := ℚ⟮α⟯
  have h_int_α : IsIntegral ℚ α := IsIntegral.of_finite ℚ α
  have hmin_α : minpoly ℚ α = f := (minpoly.eq_of_irreducible_of_monic hf_irr hα_aeval hf_monic).symm
  have hfin_E : Module.finrank ℚ E = 4 := by
    rw [IntermediateField.adjoin.finrank h_int_α, hmin_α, hf_deg]
  set ι : K := α * β
  have hι_sq : ι ^ 2 = -1 := by
    dsimp [ι]
    have : α ^ 2 * β ^ 2 = -1 := by linear_combination -hα + α ^ 2 * hβ
    linear_combination this
  have hι_not_E : ι ∉ E := by
    intro hιE
    have hι_alg : ι ∈ Algebra.adjoin ℚ ({α} : Set K) := by
      rwa [← IntermediateField.adjoin_simple_toSubalgebra_of_integral h_int_α]
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hι_alg
    rcases hι_alg with ⟨p, hp⟩
    change aeval α p = ι at hp
    have hp2 : aeval α (p ^ 2 + 1) = 0 := by
      simp [hp, hι_sq]
    have hdvd : f ∣ p ^ 2 + 1 := by
      rw [← hmin_α]
      exact minpoly.dvd ℚ α hp2
    rcases hdvd with ⟨q, hq⟩
    let r : ℝ := Real.sqrt ((1 + Real.sqrt 5) / 2)
    have hr_sq : r ^ 2 = (1 + Real.sqrt 5) / 2 := Real.sq_sqrt (by positivity)
    have h5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hrf : aeval r f = 0 := by
      have : r ^ 4 - r ^ 2 - 1 = 0 := by
        calc r ^ 4 - r ^ 2 - 1 = (r ^ 2) ^ 2 - r ^ 2 - 1 := by ring
          _ = ((1 + Real.sqrt 5) / 2) ^ 2 - (1 + Real.sqrt 5) / 2 - 1 := by rw [hr_sq]
          _ = ((Real.sqrt 5) ^ 2 - 5) / 4 := by ring
          _ = 0 := by rw [h5_sq]; ring
      dsimp only [f]
      simpa using this
    have hr_eq := congrArg (aeval r) hq
    simp only [map_add, map_pow, map_one, map_mul, hrf, zero_mul] at hr_eq
    have hsq : 0 ≤ (aeval r p) ^ 2 := sq_nonneg (aeval r p)
    linarith
  set L : IntermediateField E K := IntermediateField.adjoin E ({ι} : Set K)
  have hL_top : L = ⊤ := by
    rw [eq_top_iff]
    have hsub : Algebra.adjoin ℚ (f.rootSet K) ≤ (L.restrictScalars ℚ).toSubalgebra := by
      apply Algebra.adjoin_le
      intro x hx
      rw [mem_rootSet_of_ne hf_monic.ne_zero, aeval_def, eval₂_eq_eval_map, hfK_factor4] at hx
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hx
      have hαL : α ∈ L := L.algebraMap_mem ⟨α, mem_adjoin_simple_self ℚ α⟩
      have hιL : ι ∈ L := mem_adjoin_simple_self E ι
      have hβL : β ∈ L := by
        have hβeq : β = ι * α⁻¹ := by field_simp [ι, hα0]
        rw [hβeq]
        exact L.mul_mem hιL (L.inv_mem hαL)
      rcases hx with (((rfl | rfl) | rfl) | rfl)
      · exact hαL
      · exact L.neg_mem hαL
      · exact hβL
      · exact L.neg_mem hβL
    intro x _
    have hx : x ∈ Algebra.adjoin ℚ (f.rootSet K) := by
      rw [IsSplittingField.adjoin_rootSet K f]
      trivial
    exact hsub hx
  have hmin_ι : minpoly E ι = X ^ 2 + 1 :=
    minpoly_X2_add_one_eq hι_sq (fun c hc => hι_not_E (hc ▸ c.2))
  have hfin_EK : Module.finrank E K = 2 := by
    have htop_eq : Module.finrank E K = Module.finrank E L := by
      have e : (L : IntermediateField E K) ≃ₗ[E] K :=
        (IntermediateField.equivOfEq hL_top).trans IntermediateField.topEquiv |>.toLinearEquiv
      exact e.finrank_eq.symm
    rw [htop_eq, IntermediateField.adjoin.finrank (IsIntegral.of_finite E ι), hmin_ι]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, natDegree_X_pow]; norm_num),
      natDegree_X_pow]
  rw [← Module.finrank_mul_finrank ℚ E K, hfin_E, hfin_EK]

private lemma card_intermediateField_aux (K : Type*) [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsSplittingField ℚ K (X ^ 4 - X ^ 2 - 1 : ℚ[X])] :
    Nat.card (IntermediateField ℚ K) = 10 := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let f : ℚ[X] := X ^ 4 - X ^ 2 - 1
  have hf_monic : f.Monic := monic_fQ
  have hf_sep : f.Separable := irreducible_fQ.separable
  haveI : IsGalois ℚ K := IsGalois.of_separable_splitting_field hf_sep
  obtain ⟨α, β, hα, hβ, hfK_factor4⟩ := exists_roots_fQ K
  have hfin_K : Module.finrank ℚ K = 8 := finrank_splittingField_eq_eight K α β hα hβ hfK_factor4
  have hcard_gal : Fintype.card (K ≃ₐ[ℚ] K) = 8 := by
    rw [IsGalois.card_aut_eq_finrank, hfin_K]
  let v : ZMod 4 → K := fun i =>
    if i = 0 then α else if i = 1 then β else if i = 2 then -α else -β
  have hv0 : v 0 = α := if_pos rfl
  have hv1 : v 1 = β := by dsimp only [v]; rw [if_neg (by decide), if_pos rfl]
  have hv2 : v 2 = -α := by dsimp only [v]; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  have hv3 : v 3 = -β := by dsimp only [v]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have hv_neg : ∀ i : ZMod 4, v (i + 2) = -v i := by
    intro i
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · rw [zero_add, hv2, hv0]
    · rw [show (1 + 2 : ZMod 4) = 3 by decide, hv3, hv1]
    · rw [show (2 + 2 : ZMod 4) = 0 by decide, hv0, hv2, neg_neg]
    · rw [show (3 + 2 : ZMod 4) = 1 by decide, hv1, hv3, neg_neg]
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hα
    norm_num at hα
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ
    have hα2 : α ^ 2 = 1 := by linear_combination hβ
    have hcontra : (1 : K) ^ 2 - 1 - 1 = 0 := by
      calc (1 : K) ^ 2 - 1 - 1 = (α ^ 2) ^ 2 - α ^ 2 - 1 := by rw [hα2]
        _ = α ^ 4 - α ^ 2 - 1 := by ring
        _ = 0 := hα
    norm_num at hcontra
  have hα2_ne_β2 : α ^ 2 ≠ β ^ 2 := by
    intro heq
    have h2α2 : 2 * α ^ 2 = 1 := by linear_combination heq + hβ
    have h5 : (5 : K) = 0 := by
      linear_combination -4 * hα + (2 * α ^ 2 - 1) * h2α2
    norm_num at h5
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have hv_inj : Function.Injective v := by
    intro i j hij
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
      rcases zmod4_cases j with rfl | rfl | rfl | rfl
    · rfl
    · exfalso; rw [hv0, hv1] at hij; exact hα2_ne_β2 (by rw [hij])
    · exfalso; rw [hv0, hv2] at hij
      exact hα0 ((mul_eq_zero.mp (show (2 : K) * α = 0 by linear_combination hij)).resolve_left h2ne)
    · exfalso; rw [hv0, hv3] at hij; exact hα2_ne_β2 (by rw [hij]; ring)
    · exfalso; rw [hv1, hv0] at hij; exact hα2_ne_β2 (by rw [hij])
    · rfl
    · exfalso; rw [hv1, hv2] at hij; exact hα2_ne_β2 (by rw [hij]; ring)
    · exfalso; rw [hv1, hv3] at hij
      exact hβ0 ((mul_eq_zero.mp (show (2 : K) * β = 0 by linear_combination hij)).resolve_left h2ne)
    · exfalso; rw [hv2, hv0] at hij
      exact hα0 ((mul_eq_zero.mp (show (2 : K) * α = 0 by linear_combination -hij)).resolve_left h2ne)
    · exfalso; rw [hv2, hv1] at hij; exact hα2_ne_β2 (by rw [← hij]; ring)
    · rfl
    · exfalso; rw [hv2, hv3] at hij; exact hα2_ne_β2 (by rw [show α ^ 2 = (-α) ^ 2 by ring, hij]; ring)
    · exfalso; rw [hv3, hv0] at hij; exact hα2_ne_β2 (by rw [← hij]; ring)
    · exfalso; rw [hv3, hv1] at hij
      exact hβ0 ((mul_eq_zero.mp (show (2 : K) * β = 0 by linear_combination -hij)).resolve_left h2ne)
    · exfalso; rw [hv3, hv2] at hij; exact hα2_ne_β2 (by rw [show β ^ 2 = (-β) ^ 2 by ring, hij]; ring)
    · rfl
  have hrootSet : ∀ x : K, x ∈ f.rootSet K ↔ ∃ i : ZMod 4, v i = x := by
    intro x
    rw [mem_rootSet_of_ne hf_monic.ne_zero, aeval_def, eval₂_eq_eval_map, hfK_factor4]
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (((rfl | rfl) | rfl) | rfl)
      · exact ⟨0, hv0⟩
      · exact ⟨2, hv2⟩
      · exact ⟨1, hv1⟩
      · exact ⟨3, hv3⟩
    · rintro ⟨i, rfl⟩
      rcases zmod4_cases i with rfl | rfl | rfl | rfl
      · simp [hv0]
      · simp [hv1]
      · simp [hv2]
      · simp [hv3]
  have hσ_root : ∀ (σ : K ≃ₐ[ℚ] K) (i : ZMod 4), ∃ j : ZMod 4, v j = σ (v i) := by
    intro σ i
    have hi : v i ∈ f.rootSet K := (hrootSet (v i)).mpr ⟨i, rfl⟩
    have hσi : σ (v i) ∈ f.rootSet K := by
      rw [mem_rootSet_of_ne hf_monic.ne_zero] at hi ⊢
      rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, hi, map_zero]
    exact (hrootSet (σ (v i))).mp hσi
  let toPermFun (σ : K ≃ₐ[ℚ] K) (i : ZMod 4) : ZMod 4 := Classical.choose (hσ_root σ i)
  have htoPermFun : ∀ σ i, v (toPermFun σ i) = σ (v i) := fun σ i =>
    Classical.choose_spec (hσ_root σ i)
  let toPerm (σ : K ≃ₐ[ℚ] K) : Equiv.Perm (ZMod 4) :=
    { toFun := toPermFun σ
      invFun := toPermFun σ⁻¹
      left_inv := fun i => hv_inj (by rw [htoPermFun, htoPermFun]; exact σ.symm_apply_apply _)
      right_inv := fun i => hv_inj (by rw [htoPermFun, htoPermFun]; exact σ.apply_symm_apply _) }
  have htoPerm : ∀ σ i, v (toPerm σ i) = σ (v i) := htoPermFun
  let φ : (K ≃ₐ[ℚ] K) →* D4 :=
    { toFun := fun σ =>
        ⟨toPerm σ, fun i => hv_inj (by rw [htoPerm, hv_neg, map_neg, ← htoPerm, hv_neg])⟩
      map_one' := by
        ext i
        exact hv_inj (by
          rw [Subgroup.coe_one, Equiv.Perm.coe_one, id_eq]
          exact (htoPerm 1 i).trans rfl)
      map_mul' := fun σ τ => by
        ext i
        exact hv_inj (by
          rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, htoPerm, htoPerm, htoPerm]
          rfl) }
  have hφ_inj : Function.Injective φ := by
    intro σ τ hστ
    have hv_eq : ∀ i : ZMod 4, σ (v i) = τ (v i) := by
      intro i
      rw [← htoPermFun σ i, ← htoPermFun τ i]
      exact congrArg v (congrArg (fun π : D4 => π.1 i) hστ)
    have h_alg : (σ : K →ₐ[ℚ] K) = (τ : K →ₐ[ℚ] K) := by
      apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet K f)
      intro x hx
      rcases (hrootSet x).mp hx with ⟨i, rfl⟩
      exact hv_eq i
    ext x
    exact AlgHom.congr_fun h_alg x
  let eD4Dih : D4 ≃* DihedralGroup 4 := (MulEquiv.ofBijective dihedralToD4 dihedralToD4_bijective).symm
  have hcard_D4 : Fintype.card D4 = 8 := by
    rw [Fintype.card_congr eD4Dih.toEquiv, card_dihedralGroup4]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [hcard_gal, hcard_D4]⟩
  let eGalD4 : (K ≃ₐ[ℚ] K) ≃* D4 := MulEquiv.ofBijective φ hφ_bij
  let eGalDih : (K ≃ₐ[ℚ] K) ≃* DihedralGroup 4 := eGalD4.trans eD4Dih
  let eSub : Subgroup (K ≃ₐ[ℚ] K) ≃ Subgroup (DihedralGroup 4) :=
    { toFun := Subgroup.map eGalDih.toMonoidHom
      invFun := Subgroup.comap eGalDih.toMonoidHom
      left_inv := fun H => by
        ext x
        simp only [Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        exact ⟨fun ⟨y, hy, hyx⟩ => eGalDih.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      right_inv := fun H => by
        ext y
        simp only [Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
        exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx,
          fun hy => ⟨eGalDih.symm y, by simpa using hy, eGalDih.apply_symm_apply y⟩⟩ }
  let eIF : IntermediateField ℚ K ≃ Fin 10 :=
    IsGalois.intermediateFieldEquivSubgroup.toEquiv.trans <|
      OrderDual.ofDual.trans <|
        eSub.trans subgroupD4EquivFin10
  rw [Nat.card_congr eIF, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Let $f(X)=X^4-X^2-1\in \mathbb{Q}[X]$, $K$ is the splitting field of $f$ over $\mathbb{Q}$,
prove that the number of intermediate fields of $K/\mathbb{Q}$ is 10. -/
theorem card_intermediateField_splittingField_eq_ten :
    Nat.card (IntermediateField ℚ (X ^ 4 - X ^ 2 - 1 : ℚ[X]).SplittingField) = 10 :=
  card_intermediateField_aux _
