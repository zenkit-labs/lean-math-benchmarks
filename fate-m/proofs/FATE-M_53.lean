import Mathlib

/--
Prove that for any integer $n \geq 3, S_{n}$ has a subgroup isomorphic with $D_{n}$.
-/
theorem DihedralGroup.mulEquiv_equiv_perm_subgroup(n : ℕ) (h : n ≥ 3) :
    ∃ (D : Subgroup (Equiv.Perm (Fin n))), Nonempty (DihedralGroup n ≃* D) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let actFun : DihedralGroup (m + 1) → Equiv.Perm (ZMod (m + 1))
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
  let act : DihedralGroup (m + 1) →* Equiv.Perm (ZMod (m + 1)) :=
    { toFun := actFun
      map_one' := by
        rw [DihedralGroup.one_def]
        ext x
        change x - 0 = x
        ring
      map_mul' := by
        intro a b
        cases a with
        | r i =>
          cases b with
          | r j =>
            rw [DihedralGroup.r_mul_r]
            ext x
            change x - (i + j) = (x - j) - i
            ring
          | sr j =>
            rw [DihedralGroup.r_mul_sr]
            ext x
            change (j - i) - x = (j - x) - i
            ring
        | sr i =>
          cases b with
          | r j =>
            rw [DihedralGroup.sr_mul_r]
            ext x
            change (i + j) - x = i - (x - j)
            ring
          | sr j =>
            rw [DihedralGroup.sr_mul_sr]
            ext x
            change x - (j - i) = i - (j - x)
            ring }
  have hact_inj : Function.Injective act := by
    rw [injective_iff_map_eq_one]
    intro a ha
    cases a with
    | r i =>
      have h0 := Equiv.Perm.ext_iff.mp ha (0 : ZMod (m + 1))
      change (0 : ZMod (m + 1)) - i = 0 at h0
      have hi : i = 0 := (sub_eq_zero.mp h0).symm
      subst hi
      exact DihedralGroup.one_def.symm
    | sr i =>
      have h0 := Equiv.Perm.ext_iff.mp ha (0 : ZMod (m + 1))
      have h1 := Equiv.Perm.ext_iff.mp ha (1 : ZMod (m + 1))
      change i - (0 : ZMod (m + 1)) = 0 at h0
      change i - (1 : ZMod (m + 1)) = 1 at h1
      have hi : i = 0 := by simpa using h0
      subst hi
      have h1' : -(1 : ZMod (m + 1)) = 1 := by simpa using h1
      have h2 : ((2 : ℕ) : ZMod (m + 1)) = 0 := by
        push_cast
        calc (2 : ZMod (m + 1)) = 1 + 1 := by ring
          _ = 1 + -(1 : ZMod (m + 1)) := by rw [h1']
          _ = 0 := by ring
      have hval := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
      omega
  let actFin : DihedralGroup (m + 1) →* Equiv.Perm (Fin (m + 1)) := act
  refine ⟨actFin.range, ⟨MulEquiv.ofBijective actFin.rangeRestrict ⟨?_, actFin.rangeRestrict_surjective⟩⟩⟩
  intro x y hxy
  exact hact_inj (congrArg Subtype.val hxy)
