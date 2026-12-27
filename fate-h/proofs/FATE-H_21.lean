import Mathlib

namespace FateH21

private abbrev G := ZMod 3 × ZMod 9

private lemma three_eq_zero_zmod3 : (3 : ZMod 3) = 0 := by
  simpa using ZMod.natCast_self 3

private lemma nine_eq_zero_zmod9 : (9 : ZMod 9) = 0 := by
  simpa using ZMod.natCast_self 9

private def mul3 : ZMod 3 →+ ZMod 9 where
  toFun x := 3 * (x.val : ZMod 9)
  map_zero' := by simp
  map_add' x y := by
    dsimp only
    rw [ZMod.val_add]
    have hdiv : (x.val + y.val) % 3 + 3 * ((x.val + y.val) / 3) = x.val + y.val :=
      Nat.mod_add_div (x.val + y.val) 3
    have hcast : (((x.val + y.val) % 3 : ℕ) : ZMod 9) +
        3 * (((x.val + y.val) / 3 : ℕ) : ZMod 9) =
        (x.val : ZMod 9) + (y.val : ZMod 9) := by
      have h := congrArg (fun n : ℕ => (n : ZMod 9)) hdiv
      push_cast at h
      exact h
    calc
      3 * (((x.val + y.val) % 3 : ℕ) : ZMod 9)
          = 3 * ((((x.val + y.val) % 3 : ℕ) : ZMod 9) +
              3 * (((x.val + y.val) / 3 : ℕ) : ZMod 9))
            - (9 : ZMod 9) * (((x.val + y.val) / 3 : ℕ) : ZMod 9) := by ring
      _ = 3 * ((x.val : ZMod 9) + (y.val : ZMod 9)) -
            0 * (((x.val + y.val) / 3 : ℕ) : ZMod 9) := by rw [hcast, nine_eq_zero_zmod9]
      _ = 3 * (x.val : ZMod 9) + 3 * (y.val : ZMod 9) := by ring

private def div3 (z : ZMod 9) : ZMod 3 := ((z.val / 3 : ℕ) : ZMod 3)

private lemma div3_mul3 (x : ZMod 3) : div3 (mul3 x) = x := by
  have hx : x.val < 3 := x.val_lt
  have hval : (mul3 x).val = 3 * x.val := by
    change (3 * (x.val : ZMod 9)).val = 3 * x.val
    rw [show (3 : ZMod 9) * (x.val : ZMod 9) = ((3 * x.val : ℕ) : ZMod 9) by push_cast; rfl]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  dsimp [div3]
  rw [hval, Nat.mul_div_cancel_left _ (by norm_num), ZMod.natCast_zmod_val]

private lemma three_dvd_val_of_three_mul {z : ZMod 9} (hz : 3 * z = 0) : 3 ∣ z.val := by
  have h0 : (3 * z).val = 0 := by rw [hz]; exact ZMod.val_zero
  have h1 : (3 * z).val = (3 * z.val) % 9 := by
    rw [show (3 : ZMod 9) * z = ((3 * z.val : ℕ) : ZMod 9) by
      push_cast
      rw [ZMod.natCast_zmod_val]]
    exact ZMod.val_natCast (3 * z.val)
  omega

private lemma mul3_div3 {z : ZMod 9} (hz : 3 * z = 0) : mul3 (div3 z) = z := by
  have hdvd : 3 ∣ z.val := three_dvd_val_of_three_mul hz
  have hzlt : z.val < 9 := z.val_lt
  have hdiv : (div3 z).val = z.val / 3 := by
    dsimp [div3]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  change 3 * ((div3 z).val : ZMod 9) = z
  rw [hdiv]
  have hmul : 3 * (z.val / 3) = z.val := Nat.mul_div_cancel' hdvd
  calc
    (3 : ZMod 9) * ((z.val / 3 : ℕ) : ZMod 9) = ((3 * (z.val / 3) : ℕ) : ZMod 9) := by
      push_cast; rfl
    _ = (z.val : ZMod 9) := by rw [hmul]
    _ = z := ZMod.natCast_zmod_val z

private def pi93 : ZMod 9 →+* ZMod 3 :=
  ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)

private lemma pi93_mul3 (x : ZMod 3) : pi93 (mul3 x) = 0 := by
  change pi93 (3 * (x.val : ZMod 9)) = 0
  rw [map_mul, map_ofNat, three_eq_zero_zmod3, zero_mul]

private lemma natCast_val_eq_zero_of_three_mul {y : ZMod 9} (hy : 3 * y = 0) :
    (y.val : ZMod 3) = 0 := by
  obtain ⟨k, hk⟩ := three_dvd_val_of_three_mul hy
  rw [hk]
  push_cast
  rw [three_eq_zero_zmod3, zero_mul]

private lemma isUnit_zmod9_of_three_mul_ne_zero {z : ZMod 9} (hz : 3 * z ≠ 0) : IsUnit z := by
  have hndvd : ¬ 3 ∣ z.val := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    apply hz
    calc
      (3 : ZMod 9) * z = (3 : ZMod 9) * (z.val : ZMod 9) := by rw [ZMod.natCast_zmod_val]
      _ = (3 : ZMod 9) * ((3 * k : ℕ) : ZMod 9) := by rw [hk]
      _ = (9 : ZMod 9) * (k : ZMod 9) := by push_cast; ring
      _ = 0 := by rw [nine_eq_zero_zmod9, zero_mul]
  have hcop3 : Nat.Coprime 3 z.val := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hndvd
  have hcop9 : Nat.Coprime z.val 9 := by
    have h := hcop3.symm.pow_right 2
    simpa using h
  have hu : IsUnit (z.val : ZMod 9) := (ZMod.isUnit_iff_coprime z.val 9).mpr hcop9
  rwa [ZMod.natCast_zmod_val] at hu

private lemma isUnit_zmod3_of_ne_zero {x : ZMod 3} (hx : x ≠ 0) : IsUnit x := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact IsUnit.mk0 x hx

private lemma three_mul_e10_snd (e : AddAut G) : 3 * (e (1, 0)).2 = 0 := by
  have h0 : (3 : ℕ) • ((1, 0) : G) = 0 := by
    apply Prod.ext
    · change (3 : ℕ) • (1 : ZMod 3) = 0
      rw [nsmul_eq_mul, mul_one]
      exact ZMod.natCast_self 3
    · change (3 : ℕ) • (0 : ZMod 9) = 0
      simp
  have h1 : (3 : ℕ) • e (1, 0) = 0 := by
    rw [← map_nsmul, h0, map_zero]
  have h2 : ((3 : ℕ) • e (1, 0)).2 = 0 := congrArg Prod.snd h1
  change (3 : ℕ) • (e (1, 0)).2 = 0 at h2
  rw [nsmul_eq_mul] at h2
  exact_mod_cast h2

private lemma isUnit_e01_snd (e : AddAut G) : IsUnit (e (0, 1)).2 := by
  apply isUnit_zmod9_of_three_mul_ne_zero
  intro h
  have h1 : e ((3 : ℕ) • ((0, 1) : G)) = 0 := by
    rw [map_nsmul]
    apply Prod.ext
    · change (3 : ℕ) • (e (0, 1)).1 = 0
      rw [nsmul_eq_mul, ZMod.natCast_self 3, zero_mul]
    · change (3 : ℕ) • (e (0, 1)).2 = 0
      rw [nsmul_eq_mul]
      exact_mod_cast h
  have h2 : ((3 : ℕ) • ((0, 1) : G)) = 0 := by
    apply e.injective
    rw [h1, map_zero]
  have h3 : (3 : ZMod 9) = 0 := by
    have h2' := congrArg Prod.snd h2
    change (3 : ℕ) • (1 : ZMod 9) = 0 at h2'
    rw [nsmul_eq_mul, mul_one] at h2'
    exact_mod_cast h2'
  have hval := congrArg ZMod.val h3
  have h3val : (3 : ZMod 9).val = 3 := by
    simpa using (ZMod.val_natCast_of_lt (by norm_num : 3 < 9))
  rw [h3val, ZMod.val_zero] at hval
  omega

private lemma isUnit_e10_fst (e : AddAut G) : IsUnit (e (1, 0)).1 := by
  apply isUnit_zmod3_of_ne_zero
  intro h
  let u : (ZMod 9)ˣ := (isUnit_e01_snd e).unit
  have hu : (u : ZMod 9) = (e (0, 1)).2 := (isUnit_e01_snd e).unit_spec
  let y : ZMod 9 := (u⁻¹ : (ZMod 9)ˣ) * (e (1, 0)).2
  have h3y : 3 * y = 0 := by
    dsimp [y]
    calc
      3 * ((u⁻¹ : (ZMod 9)ˣ) * (e (1, 0)).2)
          = (u⁻¹ : (ZMod 9)ˣ) * (3 * (e (1, 0)).2) := by ring
      _ = (u⁻¹ : (ZMod 9)ˣ) * 0 := by rw [three_mul_e10_snd e]
      _ = 0 := by ring
  have hy3 : (y.val : ZMod 3) = 0 := natCast_val_eq_zero_of_three_mul h3y
  have hy_eq : ((0, y) : G) = y.val • ((0, 1) : G) := by
    apply Prod.ext
    · change (0 : ZMod 3) = y.val • (0 : ZMod 3)
      simp
    · change y = y.val • (1 : ZMod 9)
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have heq : e (0, y) = e (1, 0) := by
    rw [hy_eq, map_nsmul]
    apply Prod.ext
    · change y.val • (e (0, 1)).1 = (e (1, 0)).1
      rw [nsmul_eq_mul, hy3, h, zero_mul]
    · change y.val • (e (0, 1)).2 = (e (1, 0)).2
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, ← hu]
      dsimp [y]
      rw [mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  have hcontra : ((0, y) : G) = (1, 0) := e.injective heq
  have h01 : (0 : ZMod 3) = 1 := congrArg Prod.fst hcontra
  have hval := congrArg ZMod.val h01
  have h1val : (1 : ZMod 3).val = 1 := by
    simpa using (ZMod.val_natCast_of_lt (by norm_num : 1 < 3))
  rw [ZMod.val_zero, h1val] at hval
  omega

private abbrev Params := (ZMod 3)ˣ × ZMod 3 × ZMod 3 × (ZMod 9)ˣ

private def mkAddEquiv (p : Params) : AddAut G :=
  let a₁ := p.1
  let c := p.2.1
  let b₁ := p.2.2.1
  let b₂ := p.2.2.2
  let b₂' : (ZMod 3)ˣ := Units.map pi93.toMonoidHom b₂
  { toFun := fun x =>
      ((a₁ : ZMod 3) * x.1 + b₁ * pi93 x.2, mul3 (c * x.1) + (b₂ : ZMod 9) * x.2)
    invFun := fun y =>
      let x1 : ZMod 3 := (a₁⁻¹ : (ZMod 3)ˣ) * (y.1 - b₁ * ((b₂'⁻¹ : (ZMod 3)ˣ) * pi93 y.2))
      (x1, (b₂⁻¹ : (ZMod 9)ˣ) * (y.2 - mul3 (c * x1)))
    left_inv := fun ⟨x1, x2⟩ => by
      dsimp only
      have hpi_b2 : pi93 (b₂ : ZMod 9) = (b₂' : ZMod 3) :=
        (Units.coe_map pi93.toMonoidHom b₂).symm
      have hpi : pi93 (mul3 (c * x1) + (b₂ : ZMod 9) * x2) = (b₂' : ZMod 3) * pi93 x2 := by
        rw [map_add, pi93_mul3, zero_add, map_mul, hpi_b2]
      have hpi_inv : (b₂'⁻¹ : (ZMod 3)ˣ) * pi93 (mul3 (c * x1) + (b₂ : ZMod 9) * x2) = pi93 x2 := by
        rw [hpi, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have hx1 :
          (a₁⁻¹ : (ZMod 3)ˣ) *
            ((a₁ : ZMod 3) * x1 + b₁ * pi93 x2 -
              b₁ * ((b₂'⁻¹ : (ZMod 3)ˣ) * pi93 (mul3 (c * x1) + (b₂ : ZMod 9) * x2))) = x1 := by
        rw [hpi_inv, add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_mul]
      apply Prod.ext
      · exact hx1
      · dsimp only
        rw [hx1, add_sub_cancel_left, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_mul]
    right_inv := fun ⟨y1, y2⟩ => by
      dsimp only
      set x1 : ZMod 3 := (a₁⁻¹ : (ZMod 3)ˣ) * (y1 - b₁ * ((b₂'⁻¹ : (ZMod 3)ˣ) * pi93 y2))
      have hpi_inv : pi93 (b₂⁻¹ : (ZMod 9)ˣ) = (b₂'⁻¹ : (ZMod 3)ˣ) := by
        dsimp only [b₂']
        rw [← map_inv, Units.coe_map]
        rfl
      have hpi_y2 :
          pi93 ((b₂⁻¹ : (ZMod 9)ˣ) * (y2 - mul3 (c * x1))) = (b₂'⁻¹ : (ZMod 3)ˣ) * pi93 y2 := by
        rw [map_mul, map_sub, pi93_mul3, sub_zero, hpi_inv]
      apply Prod.ext
      · dsimp only
        rw [hpi_y2]
        dsimp only [x1]
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel]
      · dsimp only
        rw [← mul_assoc (b₂ : ZMod 9), ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
          add_sub_cancel]
    map_add' := fun x y => by
      apply Prod.ext
      · dsimp only
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        ring
      · dsimp only
        simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]
        ring }

private lemma mkAddEquiv_apply (p : Params) (x : G) :
    mkAddEquiv p x =
      ((p.1 : ZMod 3) * x.1 + p.2.2.1 * pi93 x.2, mul3 (p.2.1 * x.1) + (p.2.2.2 : ZMod 9) * x.2) :=
  rfl

private lemma gen_decomp (x : G) :
    x = x.1.val • ((1, 0) : G) + x.2.val • ((0, 1) : G) := by
  apply Prod.ext
  · change x.1 = x.1.val • (1 : ZMod 3) + x.2.val • (0 : ZMod 3)
    simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
  · change x.2 = x.1.val • (0 : ZMod 9) + x.2.val • (1 : ZMod 9)
    simp [nsmul_eq_mul, ZMod.natCast_zmod_val]

private noncomputable def autEquiv : AddAut G ≃ Params where
  toFun e := ((isUnit_e10_fst e).unit, div3 (e (1, 0)).2, (e (0, 1)).1, (isUnit_e01_snd e).unit)
  invFun := mkAddEquiv
  left_inv e := by
    apply AddEquiv.ext
    intro x
    have h10 : mkAddEquiv ((isUnit_e10_fst e).unit, div3 (e (1, 0)).2, (e (0, 1)).1,
        (isUnit_e01_snd e).unit) (1, 0) = e (1, 0) := by
      rw [mkAddEquiv_apply]
      apply Prod.ext
      · dsimp only
        rw [mul_one, map_zero, mul_zero, add_zero, (isUnit_e10_fst e).unit_spec]
      · dsimp only
        rw [mul_one, mul_zero, add_zero, mul3_div3 (three_mul_e10_snd e)]
    have h01 : mkAddEquiv ((isUnit_e10_fst e).unit, div3 (e (1, 0)).2, (e (0, 1)).1,
        (isUnit_e01_snd e).unit) (0, 1) = e (0, 1) := by
      rw [mkAddEquiv_apply]
      apply Prod.ext
      · dsimp only
        rw [mul_zero, zero_add, map_one, mul_one]
      · dsimp only
        rw [mul_zero, map_zero, zero_add, mul_one, (isUnit_e01_snd e).unit_spec]
    conv_lhs => rw [gen_decomp x]
    conv_rhs => rw [gen_decomp x]
    simp only [map_add, map_nsmul, h10, h01]
  right_inv := fun ⟨a₁, c, b₁, b₂⟩ => by
    have h10 : mkAddEquiv (a₁, c, b₁, b₂) (1, 0) = ((a₁ : ZMod 3), mul3 c) := by
      rw [mkAddEquiv_apply]
      apply Prod.ext <;> simp
    have h01 : mkAddEquiv (a₁, c, b₁, b₂) (0, 1) = (b₁, (b₂ : ZMod 9)) := by
      rw [mkAddEquiv_apply]
      apply Prod.ext <;> simp
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only
      apply Units.ext
      rw [(isUnit_e10_fst _).unit_spec, h10]
    · dsimp only
      rw [h10]
      exact div3_mul3 c
    · dsimp only
      rw [h01]
    · dsimp only
      apply Units.ext
      rw [(isUnit_e01_snd _).unit_spec, h01]

private lemma card_params : Nat.card Params = 108 := by
  rw [Nat.card_eq_fintype_card]
  simp only [Params, Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card]
  have h3 : Nat.totient 3 = 2 := Nat.totient_prime (by norm_num)
  have h9 : Nat.totient 9 = 6 := by
    have h := Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 2)
    simpa using h
  rw [h3, h9]

end FateH21

/- Prove that the order of Aut(Z_3 × Z_9) is 108.-/
theorem card_addAut_eq_108 : Nat.card (AddAut <| ZMod 3 × ZMod 9) = 108 := by
  rw [Nat.card_congr FateH21.autEquiv]
  exact FateH21.card_params
