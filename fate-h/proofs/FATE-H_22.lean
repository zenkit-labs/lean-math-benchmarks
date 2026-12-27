import Mathlib

private def phiEquiv (a b : ZMod 4) (ha : a * a = 1) :
    DihedralGroup 4 ≃ DihedralGroup 4 where
  toFun
    | .r i => .r (a * i)
    | .sr i => .sr (b + a * i)
  invFun
    | .r i => .r (a * i)
    | .sr i => .sr (a * i - a * b)
  left_inv := by
    intro x
    cases x with
    | r i =>
      dsimp only
      congr 1
      rw [← mul_assoc, ha, one_mul]
    | sr i =>
      dsimp only
      congr 1
      have h1 : a * (a * i) = i := by rw [← mul_assoc, ha, one_mul]
      calc a * (b + a * i) - a * b = a * b + a * (a * i) - a * b := by ring
        _ = i := by rw [h1]; ring
  right_inv := by
    intro x
    cases x with
    | r i =>
      dsimp only
      congr 1
      rw [← mul_assoc, ha, one_mul]
    | sr i =>
      dsimp only
      congr 1
      have h1 : a * (a * i) = i := by rw [← mul_assoc, ha, one_mul]
      have h2 : a * (a * b) = b := by rw [← mul_assoc, ha, one_mul]
      calc b + a * (a * i - a * b) = b + a * (a * i) - a * (a * b) := by ring
        _ = i := by rw [h1, h2]; ring

private def phi (a b : ZMod 4) (ha : a * a = 1) : MulAut (DihedralGroup 4) :=
  MulEquiv.mk (phiEquiv a b ha) (by
    intro x y
    cases x with
    | r i =>
      cases y with
      | r j =>
        change DihedralGroup.r (a * (i + j)) = DihedralGroup.r (a * i + a * j)
        congr 1; ring
      | sr j =>
        change DihedralGroup.sr (b + a * (j - i)) = DihedralGroup.sr ((b + a * j) - a * i)
        congr 1; ring
    | sr i =>
      cases y with
      | r j =>
        change DihedralGroup.sr (b + a * (i + j)) = DihedralGroup.sr ((b + a * i) + a * j)
        congr 1; ring
      | sr j =>
        change DihedralGroup.r (a * (j - i)) = DihedralGroup.r ((b + a * j) - (b + a * i))
        congr 1; ring)

private lemma phi_r (a b : ZMod 4) (ha : a * a = 1) (i : ZMod 4) :
    phi a b ha (.r i) = .r (a * i) := rfl

private lemma phi_sr (a b : ZMod 4) (ha : a * a = 1) (i : ZMod 4) :
    phi a b ha (.sr i) = .sr (b + a * i) := rfl

private def F : DihedralGroup 4 →* MulAut (DihedralGroup 4) where
  toFun
    | .r i => phi 1 i (by decide)
    | .sr i => phi (-1) (-i) (by decide)
  map_one' := by
    ext x
    cases x with
    | r i =>
      change phi 1 0 (by decide) (.r i) = .r i
      rw [phi_r, one_mul]
    | sr i =>
      change phi 1 0 (by decide) (.sr i) = .sr i
      rw [phi_sr, one_mul, zero_add]
  map_mul' := by
    intro x y
    cases x with
    | r i =>
      cases y with
      | r j =>
        ext z
        cases z with
        | r k =>
          change phi 1 (i + j) (by decide) (.r k) = phi 1 i (by decide) (phi 1 j (by decide) (.r k))
          simp only [phi_r]; congr 1; ring
        | sr k =>
          change phi 1 (i + j) (by decide) (.sr k) = phi 1 i (by decide) (phi 1 j (by decide) (.sr k))
          simp only [phi_sr]; congr 1; ring
      | sr j =>
        ext z
        cases z with
        | r k =>
          change phi (-1) (-(j - i)) (by decide) (.r k) = phi 1 i (by decide) (phi (-1) (-j) (by decide) (.r k))
          simp only [phi_r]; congr 1; ring
        | sr k =>
          change phi (-1) (-(j - i)) (by decide) (.sr k) = phi 1 i (by decide) (phi (-1) (-j) (by decide) (.sr k))
          simp only [phi_sr]; congr 1; ring
    | sr i =>
      cases y with
      | r j =>
        ext z
        cases z with
        | r k =>
          change phi (-1) (-(i + j)) (by decide) (.r k) = phi (-1) (-i) (by decide) (phi 1 j (by decide) (.r k))
          simp only [phi_r]; congr 1; ring
        | sr k =>
          change phi (-1) (-(i + j)) (by decide) (.sr k) = phi (-1) (-i) (by decide) (phi 1 j (by decide) (.sr k))
          simp only [phi_sr]; congr 1; ring
      | sr j =>
        ext z
        cases z with
        | r k =>
          change phi 1 (j - i) (by decide) (.r k) = phi (-1) (-i) (by decide) (phi (-1) (-j) (by decide) (.r k))
          simp only [phi_r]; congr 1; ring
        | sr k =>
          change phi 1 (j - i) (by decide) (.sr k) = phi (-1) (-i) (by decide) (phi (-1) (-j) (by decide) (.sr k))
          simp only [phi_sr]; congr 1; ring

private lemma F_r (i : ZMod 4) : F (.r i) = phi 1 i (by decide) := rfl
private lemma F_sr (i : ZMod 4) : F (.sr i) = phi (-1) (-i) (by decide) := rfl

private lemma eq_of_r1_sr0 (f₁ f₂ : MulAut (DihedralGroup 4))
    (h1 : f₁ (.r 1) = f₂ (.r 1)) (h2 : f₁ (.sr 0) = f₂ (.sr 0)) : f₁ = f₂ := by
  have hr : ∀ i : ZMod 4, f₁ (.r i) = f₂ (.r i) := by
    intro i
    have hi : DihedralGroup.r i = (DihedralGroup.r 1) ^ i.val := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    rw [hi, map_pow, map_pow, h1]
  ext x
  cases x with
  | r i => exact hr i
  | sr i =>
    have hsi : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by
      rw [DihedralGroup.sr_mul_r, zero_add]
    rw [hsi, map_mul, map_mul, h2, hr i]

private lemma F_injective : Function.Injective F := by
  intro x y h
  cases x with
  | r i =>
    cases y with
    | r j =>
      have h1 := DFunLike.congr_fun h (.sr 0)
      rw [F_r, F_r, phi_sr, phi_sr] at h1
      have h2 := DihedralGroup.sr.inj h1
      rw [mul_zero, add_zero, add_zero] at h2
      rw [h2]
    | sr j =>
      have h1 := DFunLike.congr_fun h (.r 1)
      rw [F_r, F_sr, phi_r, phi_r] at h1
      have h2 := DihedralGroup.r.inj h1
      exact ((show (1 : ZMod 4) * 1 ≠ -1 * 1 by decide) h2).elim
  | sr i =>
    cases y with
    | r j =>
      have h1 := DFunLike.congr_fun h (.r 1)
      rw [F_sr, F_r, phi_r, phi_r] at h1
      have h2 := DihedralGroup.r.inj h1
      exact ((show (-1 : ZMod 4) * 1 ≠ 1 * 1 by decide) h2).elim
    | sr j =>
      have h1 := DFunLike.congr_fun h (.sr 0)
      rw [F_sr, F_sr, phi_sr, phi_sr] at h1
      have h2 := DihedralGroup.sr.inj h1
      rw [mul_zero, add_zero, add_zero] at h2
      rw [neg_inj.mp h2]

private lemma F_surjective : Function.Surjective F := by
  intro ψ
  have hsq : ψ (.r 1) * ψ (.r 1) ≠ 1 := by
    intro h
    rw [← map_mul, DihedralGroup.r_mul_r] at h
    have h0 : ψ (.r (1 + 1)) = ψ (.r 0) := by
      rw [h]; exact (map_one ψ).symm
    have h20 := DihedralGroup.r.inj (ψ.injective h0)
    exact (show (1 : ZMod 4) + 1 ≠ 0 by decide) h20
  have hr1 : ψ (.r 1) = .r 1 ∨ ψ (.r 1) = .r (-1) := by
    cases h : ψ (.r 1) with
    | sr a =>
      exfalso
      apply hsq
      rw [h, DihedralGroup.sr_mul_self]
    | r a =>
      fin_cases a
      · exfalso; apply hsq; rw [h, DihedralGroup.r_mul_r]; rfl
      · left; rfl
      · exfalso; apply hsq; rw [h, DihedralGroup.r_mul_r]; change DihedralGroup.r (2 + 2) = DihedralGroup.r 0; congr 1
      · right; rfl
  have hsr0 : ∃ b : ZMod 4, ψ (.sr 0) = .sr b := by
    cases h : ψ (.sr 0) with
    | sr b => exact ⟨b, rfl⟩
    | r b =>
      exfalso
      have hcomm : ψ (.r 1) * ψ (.sr 0) = ψ (.sr 0) * ψ (.r 1) := by
        rcases hr1 with hr | hr <;> rw [hr, h, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
      rw [← map_mul, ← map_mul] at hcomm
      have hc := ψ.injective hcomm
      rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hc
      exact (show (0 : ZMod 4) - 1 ≠ 0 + 1 by decide) (DihedralGroup.sr.inj hc)
  obtain ⟨b, hb⟩ := hsr0
  rcases hr1 with hr | hr
  · refine ⟨.r b, eq_of_r1_sr0 _ _ ?_ ?_⟩
    · rw [F_r, phi_r, one_mul, hr]
    · rw [F_r, phi_sr, mul_zero, add_zero, hb]
  · refine ⟨.sr (-b), eq_of_r1_sr0 _ _ ?_ ?_⟩
    · rw [F_sr, phi_r, mul_one, hr]
    · rw [F_sr, phi_sr, mul_zero, add_zero, neg_neg, hb]

/--Let $D_8$ be the dihedral group with $8$ elements. Prove that $\mathrm{Aut}(D_8) \cong D_8$.-/
theorem nonempty_mulAut_dihedralGroup_four : Nonempty (MulAut (DihedralGroup 4) ≃* DihedralGroup 4) := by
  exact ⟨(MulEquiv.ofBijective F ⟨F_injective, F_surjective⟩).symm⟩
