import Mathlib

/-- If \( n \) is odd and \( n \geq 3 \), show that the identity is the only element of
\( D_{2n} \) which commutes with all elements of \( D_{2n} \). -/
theorem DihedralGroup.centralizer_eq_bot {n : ℕ} (hn : Odd n) (h : n ≥ 3) :
    Subgroup.centralizer ⊤ = (⊥ : Subgroup (DihedralGroup n)) := by
  haveI : NeZero n := ⟨by omega⟩
  ext x
  constructor
  · intro hx
    rw [Subgroup.mem_bot]
    have hcomm : ∀ y : DihedralGroup n, x * y = y * x := by
      intro y
      exact ((Subgroup.mem_centralizer_iff.mp hx) y (by simp)).symm
    induction x using DihedralGroup.rec with
    | r i =>
        have hc := hcomm (DihedralGroup.sr 0)
        rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hc
        have hzi : -(i) = i := by simpa using DihedralGroup.sr.inj hc
        have hii : i + i = 0 := by
          have := congrArg (fun z : ZMod n => z + i) hzi
          simpa using this.symm
        have hdiv : n ∣ 2 * i.val := by
          rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
          calc
            ((2 * i.val : ℕ) : ZMod n) = (2 : ZMod n) * (i.val : ZMod n) := by
              push_cast
              ring
            _ = (2 : ZMod n) * i := by rw [ZMod.natCast_zmod_val]
            _ = i + i := by ring
            _ = 0 := hii
        have hcop : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hn
        have hdivi : n ∣ i.val := hcop.dvd_of_dvd_mul_left hdiv
        have hval0 : i.val = 0 := by
          by_contra hne
          have hle : n ≤ i.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdivi
          have hlt : i.val < n := ZMod.val_lt i
          omega
        rw [← ZMod.natCast_zmod_val i, hval0]
        simp [DihedralGroup.one_def]
    | sr i =>
        have hc := hcomm (DihedralGroup.r 1)
        rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] at hc
        have hEq : i + 1 = i - 1 := DihedralGroup.sr.inj hc
        have hzero : (2 : ZMod n) = 0 := by
          calc
            (2 : ZMod n) = (i + 1) - (i - 1) := by ring
            _ = 0 := sub_eq_zero.mpr hEq
        have h2ne : (2 : ZMod n) ≠ 0 := by
          intro h2
          have h2' : ((2 : ℕ) : ZMod n) = 0 := by simpa using h2
          have hdvd : n ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 n).mp h2'
          have hnle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
          omega
        exact (h2ne hzero).elim
  · intro hx
    rw [Subgroup.mem_bot] at hx
    subst hx
    exact Subgroup.one_mem _
