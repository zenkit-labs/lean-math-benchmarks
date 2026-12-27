import Mathlib

/--
Let $n \in \mathbb{Z}$ with $n \geq 3$. Prove the following: $Z\left(D_{2 n}\right)=1$
if $n$ is odd.
-/
theorem DihedralGroup.center_eq_bot_of_odd (n : ℕ) [NeZero n] (ge : n ≥ 2) (h : Odd n) :
    (Subgroup.center (DihedralGroup n) = ⊥) := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [Subgroup.mem_bot]
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr h
  have hunit : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr hcop
  cases x using DihedralGroup.rec with
  | r i =>
    have hcomm := (Subgroup.mem_center_iff.mp hx) (DihedralGroup.sr 0)
    simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] at hcomm
    have hi : i = -i := by
      injection hcomm with h'
      simpa using h'
    have hii : i + i = 0 := by
      calc
        i + i = (-i) + i := congrArg (fun z : ZMod n => z + i) hi
        _ = 0 := neg_add_cancel i
    have htwo : (2 : ZMod n) * i = 0 := by simpa [two_mul] using hii
    have hi0 : i = 0 := by
      have hc := hunit.mul_left_cancel
        (show (2 : ZMod n) * i = (2 : ZMod n) * 0 by simpa using htwo)
      simpa using hc
    subst i
    simp [DihedralGroup.one_def]
  | sr i =>
    have hcomm := (Subgroup.mem_center_iff.mp hx) (DihedralGroup.r 1)
    simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] at hcomm
    have hlin : i + 1 = i - 1 := by
      injection hcomm with h'
      simpa using h'.symm
    have h1 : (1 : ZMod n) = -1 := by
      have hc := congrArg (fun z : ZMod n => z - i) hlin
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hc
    have h2zero : (2 : ZMod n) = 0 := by
      calc
        (2 : ZMod n) = 1 + 1 := by norm_num
        _ = (-1) + 1 := congrArg (fun z : ZMod n => z + 1) h1
        _ = 0 := neg_add_cancel 1
    have h10 : (1 : ZMod n) = 0 := by
      have hc := hunit.mul_left_cancel
        (show (2 : ZMod n) * 1 = (2 : ZMod n) * 0 by simpa using h2zero)
      simpa using hc
    have hmod : (1 : ℕ) ≡ 0 [MOD n] :=
      (ZMod.natCast_eq_natCast_iff 1 0 n).mp (by simpa using h10)
    have hdvd : n ∣ 1 := Nat.modEq_zero_iff_dvd.mp hmod
    have hn1 : n = 1 := Nat.dvd_one.mp hdvd
    omega
