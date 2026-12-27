import Mathlib

/-
Let $x$ and $y$ be positive integers satisfying $2x^2 + x = 3y^2 + y$. Prove that $2x+2y+1$ is a perfect square.
-/
theorem PBBasic018
    (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0)
    (H : 2 * x ^ 2 + x = 3 * y ^ 2 + y) :
    IsSquare (2 * x + 2 * y + 1) := by
  have hypos : 0 < y := Nat.pos_of_ne_zero hy
  have hylt : y < x := by
    by_contra h
    have hxy : x ≤ y := Nat.le_of_not_lt h
    nlinarith
  let d := x - y
  let n := 2 * x + 2 * y + 1
  have hxd : x = y + d := by dsimp [d]; omega
  have hdn : d * n = y ^ 2 := by
    dsimp [n]
    nlinarith
  have hcop : Nat.Coprime d n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg1
    let g := Nat.gcd d n
    let p := g.minFac
    have hp : p.Prime := Nat.minFac_prime hg1
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hpd : p ∣ d := dvd_trans hpg (Nat.gcd_dvd_left d n)
    have hpn : p ∣ n := dvd_trans hpg (Nat.gcd_dvd_right d n)
    have hpy2 : p ∣ y ^ 2 := by
      rw [← hdn]
      exact dvd_mul_of_dvd_left hpd n
    have hpy : p ∣ y := hp.dvd_of_dvd_pow hpy2
    have hn_eq : n = 2 * d + 4 * y + 1 := by dsimp [n]; omega
    have hp2d4y : p ∣ 2 * d + 4 * y := dvd_add (dvd_mul_of_dvd_right hpd 2) (dvd_mul_of_dvd_right hpy 4)
    have hp1 : p ∣ 1 := by
      rw [hn_eq] at hpn
      exact (Nat.dvd_add_right hp2d4y).mp hpn
    exact hp.not_dvd_one hp1
  let r := Nat.gcd n y
  have hrpos : 0 < r := Nat.gcd_pos_of_pos_right n hypos
  let a := n / r
  let b := y / r
  have hnr : r * a = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n y)
  have hyr : r * b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right n y)
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hrpos
  have hda : d * a = r * b ^ 2 := by
    apply Nat.mul_left_cancel hrpos
    calc
      r * (d * a) = d * (r * a) := by ring
      _ = d * n := by rw [hnr]
      _ = y ^ 2 := hdn
      _ = (r * b) ^ 2 := by rw [hyr]
      _ = r * (r * b ^ 2) := by ring
  have hcop_dr : Nat.Coprime d r := hcop.coprime_dvd_right (Nat.gcd_dvd_left n y)
  have hr_dvd_a : r ∣ a := by
    have : r ∣ d * a := ⟨b ^ 2, hda⟩
    exact hcop_dr.symm.dvd_of_dvd_mul_left this
  have ha_dvd_r : a ∣ r := by
    have : a ∣ r * b ^ 2 := ⟨d, by rw [← hda, mul_comm]⟩
    exact (hab.pow_right 2).dvd_of_dvd_mul_right this
  have hra : r = a := Nat.dvd_antisymm hr_dvd_a ha_dvd_r
  exact ⟨r, by simpa [n, hra] using hnr.symm⟩
