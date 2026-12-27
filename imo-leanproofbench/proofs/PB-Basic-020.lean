import Mathlib

/-
Find all pairs of primes $(a, b)$ such that $a^2 - ab - b^3 = 1$.

-/
private lemma PBBasic020_key (a b : ℕ) (ha : a.Prime) (hb : b.Prime)
    (h : (a ^ 2 - a * b - b ^ 3 : ℕ) = 1) : a = 7 ∧ b = 3 := by
  have hb2le : 2 ≤ b := hb.two_le
  have h1 : a ^ 2 = a * b + b ^ 3 + 1 := by omega
  have hb_le_a : b ≤ a := by
    by_contra hba
    have hab : a ≤ b := Nat.le_of_not_ge hba
    have hle : a ^ 2 ≤ a * b := by
      simpa [sq] using Nat.mul_le_mul_left a hab
    omega
  have hne : a ≠ b := by
    intro hEq
    subst b
    have h1' : a * a = a * a + a ^ 3 + 1 := by simpa [sq] using h1
    omega
  have hba_lt : b < a := lt_of_le_of_ne hb_le_a hne.symm
  have hmul : a * (a - b) = b ^ 3 + 1 := by
    rw [Nat.mul_sub_left_distrib]
    have hsq : a * a = a ^ 2 := (sq a).symm
    omega
  have hdvd : a ∣ b ^ 3 + 1 := ⟨a - b, hmul.symm⟩
  have hsub : b ≤ b ^ 2 := by
    simpa [sq] using Nat.le_mul_self b
  have hfact : b ^ 3 + 1 = (b + 1) * (b ^ 2 - b + 1) := by
    zify [hsub]
    ring
  have hdvd' : a ∣ (b + 1) * (b ^ 2 - b + 1) := by
    simpa [hfact] using hdvd
  rcases ha.dvd_mul.mp hdvd' with hdiv1 | hdiv2
  · have haeq : a = b + 1 := by
      rcases hdiv1 with ⟨k, hk⟩
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := Nat.eq_zero_of_not_pos hk0
        subst k
        omega
      have hk1 : k = 1 := by
        by_contra hkne
        have h2k : 2 ≤ k := by omega
        have hle : a * 2 ≤ a * k := Nat.mul_le_mul_left a h2k
        omega
      subst k
      omega
    have hb2 : b = 2 := by
      by_contra hbne
      rcases hb.odd_of_ne_two hbne with ⟨m, hm⟩
      have heven : Even a := ⟨m + 1, by omega⟩
      have ha2 : a = 2 := (ha.even_iff).mp heven
      omega
    subst b
    have ha3 : a = 3 := by omega
    subst a
    norm_num at h1
  · rcases hdiv2 with ⟨c, hc⟩
    have hcpos : 0 < c := by
      by_contra hc0
      have : c = 0 := Nat.eq_zero_of_not_pos hc0
      subst c
      omega
    have had : a - b = (b + 1) * c := by
      apply Nat.mul_left_cancel ha.pos
      calc
        a * (a - b) = b ^ 3 + 1 := hmul
        _ = (b + 1) * (a * c) := by rw [hfact, hc]
        _ = a * ((b + 1) * c) := by ring
    have ha_eq : a = b + (b + 1) * c := by omega
    have hcc : b ^ 2 - b + 1 = (b + (b + 1) * c) * c := by
      rw [← ha_eq, hc]
    have hcc_exp : b ^ 2 + 1 = b * (c ^ 2 + c + 1) + c ^ 2 := by
      have htmp : (b + (b + 1) * c) * c + b = b * (c ^ 2 + c + 1) + c ^ 2 := by ring
      omega
    have hc1 : c = 1 := by
      by_contra hcne
      have hc2 : 2 ≤ c := by omega
      have hc2_sq : 4 ≤ c ^ 2 := by
        calc
          4 = 2 * 2 := by norm_num
          _ ≤ c * c := Nat.mul_le_mul hc2 hc2
          _ = c ^ 2 := (sq c).symm
      have hblt : c ^ 2 + c + 1 < b := by
        by_contra hble
        have hble' : b ≤ c ^ 2 + c + 1 := Nat.le_of_not_lt hble
        have hle : b ^ 2 ≤ b * (c ^ 2 + c + 1) := by
          simpa [sq] using Nat.mul_le_mul_left b hble'
        omega
      have hge : c ^ 2 + c + 2 ≤ b := hblt
      have hle2 : b * (c ^ 2 + c + 1) + b ≤ b ^ 2 := by
        calc
          b * (c ^ 2 + c + 1) + b = b * (c ^ 2 + c + 2) := by ring
          _ ≤ b * b := Nat.mul_le_mul_left b hge
          _ = b ^ 2 := (sq b).symm
      omega
    subst c
    have hb3 : b = 3 := by
      have hbb : b * b = b * 3 := by
        have hsq : b ^ 2 = b * b := sq b
        omega
      exact Nat.mul_left_cancel hb.pos hbb
    have ha7 : a = 7 := by omega
    exact ⟨ha7, hb3⟩

theorem PBBasic020 :
    {(a, b) : ℕ × ℕ | a.Prime ∧ b.Prime ∧ (a ^ 2 - a * b - b ^ 3 : ℕ) = 1}
      = {(7, 3)} := by
  ext p
  rcases p with ⟨a, b⟩
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, h⟩
    exact PBBasic020_key a b ha hb h
  · rintro ⟨rfl, rfl⟩
    norm_num
