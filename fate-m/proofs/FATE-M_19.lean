import Mathlib

/--
For positive integer $n\ge 2$, show that the ring $\mathbb Z/n\mathbb Z$ is a field if and only if
$n$ is a prime number.
-/
theorem ZMod.isField_iff_prime (n : ℕ) : IsField (ZMod n) ↔ Nat.Prime n := by
  constructor
  · intro h
    haveI : Nontrivial (ZMod n) := ⟨h.exists_pair_ne⟩
    have hn1 : n ≠ 1 := ZMod.nontrivial_iff.mp inferInstance
    have hn0 : n ≠ 0 := by
      intro hn
      subst hn
      have h2ne : (2 : ZMod 0) ≠ 0 := by
        intro hzero
        have hd : 0 ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 0).mp hzero
        norm_num at hd
      obtain ⟨b, hb⟩ := h.mul_inv_cancel h2ne
      have hu : IsUnit (2 : ZMod 0) := isUnit_of_mul_eq_one _ _ hb
      have hcop : Nat.Coprime 2 0 := (ZMod.isUnit_iff_coprime 2 0).mp hu
      change Nat.gcd 2 0 = 1 at hcop
      norm_num at hcop
    have hn2 : 2 ≤ n := by omega
    refine Nat.prime_def_lt''.mpr ⟨hn2, ?_⟩
    intro m hm
    by_cases hmn : m = n
    · exact Or.inr hmn
    · left
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm hnpos
      have hm_le : m ≤ n := Nat.le_of_dvd hnpos hm
      have hm_lt : m < n := lt_of_le_of_ne hm_le hmn
      have hcast_ne : (m : ZMod n) ≠ 0 := by
        intro hzero
        have hdiv : n ∣ m := (ZMod.natCast_zmod_eq_zero_iff_dvd m n).mp hzero
        have : n ≤ m := Nat.le_of_dvd hmpos hdiv
        omega
      obtain ⟨b, hb⟩ := h.mul_inv_cancel hcast_ne
      have hu : IsUnit (m : ZMod n) := isUnit_of_mul_eq_one _ _ hb
      have hcop : Nat.Coprime m n := (ZMod.isUnit_iff_coprime m n).mp hu
      have hg : Nat.gcd m n = 1 := hcop
      have hmdvd : m ∣ Nat.gcd m n := Nat.dvd_gcd dvd_rfl hm
      rw [hg] at hmdvd
      exact Nat.dvd_one.mp hmdvd
  · intro hp
    haveI : NeZero n := ⟨hp.ne_zero⟩
    refine ⟨?_, ?_, ?_⟩
    · haveI : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hp.ne_one
      exact ⟨0, 1, zero_ne_one⟩
    · intro x y
      exact mul_comm x y
    · intro a ha
      have hndvd : ¬ n ∣ a.val := by
        intro hdiv
        have hzero : (a.val : ZMod n) = 0 :=
          (ZMod.natCast_zmod_eq_zero_iff_dvd a.val n).mpr hdiv
        apply ha
        rw [← ZMod.natCast_zmod_val a]
        exact hzero
      have hcop : Nat.Coprime a.val n :=
        ((hp.coprime_iff_not_dvd).mpr hndvd).symm
      have hunit : IsUnit a := by
        rw [← ZMod.natCast_zmod_val a]
        exact (ZMod.isUnit_iff_coprime a.val n).mpr hcop
      obtain ⟨u, rfl⟩ := hunit
      exact ⟨(u⁻¹ : (ZMod n)ˣ), by simp⟩
