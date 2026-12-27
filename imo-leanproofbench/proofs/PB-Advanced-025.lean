import Mathlib

/-
Let $k$ and $d$ be positive integers. Prove that there exists a
 positive integer $N$ such that for every odd integer $n>N$, the
 digits in the base-$2n$ representation of $n^{k}$ are all greater
 than $d$.
-/
private lemma mem_digits_exists_div_mod {b m u : ℕ} (hb : 2 ≤ b) (hu : u ∈ Nat.digits b m) :
    ∃ j, b ^ j ≤ m ∧ u = (m / b ^ j) % b := by
  induction m using Nat.strong_induction_on generalizing u with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hu
    · rw [Nat.digits_of_two_le_of_pos hb hm] at hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨0, by simpa using hm, by simp⟩
      · have hlt : m / b < m := Nat.div_lt_self hm (by omega)
        obtain ⟨j, hjle, hju⟩ := ih (m / b) hlt hu'
        refine ⟨j + 1, ?_, ?_⟩
        · calc
            b ^ (j + 1) = b * b ^ j := pow_succ' b j
            _ ≤ b * (m / b) := Nat.mul_le_mul_left b hjle
            _ ≤ m := Nat.mul_div_le m b
        · rw [hju, pow_succ', Nat.div_div_eq_div_mul]

theorem PBAdvanced025
    (k d : ℕ) (hk : 0 < k) (hd : 0 < d) :
    ∃ N > 0, ∀ n > N, Odd n → ∀ u ∈ Nat.digits (2*n) (n^k), d < u := by
  refine ⟨2 ^ k * (d + 1), by positivity, ?_⟩
  intro n hn hodd u hu
  have h2k_pos : 0 < 2 ^ k := by positivity
  have hn_gt_d : d < n := by
    have : d + 1 ≤ 2 ^ k * (d + 1) := Nat.le_mul_of_pos_left (d + 1) h2k_pos
    omega
  have hn_pos : 0 < n := by omega
  have hb2 : 2 ≤ 2 * n := by omega
  obtain ⟨j, hjle, hju⟩ := mem_digits_exists_div_mod hb2 hu
  have hjk : j < k := by
    by_contra hge
    have hkj : k ≤ j := Nat.le_of_not_lt hge
    have h1 : (2 * n) ^ k ≤ (2 * n) ^ j := Nat.pow_le_pow_right (by omega) hkj
    have h2 : n ^ k < (2 * n) ^ k := by
      rw [mul_pow]
      have h2k : 1 < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
      have hnk_pos : 0 < n ^ k := pow_pos hn_pos k
      exact lt_mul_of_one_lt_left hnk_pos h2k
    omega
  set q := n ^ k / (2 * n) ^ j
  have hq_eq : q = n ^ (k - j) / 2 ^ j := by
    have hnk : n ^ k = n ^ (k - j) * n ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hjk)]
    dsimp [q]
    rw [hnk, mul_pow, Nat.mul_div_mul_right _ _ (pow_pos hn_pos j)]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have hodd_km1 : Odd (n ^ (k - 1)) := hodd.pow
    obtain ⟨m, hm⟩ := hodd_km1
    have hnk : n ^ k = (2 * n) * m + n := by
      calc
        n ^ k = n ^ (k - 1) * n := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        _ = (2 * m + 1) * n := by rw [hm]
        _ = (2 * n) * m + n := by ring
    have hu_eq : u = n := by
      rw [hju, hq_eq, Nat.sub_zero, pow_zero, Nat.div_one, hnk, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  · set r := n ^ (k - j) % 2 ^ j
    have hdivmod : 2 ^ j * q + r = n ^ (k - j) := by
      rw [hq_eq]
      exact Nat.div_add_mod (n ^ (k - j)) (2 ^ j)
    have hqu : (2 * n) * (q / (2 * n)) + u = q := by
      rw [hju]
      exact Nat.div_add_mod q (2 * n)
    have hr_lt : r < 2 ^ j := Nat.mod_lt _ (by positivity)
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr_eq0 : r = 0 := Nat.eq_zero_of_not_pos hr0
      have h2j_dvd : 2 ^ j ∣ n ^ (k - j) := Nat.dvd_of_mod_eq_zero hr_eq0
      have h2_dvd : 2 ∣ n ^ (k - j) := dvd_trans (dvd_pow_self 2 (by omega)) h2j_dvd
      have hodd_pow : Odd (n ^ (k - j)) := hodd.pow
      obtain ⟨m, hm⟩ := hodd_pow
      obtain ⟨t, ht⟩ := h2_dvd
      omega
    have hn_dvd_nkj : n ∣ n ^ (k - j) := dvd_pow_self n (by omega)
    have hn_dvd_sum : n ∣ 2 ^ j * u + r := by
      have hdecomp : n ^ (k - j) = n * (2 ^ j * 2 * (q / (2 * n))) + (2 ^ j * u + r) := by
        calc
          n ^ (k - j) = 2 ^ j * q + r := hdivmod.symm
          _ = 2 ^ j * ((2 * n) * (q / (2 * n)) + u) + r := by rw [hqu]
          _ = n * (2 ^ j * 2 * (q / (2 * n))) + (2 ^ j * u + r) := by ring
      rw [hdecomp] at hn_dvd_nkj
      exact (Nat.dvd_add_right (dvd_mul_right n _)).mp hn_dvd_nkj
    have hn_le : n ≤ 2 ^ j * u + r := Nat.le_of_dvd (by omega) hn_dvd_sum
    have h2j_le : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (le_of_lt hjk)
    have h1 : 2 ^ j * (d + 1) ≤ 2 ^ k * (d + 1) := Nat.mul_le_mul_right (d + 1) h2j_le
    have hmul : 2 ^ j * (d + 1) = 2 ^ j * d + 2 ^ j := by ring
    have h2 : 2 ^ j * d < 2 ^ j * u := by omega
    exact lt_of_mul_lt_mul_left h2 (Nat.zero_le (2 ^ j))
