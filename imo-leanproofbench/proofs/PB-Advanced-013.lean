import Mathlib

/-
For an integer $n \geq 2$, let $a_{1} \leq a_{2} \leq \cdots \leq a_{n}$ be positive real numbers satisfying $a_{1} a_{2} \cdots a_{n}=1$. For each $k=1,2, \cdots, n$, define $b_{k}=2^{k}\left(1+a_{k}^{2^{k}}\right)$. Prove that the following inequality holds:

\[
\frac{1}{2}-\frac{1}{2^{n+1}} \leq \frac{1}{b_{1}}+\frac{1}{b_{2}}+\cdots+\frac{1}{b_{n}}
\]
-/
theorem PBAdvanced013
    (n : ℕ) (hn : 2 ≤ n) (a b : ℕ → ℝ)
    (ha : ∀ i ∈ Finset.Icc 1 n, 0 < a i)
    (ha' : ∏ i ∈ Finset.Icc 1 n, a i = 1)
    (ha'' : MonotoneOn a (Finset.Icc 1 n))
    (hb : ∀ i, b i = 2 ^ i * (1 + a i ^ (2 ^ i))) :
    1 / 2 - 1 / 2 ^ (n + 1) ≤ ∑ i ∈ Finset.Icc 1 n, 1 / b i := by
  let d : ℕ → ℝ := fun k => ∏ j ∈ Finset.Icc (k + 1) n, a j
  have hd0 : d 0 = 1 := by simpa [d] using ha'
  have hdn : d n = 1 := by simp [d]
  have hd_pos : ∀ k, 0 < d k := fun k =>
    Finset.prod_pos fun j hj => ha j (by simp only [Finset.mem_Icc] at hj ⊢; omega)
  have hd_rec : ∀ k ∈ Finset.Icc 1 n, d (k - 1) = a k * d k := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk1 : k - 1 + 1 = k := by omega
    have hIcc : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k ∉ Finset.Icc (k + 1) n := by simp
    simp only [d, hk1, hIcc, Finset.prod_insert hnotmem]
  have hd_ge_one : ∀ k ≤ n, 1 ≤ d k := by
    intro k hk
    by_cases hkn : k = n
    · rw [hkn, hdn]
    · have hk1 : k + 1 ∈ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
      rcases le_or_gt 1 (a (k + 1)) with h1 | h1
      · have hprod_ge : ∀ s : Finset ℕ, (∀ j ∈ s, (1 : ℝ) ≤ a j) → 1 ≤ ∏ j ∈ s, a j := by
          intro s hs
          induction s using Finset.induction with
          | empty => simp
          | insert x s hx ih =>
            rw [Finset.prod_insert hx]
            exact one_le_mul_of_one_le_of_one_le
              (hs x (Finset.mem_insert_self x s))
              (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
        exact hprod_ge _ fun j hj => by
          have hj_mem : j ∈ Finset.Icc 1 n := by simp only [Finset.mem_Icc] at hj ⊢; omega
          exact h1.trans (ha'' hk1 hj_mem (Finset.mem_Icc.mp hj).1)
      · have hunion : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Icc (k + 1) n := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2
          omega
        have hprod : (∏ j ∈ Finset.Icc 1 k, a j) * d k = 1 := by
          rw [← Finset.prod_union hdisj, ← hunion, ha']
        have hp_le : ∏ j ∈ Finset.Icc 1 k, a j ≤ 1 :=
          Finset.prod_le_one
            (fun j hj => le_of_lt (ha j (by simp only [Finset.mem_Icc] at hj ⊢; omega)))
            (fun j hj => by
              have hj_mem : j ∈ Finset.Icc 1 n := by simp only [Finset.mem_Icc] at hj ⊢; omega
              have hle : j ≤ k + 1 := by simp only [Finset.mem_Icc] at hj; omega
              exact (ha'' hj_mem hk1 hle).trans (le_of_lt h1))
        have hdk_pos : 0 < d k := hd_pos k
        have hmul := mul_le_mul_of_nonneg_right hp_le (le_of_lt hdk_pos)
        linarith
  let f : ℕ → ℝ := fun k => 1 / ((2 : ℝ) ^ k * (1 + d k ^ (2 ^ k)))
  have htel : ∀ m, ∑ i ∈ Finset.Icc 1 m, (f (i - 1) - f i) = f 0 - f m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hterm : ∀ k ∈ Finset.Icc 1 n, f (k - 1) - f k ≤ 1 / b k := by
    intro k hk
    have hk_bounds := Finset.mem_Icc.mp hk
    set u : ℝ := a k ^ (2 ^ (k - 1))
    set v : ℝ := d k ^ (2 ^ (k - 1))
    have huv_eq : u * v = d (k - 1) ^ (2 ^ (k - 1)) := by
      rw [← mul_pow, ← hd_rec k hk]
    have huv : 1 ≤ u * v := by
      rw [huv_eq]
      exact one_le_pow₀ (hd_ge_one (k - 1) (by omega))
    have hpow_nat : 2 ^ (k - 1) * 2 = 2 ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hu2 : u ^ 2 = a k ^ (2 ^ k) := by
      rw [← pow_mul, hpow_nat]
    have hv2 : v ^ 2 = d k ^ (2 ^ k) := by
      rw [← pow_mul, hpow_nat]
    have hkey : 2 / (1 + u * v) ≤ 1 / (1 + u ^ 2) + 1 / (1 + v ^ 2) := by
      have h1 : 0 < 1 + u ^ 2 := by linarith [sq_nonneg u]
      have h2 : 0 < 1 + v ^ 2 := by linarith [sq_nonneg v]
      have h3 : 0 < 1 + u * v := by linarith
      rw [div_add_div _ _ (ne_of_gt h1) (ne_of_gt h2), div_le_div_iff₀ h3 (mul_pos h1 h2)]
      have hdiff : (1 * (1 + v ^ 2) + (1 + u ^ 2) * 1) * (1 + u * v) -
          2 * ((1 + u ^ 2) * (1 + v ^ 2)) = (u - v) ^ 2 * (u * v - 1) := by ring
      have hnn : 0 ≤ (u - v) ^ 2 * (u * v - 1) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr huv)
      linarith
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hdiv := div_le_div_of_nonneg_right hkey (le_of_lt h2k)
    have hpow_real : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hL : (2 / (1 + u * v)) / (2 : ℝ) ^ k = f (k - 1) := by
      simp only [f, huv_eq, hpow_real, div_div]
      rw [show (1 + d (k - 1) ^ (2 ^ (k - 1))) * ((2 : ℝ) ^ (k - 1) * 2) =
            2 * ((2 : ℝ) ^ (k - 1) * (1 + d (k - 1) ^ (2 ^ (k - 1)))) by ring]
      rw [show (2 : ℝ) / (2 * ((2 : ℝ) ^ (k - 1) * (1 + d (k - 1) ^ (2 ^ (k - 1))))) =
            (2 * 1) / (2 * ((2 : ℝ) ^ (k - 1) * (1 + d (k - 1) ^ (2 ^ (k - 1))))) by ring]
      exact mul_div_mul_left 1 _ two_ne_zero
    have hR : (1 / (1 + u ^ 2) + 1 / (1 + v ^ 2)) / (2 : ℝ) ^ k = 1 / b k + f k := by
      simp only [f, hb, hu2, hv2, add_div, div_div]
      ring
    linarith
  have hsum : f 0 - f n ≤ ∑ i ∈ Finset.Icc 1 n, 1 / b i := by
    rw [← htel n]
    exact Finset.sum_le_sum hterm
  have hf0 : f 0 = 1 / 2 := by
    simp only [f, hd0]
    norm_num
  have hfn : f n = 1 / 2 ^ (n + 1) := by
    simp only [f, hdn, one_pow, pow_succ]
    ring
  linarith
