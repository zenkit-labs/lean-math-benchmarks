import Mathlib

/-
For any positive integer $n$, let $\delta(n)$ be the largest odd divisor of $n$. Prove for any $N>0$ that we have
\[
\left| \sum_{n=1}^N \frac{\delta(n)}{n}- \frac{2}{3}N \right| <1.
\]
-/

private def S (δ : ℕ → ℕ) (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc 1 N, (δ n : ℚ) / n

private lemma delta_spec {δ : ℕ → ℕ} (hδ : ∀ n, δ n = (n.divisors.filter Odd).sup id)
    (n : ℕ) (hn : 0 < n) :
    Odd (δ n) ∧ δ n ∣ n ∧ ∀ d, Odd d → d ∣ n → d ≤ δ n := by
  let s := n.divisors.filter Odd
  have h1 : (1 : ℕ) ∈ s := by
    simp [s, Nat.mem_divisors, Nat.ne_of_gt hn]
  have hne : s.Nonempty := ⟨1, h1⟩
  obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup s hne id
  have hd' := Finset.mem_filter.mp hd
  have hδeq : δ n = d := by rw [hδ n, hsup]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hδeq]; exact hd'.2
  · rw [hδeq]; exact (Nat.mem_divisors.mp hd'.1).1
  · intro e he hde
    have hmem : e ∈ s := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hde, Nat.ne_of_gt hn⟩, he⟩
    have := Finset.le_sup (f := id) hmem
    simpa [s, hδ n] using this

private lemma delta_odd {δ : ℕ → ℕ} (hδ : ∀ n, δ n = (n.divisors.filter Odd).sup id)
    {n : ℕ} (hn : Odd n) : δ n = n := by
  have hpos : 0 < n := by rcases hn with ⟨k, rfl⟩; omega
  obtain ⟨_, hdvd, hmax⟩ := delta_spec hδ n hpos
  exact le_antisymm (Nat.le_of_dvd hpos hdvd) (hmax n hn dvd_rfl)

private lemma odd_dvd_of_dvd_two_mul {d m : ℕ} (hodd : Odd d) (h : d ∣ 2 * m) : d ∣ m := by
  have hcop : d.Coprime 2 := Nat.coprime_two_right.mpr hodd
  exact hcop.dvd_of_dvd_mul_right (by simpa [mul_comm] using h)

private lemma delta_two_mul {δ : ℕ → ℕ} (hδ : ∀ n, δ n = (n.divisors.filter Odd).sup id)
    {m : ℕ} (hm : 0 < m) : δ (2 * m) = δ m := by
  obtain ⟨ho2, hd2, hmax2⟩ := delta_spec hδ (2 * m) (by omega)
  obtain ⟨ho1, hd1, hmax1⟩ := delta_spec hδ m hm
  apply le_antisymm
  · exact hmax1 (δ (2 * m)) ho2 (odd_dvd_of_dvd_two_mul ho2 hd2)
  · exact hmax2 (δ m) ho1 (dvd_mul_of_dvd_right hd1 2)

private lemma term_odd {δ : ℕ → ℕ} (hδ : ∀ n, δ n = (n.divisors.filter Odd).sup id)
    {n : ℕ} (hn : Odd n) : (δ n : ℚ) / n = 1 := by
  have hpos : 0 < n := by rcases hn with ⟨k, rfl⟩; omega
  rw [delta_odd hδ hn]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  exact div_self hnq

private lemma term_even {δ : ℕ → ℕ} (hδ : ∀ n, δ n = (n.divisors.filter Odd).sup id)
    {m : ℕ} (hm : 0 < m) :
    (δ (2 * m) : ℚ) / ((2 * m : ℕ) : ℚ) = ((δ m : ℚ) / m) / 2 := by
  rw [delta_two_mul hδ hm]
  push_cast
  ring

private lemma S_succ (δ : ℕ → ℕ) (k : ℕ) :
    S δ (k + 1) = S δ k + (δ (k + 1) : ℚ) / ((k + 1 : ℕ) : ℚ) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega)]

private lemma S_two_mul {δ : ℕ → ℕ} (hδ : ∀ n, δ n = (n.divisors.filter Odd).sup id)
    (q : ℕ) : S δ (2 * q) = (q : ℚ) + S δ q / 2 := by
  induction q with
  | zero => simp [S]
  | succ q ih =>
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
    rw [S_succ, S_succ, S_succ, ih]
    have hodd : (δ (2 * q + 1) : ℚ) / ((2 * q + 1 : ℕ) : ℚ) = 1 :=
      term_odd hδ ⟨q, rfl⟩
    have heven : (δ (2 * q + 1 + 1) : ℚ) / ((2 * q + 1 + 1 : ℕ) : ℚ) =
        ((δ (q + 1) : ℚ) / ((q + 1 : ℕ) : ℚ)) / 2 := by
      rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega]
      exact term_even hδ (Nat.succ_pos q)
    rw [hodd, heven]
    push_cast
    ring

theorem PBBasic019
    (δ : ℕ → ℕ) (hδ : ∀ n, δ n = (n.divisors.filter Odd).sup id)
    (N : ℕ) (hN : 0 < N) :
    |∑ n ∈ Finset.Icc 1 N, (δ n : ℚ) / n - 2 / 3 * N| < 1 := by
  change |S δ N - 2 / 3 * (N : ℚ)| < 1
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases Nat.even_or_odd N with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hNq : 0 < q := by omega
      rw [show N = 2 * q by omega]
      rw [S_two_mul hδ q]
      have ihq := ih q (by omega) hNq
      have hcalc : (q : ℚ) + S δ q / 2 - 2 / 3 * ((2 * q : ℕ) : ℚ) =
          (S δ q - 2 / 3 * q) / 2 := by
        push_cast
        ring
      rw [hcalc, abs_div]
      norm_num
      linarith
    · rw [show N = 2 * q + 1 by omega]
      rw [S_succ, S_two_mul hδ q]
      have hodd : (δ (2 * q + 1) : ℚ) / ((2 * q + 1 : ℕ) : ℚ) = 1 :=
        term_odd hδ ⟨q, rfl⟩
      rw [hodd]
      by_cases hq0 : q = 0
      · subst q; norm_num [S]
      · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
        have ihq := ih q (by omega) hqpos
        have hcalc : (q : ℚ) + S δ q / 2 + 1 - 2 / 3 * ((2 * q + 1 : ℕ) : ℚ) =
            (S δ q - 2 / 3 * q) / 2 + 1 / 3 := by
          push_cast
          ring
        rw [hcalc]
        rw [abs_lt] at ihq ⊢
        constructor <;> linarith
