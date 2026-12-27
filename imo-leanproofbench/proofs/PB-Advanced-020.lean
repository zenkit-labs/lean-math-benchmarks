import Mathlib

open scoped Topology

/-
For given positive integers $x$ and $y$, we define a sequence $(a_n)_{n \ge 1}$ as
$$
a_n = \gcd \left( x^n +y , \, (y-x)\left(\sum_{i=0}^{n-1} y^i x^{n-i-1} - 1\right) \right)
$$
for all $n\in \mathbb{N}$. Find all pairs $(x,y)$ of positive integers such that the limit of the sequence $(a_n)$ exists.
-/

/-- Recursive definition of `a x y n` -/
def a (x y : ℤ) (n : ℕ) : ℤ :=
  (x^n + y).gcd ((y - x) * (∑ i ∈ Finset.range n, y^i * x^(n - i - 1 : ℕ) - 1))

/-- All pairs of positive integers x, y where a limit exists -/
def satisfyingPairs : Set (ℤ × ℤ) := {
  (x, y) | (x : ℤ) (_ : 0 < x) (y : ℤ) (_ : 0 < y) (l : ℝ)
  (_ : Filter.atTop.Tendsto (fun n ↦ (a x y n : ℝ)) (𝓝 l))
}

private lemma geom_sum_diff (x y : ℤ) :
    ∀ n : ℕ, (y - x) * (∑ i ∈ Finset.range n, y ^ i * x ^ (n - i - 1 : ℕ)) = y ^ n - x ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have hsum :
        ∑ i ∈ Finset.range n, y ^ i * x ^ (n + 1 - i - 1 : ℕ) =
          x * ∑ i ∈ Finset.range n, y ^ i * x ^ (n - i - 1 : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have hexp : n + 1 - i - 1 = (n - i - 1) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsum]
    have h0 : n + 1 - n - 1 = 0 := by omega
    rw [h0, pow_zero, mul_one]
    have ih := geom_sum_diff x y n
    calc
      (y - x) * (x * ∑ i ∈ Finset.range n, y ^ i * x ^ (n - i - 1 : ℕ) + y ^ n)
          = x * ((y - x) * ∑ i ∈ Finset.range n, y ^ i * x ^ (n - i - 1 : ℕ)) + (y - x) * y ^ n := by ring
      _ = x * (y ^ n - x ^ n) + (y - x) * y ^ n := by rw [ih]
      _ = y ^ (n + 1) - x ^ (n + 1) := by ring

private lemma int_gcd_sub_self_right (u v : ℤ) : Int.gcd u (v - u) = Int.gcd u v := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    · exact Int.gcd_dvd_left u (v - u)
    · have h1 := Int.gcd_dvd_left u (v - u)
      have h2 := Int.gcd_dvd_right u (v - u)
      simpa using dvd_add h2 h1
  · apply Int.dvd_gcd
    · exact Int.gcd_dvd_left u v
    · exact dvd_sub (Int.gcd_dvd_right u v) (Int.gcd_dvd_left u v)

private lemma a_eq_nat_gcd (x y : ℕ) (n : ℕ) :
    a (x : ℤ) (y : ℤ) n = (Nat.gcd (x ^ n + y) (y ^ n + x) : ℤ) := by
  unfold a
  have h1 :
      ((y : ℤ) - x) * (∑ i ∈ Finset.range n, (y : ℤ) ^ i * (x : ℤ) ^ (n - i - 1 : ℕ) - 1) =
        ((y : ℤ) ^ n + x) - ((x : ℤ) ^ n + y) := by
    have hg := geom_sum_diff (x : ℤ) (y : ℤ) n
    linarith
  rw [h1, int_gcd_sub_self_right]
  have hx' : (x : ℤ) ^ n + (y : ℤ) = ((x ^ n + y : ℕ) : ℤ) := by push_cast; rfl
  have hy' : (y : ℤ) ^ n + (x : ℤ) = ((y ^ n + x : ℕ) : ℤ) := by push_cast; rfl
  rw [hx', hy']
  change ((((x ^ n + y : ℕ) : ℤ).gcd ((y ^ n + x : ℕ) : ℤ) : ℕ) : ℤ) = _
  rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]

private lemma eventually_const_of_tendsto (f : ℕ → ℤ) (l : ℝ)
    (ht : Filter.atTop.Tendsto (fun n ↦ (f n : ℝ)) (𝓝 l)) :
    ∃ N : ℕ, ∀ n ≥ N, f n = f N := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (1 / 2) (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 := hN N le_rfl
  have hdist : dist (f n : ℝ) (f N : ℝ) < 1 := by
    have htria := dist_triangle_right (f n : ℝ) (f N : ℝ) l
    linarith
  rw [Real.dist_eq, abs_lt] at hdist
  have hlt1 : (f n : ℝ) - (f N : ℝ) < (1 : ℤ) := by simpa using hdist.2
  have hlt2 : (-1 : ℤ) < (f n : ℝ) - (f N : ℝ) := by simpa using hdist.1
  have hi1 : f n - f N < 1 := by exact_mod_cast hlt1
  have hi2 : -1 < f n - f N := by exact_mod_cast hlt2
  omega

private lemma eq_one_of_eventually_const (x y N : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hconst : ∀ n ≥ N, Nat.gcd (x ^ n + y) (y ^ n + x) = Nat.gcd (x ^ N + y) (y ^ N + x)) :
    x = 1 ∧ y = 1 := by
  set M : ℕ := x * y + 1
  set c : ℕ := Nat.gcd (x ^ N + y) (y ^ N + x)
  have hM_pos : 0 < M := by positivity
  have hcop_x : Nat.Coprime x M := by
    rw [Nat.coprime_comm]
    simp [M]
  have hcop_y : Nat.Coprime y M := by
    rw [Nat.coprime_comm]
    simp [M]
  have hphi_pos : 0 < M.totient := Nat.totient_pos.mpr hM_pos
  set n : ℕ := (N + 1) * M.totient - 1
  have hn_ge : N ≤ n := by
    have : N + 1 ≤ (N + 1) * M.totient := Nat.le_mul_of_pos_right _ hphi_pos
    omega
  have hn_succ : n + 1 = (N + 1) * M.totient := by
    have : 1 ≤ (N + 1) * M.totient := by nlinarith
    omega
  have hM_dvd_xn : M ∣ x ^ n + y := by
    have hpow : x ^ (n + 1) ≡ 1 [MOD M] := by
      rw [hn_succ, mul_comm, pow_mul]
      simpa using (Nat.ModEq.pow_totient hcop_x).pow (N + 1)
    have hmul : x * (x ^ n + y) ≡ 0 [MOD M] := by
      calc
        x * (x ^ n + y) = x ^ (n + 1) + x * y := by ring
        _ ≡ 1 + x * y [MOD M] := hpow.add_right (x * y)
        _ = M := by omega
        _ ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    have hdvd : M ∣ x * (x ^ n + y) := Nat.modEq_zero_iff_dvd.mp hmul
    exact hcop_x.symm.dvd_of_dvd_mul_left hdvd
  have hM_dvd_yn : M ∣ y ^ n + x := by
    have hpow : y ^ (n + 1) ≡ 1 [MOD M] := by
      rw [hn_succ, mul_comm, pow_mul]
      simpa using (Nat.ModEq.pow_totient hcop_y).pow (N + 1)
    have hmul : y * (y ^ n + x) ≡ 0 [MOD M] := by
      calc
        y * (y ^ n + x) = y ^ (n + 1) + x * y := by ring
        _ ≡ 1 + x * y [MOD M] := hpow.add_right (x * y)
        _ = M := by omega
        _ ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    have hdvd : M ∣ y * (y ^ n + x) := Nat.modEq_zero_iff_dvd.mp hmul
    exact hcop_y.symm.dvd_of_dvd_mul_left hdvd
  have hM_dvd_c : M ∣ c := by
    rw [← hconst n hn_ge]
    exact Nat.dvd_gcd hM_dvd_xn hM_dvd_yn
  have hM_dvd_xN : M ∣ x ^ N + y := dvd_trans hM_dvd_c (Nat.gcd_dvd_left _ _)
  have hM_dvd_xN1 : M ∣ x ^ (N + 1) + y := by
    have := hconst (N + 1) (by omega)
    rw [← this] at hM_dvd_c
    exact dvd_trans hM_dvd_c (Nat.gcd_dvd_left _ _)
  have hM_dvd_xdiff : M ∣ x ^ N * (x - 1) := by
    have heq : x ^ (N + 1) + y = (x ^ N + y) + x ^ N * (x - 1) := by
      have : x ^ N * (x - 1) + x ^ N = x ^ N * x := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hx]
      rw [pow_succ]
      omega
    rw [heq] at hM_dvd_xN1
    exact (Nat.dvd_add_right hM_dvd_xN).mp hM_dvd_xN1
  have hM_dvd_xm1 : M ∣ x - 1 := (hcop_x.symm.pow_right N).dvd_of_dvd_mul_left hM_dvd_xdiff
  have hx1 : x = 1 := by
    have hle : x ≤ x * y := Nat.le_mul_of_pos_right x hy
    have hlt : x - 1 < M := by dsimp only [M]; omega
    have hzero : x - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hM_dvd_xm1 hlt
    omega
  have hM_dvd_yN : M ∣ y ^ N + x := dvd_trans hM_dvd_c (Nat.gcd_dvd_right _ _)
  have hM_dvd_yN1 : M ∣ y ^ (N + 1) + x := by
    have := hconst (N + 1) (by omega)
    rw [← this] at hM_dvd_c
    exact dvd_trans hM_dvd_c (Nat.gcd_dvd_right _ _)
  have hM_dvd_ydiff : M ∣ y ^ N * (y - 1) := by
    have heq : y ^ (N + 1) + x = (y ^ N + x) + y ^ N * (y - 1) := by
      have : y ^ N * (y - 1) + y ^ N = y ^ N * y := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hy]
      rw [pow_succ]
      omega
    rw [heq] at hM_dvd_yN1
    exact (Nat.dvd_add_right hM_dvd_yN).mp hM_dvd_yN1
  have hM_dvd_ym1 : M ∣ y - 1 := (hcop_y.symm.pow_right N).dvd_of_dvd_mul_left hM_dvd_ydiff
  have hy1 : y = 1 := by
    have hle : y ≤ x * y := Nat.le_mul_of_pos_left y hx
    have hlt : y - 1 < M := by dsimp only [M]; omega
    have hzero : y - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hM_dvd_ym1 hlt
    omega
  exact ⟨hx1, hy1⟩

theorem PBAdvanced020 : satisfyingPairs = {(1, 1)} := by
  ext ⟨x, y⟩
  simp only [satisfyingPairs, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨x', hx', y', hy', l, hl, rfl, rfl⟩
    obtain ⟨x₀, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hx')
    obtain ⟨y₀, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hy')
    have hx₀ : 0 < x₀ := by omega
    have hy₀ : 0 < y₀ := by omega
    obtain ⟨N, hN⟩ := eventually_const_of_tendsto (a (x₀ : ℤ) (y₀ : ℤ)) l hl
    have hconst : ∀ n ≥ N,
        Nat.gcd (x₀ ^ n + y₀) (y₀ ^ n + x₀) = Nat.gcd (x₀ ^ N + y₀) (y₀ ^ N + x₀) := by
      intro n hn
      have h := hN n hn
      rw [a_eq_nat_gcd, a_eq_nat_gcd] at h
      exact_mod_cast h
    obtain ⟨hx1, hy1⟩ := eq_one_of_eventually_const x₀ y₀ N hx₀ hy₀ hconst
    exact ⟨by exact_mod_cast hx1, by exact_mod_cast hy1⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨1, by norm_num, 1, by norm_num, (2 : ℝ), ?_, rfl, rfl⟩
    have hfun : (fun n ↦ (a 1 1 n : ℝ)) = fun _ ↦ (2 : ℝ) := by
      funext n
      have h := a_eq_nat_gcd 1 1 n
      simp at h
      rw [h]
      norm_num
    rw [hfun]
    exact tendsto_const_nhds
