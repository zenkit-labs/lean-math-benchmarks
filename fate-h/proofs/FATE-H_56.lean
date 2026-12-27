import Mathlib

open Polynomial

/- Prove that for $n$ odd, $n>1$, $\Phi_{2n}(x) = \Phi_n(-x)$, where $\Phi_n$ is the $n$th
cyclotomic polynomial over \mathbb{Q}.-/
theorem cyclotomic_two_mul_eq_cyclotomic_comp_neg {n : ℕ} (hn : Odd n) (hn' : 1 < n) :
    Polynomial.cyclotomic (2 * n) ℚ = (Polynomial.cyclotomic n ℚ).comp (-X) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn0 : 0 < n := by omega
    have h2n0 : 0 < 2 * n := by omega
    have h1 : ∏ d ∈ n.divisors, Polynomial.cyclotomic d ℚ = X ^ n - 1 :=
      Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn0 ℚ
    have h2 : ∏ d ∈ (2 * n).divisors, Polynomial.cyclotomic d ℚ = X ^ (2 * n) - 1 :=
      Polynomial.prod_cyclotomic_eq_X_pow_sub_one h2n0 ℚ
    have hdiv_eq : (2 * n).divisors = n.divisors ∪ n.divisors.image (2 * ·) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, ne_eq]
      constructor
      · rintro ⟨hd, h2n_ne⟩
        have hn_ne : n ≠ 0 := by omega
        by_cases h2d : 2 ∣ d
        · right
          rcases h2d with ⟨k, rfl⟩
          refine ⟨k, ⟨?_, hn_ne⟩, rfl⟩
          exact (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp hd
        · left
          refine ⟨?_, hn_ne⟩
          have hcop : Nat.Coprime d 2 := by
            rw [Nat.coprime_comm]
            exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2d
          exact hcop.dvd_of_dvd_mul_left hd
      · rintro (⟨hd, hn_ne⟩ | ⟨k, ⟨hk, hn_ne⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hd 2, by omega⟩
        · exact ⟨mul_dvd_mul_left 2 hk, by omega⟩
    have hdisj : Disjoint n.divisors (n.divisors.image (2 * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Nat.mem_divisors] at hd1
      rw [Finset.mem_image] at hd2
      rcases hd2 with ⟨k, _, rfl⟩
      have hodd : Odd (2 * k) := hn.of_dvd_nat hd1.1
      rcases hodd with ⟨m, hm⟩
      omega
    have hprod2n : ∏ d ∈ (2 * n).divisors, Polynomial.cyclotomic d ℚ =
        (∏ d ∈ n.divisors, Polynomial.cyclotomic d ℚ) *
        (∏ d ∈ n.divisors, Polynomial.cyclotomic (2 * d) ℚ) := by
      rw [hdiv_eq, Finset.prod_union hdisj, Finset.prod_image]
      intro a _ b _ hab
      omega
    have hXn_sub_ne : (X ^ n - 1 : ℚ[X]) ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      have hne0 : n ≠ 0 := by omega
      simp [hne0] at this
    have hprod2 : ∏ d ∈ n.divisors, Polynomial.cyclotomic (2 * d) ℚ = X ^ n + 1 := by
      apply mul_left_cancel₀ hXn_sub_ne
      calc
        (X ^ n - 1) * ∏ d ∈ n.divisors, Polynomial.cyclotomic (2 * d) ℚ
            = (∏ d ∈ n.divisors, Polynomial.cyclotomic d ℚ) *
              ∏ d ∈ n.divisors, Polynomial.cyclotomic (2 * d) ℚ := by rw [h1]
        _ = ∏ d ∈ (2 * n).divisors, Polynomial.cyclotomic d ℚ := hprod2n.symm
        _ = X ^ (2 * n) - 1 := h2
        _ = (X ^ n - 1) * (X ^ n + 1) := by
            rw [mul_comm 2 n, pow_mul]
            ring
    have hcomp_prod : ∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℚ).comp (-X) = -(X ^ n + 1) := by
      have hcomp := congrArg (Polynomial.compRingHom (-X : ℚ[X])) h1
      rw [map_prod] at hcomp
      simp only [Polynomial.coe_compRingHom_apply] at hcomp
      rw [hcomp]
      rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
      rw [hn.neg_pow]
      ring
    have h1_mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
    let s := n.divisors.erase 1
    have hsplit1 : (X + 1) * ∏ d ∈ s, Polynomial.cyclotomic (2 * d) ℚ = X ^ n + 1 := by
      have hm := Finset.mul_prod_erase n.divisors (fun d => Polynomial.cyclotomic (2 * d) ℚ) h1_mem
      dsimp only at hm
      rw [mul_one, Polynomial.cyclotomic_two] at hm
      exact hm.trans hprod2
    have hsplit2 : -(X + 1) * ∏ d ∈ s, (Polynomial.cyclotomic d ℚ).comp (-X) = -(X ^ n + 1) := by
      have hm := Finset.mul_prod_erase n.divisors (fun d => (Polynomial.cyclotomic d ℚ).comp (-X)) h1_mem
      dsimp only at hm
      rw [Polynomial.cyclotomic_one, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp] at hm
      have hneg : (-X - 1 : ℚ[X]) = -(X + 1) := by ring
      rw [hneg] at hm
      exact hm.trans hcomp_prod
    have hXp1_ne : (X + 1 : ℚ[X]) ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    have hs_eq : ∏ d ∈ s, Polynomial.cyclotomic (2 * d) ℚ =
        ∏ d ∈ s, (Polynomial.cyclotomic d ℚ).comp (-X) := by
      apply mul_left_cancel₀ hXp1_ne
      rw [hsplit1]
      have hsplit2' : (X + 1) * ∏ d ∈ s, (Polynomial.cyclotomic d ℚ).comp (-X) = X ^ n + 1 := by
        apply neg_injective
        rw [← neg_mul]
        exact hsplit2
      exact hsplit2'.symm
    have hn_mem_s : n ∈ s := by
      simp only [s, Finset.mem_erase, Nat.mem_divisors]
      exact ⟨by omega, dvd_rfl, by omega⟩
    let t := s.erase n
    have ht_eq : ∏ d ∈ t, Polynomial.cyclotomic (2 * d) ℚ =
        ∏ d ∈ t, (Polynomial.cyclotomic d ℚ).comp (-X) := by
      apply Finset.prod_congr rfl
      intro d hd
      simp only [t, s, Finset.mem_erase, Nat.mem_divisors] at hd
      rcases hd with ⟨hd_ne_n, hd_ne_1, hd_dvd, _⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn0
      have hd_le : d ≤ n := Nat.le_of_dvd hn0 hd_dvd
      have hd_lt : d < n := lt_of_le_of_ne hd_le hd_ne_n
      have hd_gt1 : 1 < d := by omega
      have hd_odd : Odd d := hn.of_dvd_nat hd_dvd
      exact ih d hd_lt hd_odd hd_gt1
    have ht_ne : ∏ d ∈ t, Polynomial.cyclotomic (2 * d) ℚ ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro d _
      exact Polynomial.cyclotomic_ne_zero (2 * d) ℚ
    have hfinal1 : Polynomial.cyclotomic (2 * n) ℚ * ∏ d ∈ t, Polynomial.cyclotomic (2 * d) ℚ =
        ∏ d ∈ s, Polynomial.cyclotomic (2 * d) ℚ :=
      Finset.mul_prod_erase s (fun d => Polynomial.cyclotomic (2 * d) ℚ) hn_mem_s
    have hfinal2 : (Polynomial.cyclotomic n ℚ).comp (-X) * ∏ d ∈ t, (Polynomial.cyclotomic d ℚ).comp (-X) =
        ∏ d ∈ s, (Polynomial.cyclotomic d ℚ).comp (-X) :=
      Finset.mul_prod_erase s (fun d => (Polynomial.cyclotomic d ℚ).comp (-X)) hn_mem_s
    apply mul_right_cancel₀ ht_ne
    rw [hfinal1, hs_eq, ← hfinal2, ht_eq]
