import Mathlib

open Polynomial

private lemma exists_nat_mul_isIntegral {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ d : ℕ, d ≠ 0 ∧ IsIntegral ℤ ((d : K) * x) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  rcases hx with ⟨q, hq_monic, hq_eval⟩
  set m := q.natDegree
  set d : ℕ := ∏ k ∈ Finset.range m, (q.coeff k).den
  have hd_ne : d ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact (q.coeff k).den_nz
  refine ⟨d, hd_ne, ?_⟩
  let c : ℕ → ℤ := fun k =>
    (d : ℤ) ^ (m - k - 1) * ((d / (q.coeff k).den : ℕ) : ℤ) * (q.coeff k).num
  let p : ℤ[X] := X ^ m + ∑ k ∈ Finset.range m, C (c k) * X ^ k
  refine ⟨p, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr ?_
    intro k hk
    rw [Finset.mem_range] at hk
    calc
      (C (c k) * X ^ k).degree ≤ (C (c k)).degree + (X ^ k).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (k : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by simp)
      _ = (k : WithBot ℕ) := zero_add _
      _ < (m : WithBot ℕ) := WithBot.coe_lt_coe.mpr hk
  · have hc_eq : ∀ k ∈ Finset.range m,
        ((c k : ℤ) : K) = (d : K) ^ (m - k) * algebraMap ℚ K (q.coeff k) := by
      intro k hk
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hdiv : (q.coeff k).den ∣ d := Finset.dvd_prod_of_mem _ hk
      have hden_ne : ((q.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff k).den_nz
      have hrat : ((c k : ℤ) : ℚ) = (d : ℚ) ^ (m - k) * q.coeff k := by
        dsimp only [c]
        push_cast
        have hmul_div : ((d / (q.coeff k).den : ℕ) : ℚ) * ((q.coeff k).den : ℚ) = (d : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdiv
        have hpow : (d : ℚ) ^ (m - k) = (d : ℚ) ^ (m - k - 1) * (d : ℚ) := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt hk_lt)]
        have hq_eq : q.coeff k * ((q.coeff k).den : ℚ) = ((q.coeff k).num : ℚ) :=
          Rat.mul_den_eq_num (q.coeff k)
        calc
          (d : ℚ) ^ (m - k - 1) * ((d / (q.coeff k).den : ℕ) : ℚ) * ((q.coeff k).num : ℚ)
              = (d : ℚ) ^ (m - k - 1) * ((d / (q.coeff k).den : ℕ) : ℚ) *
                (q.coeff k * ((q.coeff k).den : ℚ)) := by rw [hq_eq]
          _ = (d : ℚ) ^ (m - k - 1) *
                (((d / (q.coeff k).den : ℕ) : ℚ) * ((q.coeff k).den : ℚ)) * q.coeff k := by ring
          _ = (d : ℚ) ^ (m - k - 1) * (d : ℚ) * q.coeff k := by rw [hmul_div]
          _ = (d : ℚ) ^ (m - k) * q.coeff k := by rw [← hpow]
      have hmap := congr_arg (algebraMap ℚ K) hrat
      simpa using hmap
    have hq_sum : aeval x q = x ^ m + ∑ k ∈ Finset.range m, algebraMap ℚ K (q.coeff k) * x ^ k := by
      rw [aeval_eq_sum_range, Finset.sum_range_succ, hq_monic.coeff_natDegree, one_smul, add_comm]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro k _
      exact Algebra.smul_def _ _
    have hp_eval : aeval ((d : K) * x) p = (d : K) ^ m * aeval x q := by
      rw [hq_sum]
      simp only [p, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_C]
      simp only [eq_intCast]
      rw [mul_pow, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [hc_eq k hk, mul_pow]
      have hk_le : k ≤ m := le_of_lt (Finset.mem_range.mp hk)
      calc
        (d : K) ^ (m - k) * algebraMap ℚ K (q.coeff k) * ((d : K) ^ k * x ^ k)
            = ((d : K) ^ (m - k) * (d : K) ^ k) * (algebraMap ℚ K (q.coeff k) * x ^ k) := by ring
        _ = (d : K) ^ m * (algebraMap ℚ K (q.coeff k) * x ^ k) := by
            rw [← pow_add, Nat.sub_add_cancel hk_le]
    change aeval ((d : K) * x) p = 0
    rw [hp_eval]
    change (d : K) ^ m * eval₂ (algebraMap ℚ K) x q = 0
    rw [hq_eval, mul_zero]

private lemma mem_closure_inv_clear {K : Type} [Field K] {D : ℤ} (hD : (D : K) ≠ 0)
    {r : K} (hr : r ∈ Subring.closure ({(D : K)⁻¹} : Set K)) :
    ∃ k : ℕ, ∃ a : ℤ, (D : K) ^ k * r = (a : K) := by
  refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hr
  · intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact ⟨1, 1, by simp [mul_inv_cancel₀ hD]⟩
  · exact ⟨0, 0, by simp⟩
  · exact ⟨0, 1, by simp⟩
  · rintro x y _ _ ⟨k₁, a₁, h₁⟩ ⟨k₂, a₂, h₂⟩
    refine ⟨k₁ + k₂, D ^ k₂ * a₁ + D ^ k₁ * a₂, ?_⟩
    push_cast
    calc
      (D : K) ^ (k₁ + k₂) * (x + y)
          = (D : K) ^ k₂ * ((D : K) ^ k₁ * x) + (D : K) ^ k₁ * ((D : K) ^ k₂ * y) := by
            rw [pow_add]; ring
      _ = (D : K) ^ k₂ * (a₁ : K) + (D : K) ^ k₁ * (a₂ : K) := by rw [h₁, h₂]
  · rintro x _ ⟨k, a, h⟩
    refine ⟨k, -a, ?_⟩
    push_cast
    rw [mul_neg, h]
  · rintro x y _ _ ⟨k₁, a₁, h₁⟩ ⟨k₂, a₂, h₂⟩
    refine ⟨k₁ + k₂, a₁ * a₂, ?_⟩
    push_cast
    calc
      (D : K) ^ (k₁ + k₂) * (x * y)
          = ((D : K) ^ k₁ * x) * ((D : K) ^ k₂ * y) := by rw [pow_add]; ring
      _ = (a₁ : K) * (a₂ : K) := by rw [h₁, h₂]

/-- Prove that if $K$ is a field of finite degree over $\mathbb{Q}$ and $x_1, \dots, x_n$ are
finitely many elements of $K$, then the subring $\mathbb{Z}[x_1, \dots, x_n]$ they generate over
$\mathbb{Z}$ is not equal to $K$. -/
theorem int_adjoin_range_ne_top {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) :
    Algebra.adjoin ℤ (Set.range x) ≠ ⊤ := by
  classical
  have hex : ∀ i : Fin n, ∃ d : ℕ, d ≠ 0 ∧ IsIntegral ℤ ((d : K) * x i) :=
    fun i => exists_nat_mul_isIntegral (x i)
  choose d hd_ne hd_int using hex
  let Dnat : ℕ := ∏ i : Fin n, d i
  have hDnat_ne : Dnat ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd_ne i)
  let D : ℤ := (Dnat : ℤ)
  have hD_ne : D ≠ 0 := Int.natCast_ne_zero.mpr hDnat_ne
  have hDK_ne : (D : K) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
  let R : Subring K := Subring.closure ({(D : K)⁻¹} : Set K)
  have hsub : Algebra.adjoin ℤ (Set.range x) ≤ (integralClosure R K).restrictScalars ℤ := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    change IsIntegral R (x i)
    have hD_mul_int : IsIntegral ℤ ((D : K) * x i) := by
      have hprod : Dnat = (∏ j ∈ Finset.univ.erase i, d j) * d i := by
        simpa [Dnat] using (Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i)).symm
      have hEq : (D : K) * x i = (((∏ j ∈ Finset.univ.erase i, d j : ℕ) : ℤ) : K) * ((d i : K) * x i) := by
        simp only [D, hprod]
        push_cast
        ring
      rw [hEq]
      exact (isIntegral_algebraMap (R := ℤ)).mul (hd_int i)
    have hD_mul_R : IsIntegral R ((D : K) * x i) := hD_mul_int.tower_top
    have hinv_mem : (D : K)⁻¹ ∈ R := Subring.subset_closure (Set.mem_singleton _)
    have hinv_R : IsIntegral R ((D : K)⁻¹) := by
      simpa using (isIntegral_algebraMap (R := R) (A := K) (x := ⟨(D : K)⁻¹, hinv_mem⟩))
    have hxi : x i = (D : K)⁻¹ * ((D : K) * x i) := by
      rw [← mul_assoc, inv_mul_cancel₀ hDK_ne, one_mul]
    rw [hxi]
    exact hinv_R.mul hD_mul_R
  intro htop
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (Dnat + 1)
  have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hp_int : IsIntegral R ((p : K)⁻¹) := by
    have hmem : (p : K)⁻¹ ∈ (integralClosure R K).restrictScalars ℤ := by
      apply hsub
      rw [htop]
      trivial
    exact hmem
  rcases hp_int with ⟨f, hf_monic, hf_eval⟩
  set m := f.natDegree
  have hclear : ∀ i : ℕ, ∃ k : ℕ, ∃ a : ℤ, (D : K) ^ k * ((f.coeff i : R) : K) = (a : K) :=
    fun i => mem_closure_inv_clear hDK_ne (f.coeff i).2
  choose kf af hkf using hclear
  let N : ℕ := ∑ i ∈ Finset.range m, kf i
  let b : ℕ → ℤ := fun i => D ^ (N - kf i) * af i
  have hb : ∀ i ∈ Finset.range m, (D : K) ^ N * ((f.coeff i : R) : K) = (b i : K) := by
    intro i hi
    have hle : kf i ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    dsimp only [b]
    push_cast
    calc
      (D : K) ^ N * ((f.coeff i : R) : K)
          = (D : K) ^ (N - kf i) * ((D : K) ^ kf i * ((f.coeff i : R) : K)) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      _ = (D : K) ^ (N - kf i) * (af i : K) := by rw [hkf i]
  have hf_sum : aeval ((p : K)⁻¹) f =
      ((p : K)⁻¹) ^ m + ∑ i ∈ Finset.range m, ((f.coeff i : R) : K) * ((p : K)⁻¹) ^ i := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hf_monic.coeff_natDegree, one_smul, add_comm]
    congr 1
  have hzeroK : ((D ^ N + ∑ i ∈ Finset.range m, b i * (p : ℤ) ^ (m - i) : ℤ) : K) = 0 := by
    have hmul0 : (D : K) ^ N * (p : K) ^ m * aeval ((p : K)⁻¹) f = 0 := by
      change (D : K) ^ N * (p : K) ^ m * eval₂ (algebraMap R K) ((p : K)⁻¹) f = 0
      rw [hf_eval, mul_zero]
    rw [hf_sum, mul_add, Finset.mul_sum] at hmul0
    have hterm1 : (D : K) ^ N * (p : K) ^ m * ((p : K)⁻¹) ^ m = (D : K) ^ N := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hpK_ne, one_pow, mul_one]
    have hterm2 : ∑ i ∈ Finset.range m,
        (D : K) ^ N * (p : K) ^ m * (((f.coeff i : R) : K) * ((p : K)⁻¹) ^ i) =
        ∑ i ∈ Finset.range m, (b i : K) * (p : K) ^ (m - i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi_le : i ≤ m := le_of_lt (Finset.mem_range.mp hi)
      have hpowp : (p : K) ^ m * ((p : K)⁻¹) ^ i = (p : K) ^ (m - i) := by
        have hpm : (p : K) ^ m = (p : K) ^ (m - i) * (p : K) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hi_le]
        rw [hpm, mul_assoc, ← mul_pow, mul_inv_cancel₀ hpK_ne, one_pow, mul_one]
      calc
        (D : K) ^ N * (p : K) ^ m * (((f.coeff i : R) : K) * ((p : K)⁻¹) ^ i)
            = ((D : K) ^ N * ((f.coeff i : R) : K)) * ((p : K) ^ m * ((p : K)⁻¹) ^ i) := by ring
        _ = (b i : K) * (p : K) ^ (m - i) := by rw [hb i hi, hpowp]
    rw [hterm1, hterm2] at hmul0
    push_cast
    exact hmul0
  have hzeroZ : D ^ N + ∑ i ∈ Finset.range m, b i * (p : ℤ) ^ (m - i) = 0 := by
    exact_mod_cast hzeroK
  have hp_dvd_sum : (p : ℤ) ∣ ∑ i ∈ Finset.range m, b i * (p : ℤ) ^ (m - i) := by
    refine Finset.dvd_sum ?_
    intro i hi
    have hpos : 0 < m - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (Nat.ne_of_gt hpos)) _
  have hp_dvd_DN : (p : ℤ) ∣ D ^ N := by
    have hEq : D ^ N = -(∑ i ∈ Finset.range m, b i * (p : ℤ) ^ (m - i)) := eq_neg_of_add_eq_zero_left hzeroZ
    rw [hEq]
    exact dvd_neg.mpr hp_dvd_sum
  have hp_dvd_nat : p ∣ Dnat ^ N := by
    have : (p : ℤ) ∣ ((Dnat ^ N : ℕ) : ℤ) := by simpa [D] using hp_dvd_DN
    exact Int.ofNat_dvd.mp this
  have hp_dvd_Dnat : p ∣ Dnat := hp_prime.dvd_of_dvd_pow hp_dvd_nat
  have hp_le : p ≤ Dnat := Nat.le_of_dvd (Nat.pos_of_ne_zero hDnat_ne) hp_dvd_Dnat
  omega
