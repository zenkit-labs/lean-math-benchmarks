import Mathlib

private lemma pow_odd_mod3 (t : ℕ) : 2 ^ (2 * t + 1) % 3 = 2 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hpow : 2 ^ (2 * (t + 1) + 1) = 4 * 2 ^ (2 * t + 1) := by
      have : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
      rw [this, pow_add]
      ring
    rw [hpow, Nat.mul_mod, ih]

private lemma PB029_forward (k : ℕ) (hk : 0 < k) (hodd : Odd k) :
    ¬ ∀ n > (0 : ℕ), ∃ (m : ℕ),
      1 / (n + 1 : ℚ) * ∑ i ∈ Finset.range (n + 1), n.choose i ^ k = m := by
  intro h
  obtain ⟨m, hm⟩ := h 2 (by omega)
  have hsum : (∑ i ∈ Finset.range (2 + 1), (2 : ℕ).choose i ^ k)
      = 2 + 2 ^ k := by
    simp [Finset.sum_range_succ, Nat.choose]
    omega
  rw [hsum] at hm
  norm_num at hm
  have hmul : (2 : ℚ) + 2 ^ k = 3 * m := by
    linarith
  have hmod : ((2 : ℕ) + 2 ^ k) % 3 = 1 := by
    have h2 : 2 ^ k % 3 = 2 := by
      rcases hodd with ⟨t, rfl⟩
      exact pow_odd_mod3 t
    omega
  have hval : ((3 * m : ℕ) : ℚ) = ((2 : ℕ) + 2 ^ k : ℚ) := by
    push_cast; linarith
  have hnat : 3 * m = 2 + 2 ^ k := by exact_mod_cast hval
  omega

private lemma pb029_zmod_cancel_left {M a : ℕ} (hcop : Nat.Coprime a M) {x y : ZMod M}
    (h : (a : ZMod M) * x = (a : ZMod M) * y) : x = y := by
  have hbez := Nat.gcd_eq_gcd_ab a M
  rw [hcop.gcd_eq_one] at hbez
  have hz : (1 : ZMod M) = (a : ZMod M) * (Nat.gcdA a M : ZMod M) := by
    have hc := congrArg (Int.cast (R := ZMod M)) hbez
    simpa [ZMod.natCast_self] using hc
  calc x = 1 * x := (one_mul x).symm
    _ = ((a : ZMod M) * (Nat.gcdA a M : ZMod M)) * x := by rw [← hz]
    _ = (Nat.gcdA a M : ZMod M) * ((a : ZMod M) * x) := by ring
    _ = (Nat.gcdA a M : ZMod M) * ((a : ZMod M) * y) := by rw [h]
    _ = ((a : ZMod M) * (Nat.gcdA a M : ZMod M)) * y := by ring
    _ = 1 * y := by rw [← hz]
    _ = y := one_mul y

private lemma pb029_sum_range_mul (f : ℕ → ℕ) (a b : ℕ) :
    ∑ i ∈ Finset.range (a * b), f i =
      ∑ j ∈ Finset.range b, ∑ t ∈ Finset.range a, f (a * j + t) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma pb029_choose_block_zmod {p r n n' : ℕ} (hp : p.Prime)
    (hdiv : p ^ (r + 1) ∣ n + 1) (hn : n + 1 = p * (n' + 1))
    {j : ℕ} (hj : j ≤ n') :
    ∀ t < p, ((n.choose (p * j + t) : ℕ) : ZMod (p ^ (r + 1))) =
      (-1 : ZMod (p ^ (r + 1))) ^ t * (n.choose (p * j) : ZMod (p ^ (r + 1))) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ht' : t < p := by omega
    have hrec := Nat.choose_succ_right_eq n (p * j + t)
    have hle : p * j + t ≤ n := by
      have : p * j + (t + 1) ≤ p * (n' + 1) := by nlinarith
      omega
    have hsum : (n - (p * j + t)) + (p * j + t + 1) = n + 1 := by omega
    have hzero : ((n + 1 : ℕ) : ZMod (p ^ (r + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff (n + 1) (p ^ (r + 1))).mpr hdiv
    have hneg : ((n - (p * j + t) : ℕ) : ZMod (p ^ (r + 1))) =
        -((p * j + t + 1 : ℕ) : ZMod (p ^ (r + 1))) := by
      have hc := congrArg (Nat.cast (R := ZMod (p ^ (r + 1)))) hsum
      rw [Nat.cast_add, hzero] at hc
      linear_combination hc
    have hcop : Nat.Coprime (p * j + t + 1) (p ^ (r + 1)) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have hd1 : p ∣ t + 1 := by
        have := (Nat.dvd_add_right (dvd_mul_right p j)).mp (by simpa [add_assoc] using hd)
        exact this
      have hle_p := Nat.le_of_dvd (by omega) hd1
      omega
    have hz := congrArg (Nat.cast (R := ZMod (p ^ (r + 1)))) hrec
    rw [Nat.cast_mul, Nat.cast_mul, hneg] at hz
    have hmul : ((p * j + t + 1 : ℕ) : ZMod (p ^ (r + 1))) *
          (n.choose (p * j + t + 1) : ZMod (p ^ (r + 1))) =
        ((p * j + t + 1 : ℕ) : ZMod (p ^ (r + 1))) *
          (-(n.choose (p * j + t) : ZMod (p ^ (r + 1)))) := by
      linear_combination hz
    have hstep := pb029_zmod_cancel_left hcop hmul
    rw [show p * j + (t + 1) = p * j + t + 1 by omega, hstep, ih ht']
    ring

private lemma pb029_choose_step_m (n p j m : ℕ) :
    (∏ t ∈ Finset.range m, (p * j + t + 1)) * n.choose (p * j + m) =
      (∏ t ∈ Finset.range m, (n - (p * j + t))) * n.choose (p * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hrec := Nat.choose_succ_right_eq n (p * j + m)
    have hadd : p * j + (m + 1) = p * j + m + 1 := by omega
    rw [hadd]
    calc (∏ t ∈ Finset.range m, (p * j + t + 1)) * (p * j + m + 1) * n.choose (p * j + m + 1)
        = (∏ t ∈ Finset.range m, (p * j + t + 1)) * (n.choose (p * j + m + 1) * (p * j + m + 1)) := by ring
      _ = (∏ t ∈ Finset.range m, (p * j + t + 1)) * (n.choose (p * j + m) * (n - (p * j + m))) := by rw [hrec]
      _ = ((∏ t ∈ Finset.range m, (p * j + t + 1)) * n.choose (p * j + m)) * (n - (p * j + m)) := by ring
      _ = ((∏ t ∈ Finset.range m, (n - (p * j + t))) * n.choose (p * j)) * (n - (p * j + m)) := by rw [ih]
      _ = (∏ t ∈ Finset.range m, (n - (p * j + t))) * (n - (p * j + m)) * n.choose (p * j) := by ring

private lemma pb029_choose_step_p {n n' p j : ℕ} (hp : 0 < p)
    (hn : n + 1 = p * (n' + 1)) (hj : j ≤ n') :
    (∏ t ∈ Finset.range (p - 1), (p * j + t + 1)) * (j + 1) * n.choose (p * (j + 1)) =
      (∏ t ∈ Finset.range (p - 1), (n - (p * j + t))) * (n' - j) * n.choose (p * j) := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have h := pb029_choose_step_m n p j (p - 1 + 1)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, hp1] at h
  have hL : p * j + (p - 1) + 1 = p * (j + 1) := by
    have : p * j + p = p * (j + 1) := by ring
    omega
  have hR : n - (p * j + (p - 1)) = p * (n' - j) := by
    have hmul : p * (n' - j) + p * j + p = p * (n' + 1) := by
      rw [← mul_add, Nat.sub_add_cancel hj, mul_add, mul_one]
    omega
  have harg : p * j + p = p * (j + 1) := by ring
  rw [hL, hR, harg] at h
  apply Nat.eq_of_mul_eq_mul_left hp
  linarith

private lemma pb029_choose_mul_exact {n n' p : ℕ} (hp : 0 < p) (hn : n + 1 = p * (n' + 1)) :
    ∀ j ≤ n',
      (∏ s ∈ Finset.range j, ∏ t ∈ Finset.range (p - 1), (p * s + t + 1)) * n.choose (p * j) =
        (∏ s ∈ Finset.range j, ∏ t ∈ Finset.range (p - 1), (n - (p * s + t))) * n'.choose j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : j ≤ n' := by omega
    have hstep := pb029_choose_step_p hp hn hj'
    have hrec := Nat.choose_succ_right_eq n' j
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j)
    calc (j + 1) * ((∏ s ∈ Finset.range j, ∏ t ∈ Finset.range (p - 1), (p * s + t + 1)) *
            (∏ t ∈ Finset.range (p - 1), (p * j + t + 1)) * n.choose (p * (j + 1)))
        = (∏ s ∈ Finset.range j, ∏ t ∈ Finset.range (p - 1), (p * s + t + 1)) *
            ((∏ t ∈ Finset.range (p - 1), (p * j + t + 1)) * (j + 1) * n.choose (p * (j + 1))) := by ring
      _ = (∏ s ∈ Finset.range j, ∏ t ∈ Finset.range (p - 1), (p * s + t + 1)) *
            ((∏ t ∈ Finset.range (p - 1), (n - (p * j + t))) * (n' - j) * n.choose (p * j)) := by rw [hstep]
      _ = (∏ t ∈ Finset.range (p - 1), (n - (p * j + t))) * (n' - j) *
            ((∏ s ∈ Finset.range j, ∏ t ∈ Finset.range (p - 1), (p * s + t + 1)) * n.choose (p * j)) := by ring
      _ = (∏ t ∈ Finset.range (p - 1), (n - (p * j + t))) * (n' - j) *
            ((∏ s ∈ Finset.range j, ∏ t ∈ Finset.range (p - 1), (n - (p * s + t))) * n'.choose j) := by rw [ih hj']
      _ = (∏ s ∈ Finset.range j, ∏ t ∈ Finset.range (p - 1), (n - (p * s + t))) *
            (∏ t ∈ Finset.range (p - 1), (n - (p * j + t))) * (n'.choose j * (n' - j)) := by ring
      _ = (∏ s ∈ Finset.range j, ∏ t ∈ Finset.range (p - 1), (n - (p * s + t))) *
            (∏ t ∈ Finset.range (p - 1), (n - (p * j + t))) * (n'.choose (j + 1) * (j + 1)) := by rw [← hrec]
      _ = (j + 1) * ((∏ s ∈ Finset.range j, ∏ t ∈ Finset.range (p - 1), (n - (p * s + t))) *
            (∏ t ∈ Finset.range (p - 1), (n - (p * j + t))) * n'.choose (j + 1)) := by ring

private lemma pb029_choose_mul_pow_zmod {p r n n' m : ℕ} (hp : p.Prime)
    (hdiv : p ^ (r + 1) ∣ n + 1) (hn : n + 1 = p * (n' + 1))
    {j : ℕ} (hj : j ≤ n') :
    ((n.choose (p * j) ^ (2 * m) : ℕ) : ZMod (p ^ r)) =
      ((n'.choose j ^ (2 * m) : ℕ) : ZMod (p ^ r)) := by
  set A := ∏ s ∈ Finset.range j, ∏ t ∈ Finset.range (p - 1), (p * s + t + 1)
  set B := ∏ s ∈ Finset.range j, ∏ t ∈ Finset.range (p - 1), (n - (p * s + t))
  have hex := pb029_choose_mul_exact hp.pos hn j hj
  have hdiv_r : p ^ r ∣ n + 1 := dvd_trans (pow_dvd_pow p (Nat.le_succ r)) hdiv
  have hzero : ((n + 1 : ℕ) : ZMod (p ^ r)) = 0 :=
    (ZMod.natCast_eq_zero_iff (n + 1) (p ^ r)).mpr hdiv_r
  have hBA : (B : ZMod (p ^ r)) = ((-1 : ZMod (p ^ r)) ^ (p - 1)) ^ j * (A : ZMod (p ^ r)) := by
    simp only [A, B, Nat.cast_prod]
    have hinner : ∀ s ∈ Finset.range j,
        (∏ t ∈ Finset.range (p - 1), ((n - (p * s + t) : ℕ) : ZMod (p ^ r))) =
          (-1 : ZMod (p ^ r)) ^ (p - 1) *
            ∏ t ∈ Finset.range (p - 1), ((p * s + t + 1 : ℕ) : ZMod (p ^ r)) := by
      intro s hs
      have hsj : s < j := Finset.mem_range.mp hs
      have hterm : ∀ t ∈ Finset.range (p - 1),
          ((n - (p * s + t) : ℕ) : ZMod (p ^ r)) =
            (-1 : ZMod (p ^ r)) * ((p * s + t + 1 : ℕ) : ZMod (p ^ r)) := by
        intro t ht
        have htp : t < p - 1 := Finset.mem_range.mp ht
        have hle : p * s + t ≤ n := by
          have hp2 : 2 ≤ p := hp.two_le
          have htp' : t + 1 < p := by omega
          have hs' : s ≤ n' := by omega
          have : p * s + (t + 1) ≤ p * (n' + 1) := by nlinarith
          omega
        have hsum : (n - (p * s + t)) + (p * s + t + 1) = n + 1 := by omega
        have hc := congrArg (Nat.cast (R := ZMod (p ^ r))) hsum
        rw [Nat.cast_add, hzero] at hc
        linear_combination hc
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hcop : Nat.Coprime A (p ^ r) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.prod_left
    intro s _
    apply Nat.Coprime.prod_left
    intro t ht
    have htp : t < p - 1 := Finset.mem_range.mp ht
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have hd1 : p ∣ t + 1 := (Nat.dvd_add_right (dvd_mul_right p s)).mp (by simpa [add_assoc] using hd)
    have hle_p := Nat.le_of_dvd (by omega) hd1
    omega
  have hz : (A : ZMod (p ^ r)) * (n.choose (p * j) : ZMod (p ^ r)) =
      (A : ZMod (p ^ r)) * (((-1 : ZMod (p ^ r)) ^ (p - 1)) ^ j * (n'.choose j : ZMod (p ^ r))) := by
    have hex' : A * n.choose (p * j) = B * n'.choose j := hex
    have hc := congrArg (Nat.cast (R := ZMod (p ^ r))) hex'
    rw [Nat.cast_mul, Nat.cast_mul, hBA] at hc
    linear_combination hc
  have heq := pb029_zmod_cancel_left hcop hz
  have hsign : ((((-1 : ZMod (p ^ r)) ^ (p - 1)) ^ j) ^ (2 * m)) = 1 := by
    rw [← pow_mul, ← pow_mul, show (p - 1) * (j * (2 * m)) = 2 * ((p - 1) * j * m) by ring,
      pow_mul]
    norm_num
  push_cast
  rw [heq, mul_pow, hsign, one_mul]

private lemma pb029_prime_pow_dvd (p : ℕ) (hp : p.Prime) (m : ℕ) :
    ∀ r n, p ^ r ∣ n + 1 → p ^ r ∣ ∑ i ∈ Finset.range (n + 1), n.choose i ^ (2 * m) := by
  intro r
  induction r with
  | zero => intro n _; simp
  | succ r ih =>
    intro n hdiv
    have hpdvd : p ∣ n + 1 := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero r)) hdiv
    rcases hpdvd with ⟨q, hq⟩
    have hqpos : 0 < q := by
      by_contra h0
      have : q = 0 := by omega
      subst this; omega
    set n' := q - 1
    have hn : n + 1 = p * (n' + 1) := by
      rw [hq, show q = n' + 1 by omega]
    have hdiv' : p ^ r ∣ n' + 1 := by
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [← pow_succ', ← hn]
      exact hdiv
    have hsplit : ∑ i ∈ Finset.range (n + 1), n.choose i ^ (2 * m) =
        ∑ j ∈ Finset.range (n' + 1), ∑ t ∈ Finset.range p, n.choose (p * j + t) ^ (2 * m) := by
      rw [hn, pb029_sum_range_mul]
    have hmod_top : ((∑ i ∈ Finset.range (n + 1), n.choose i ^ (2 * m) : ℕ) : ZMod (p ^ (r + 1))) =
        (p : ZMod (p ^ (r + 1))) *
          ((∑ j ∈ Finset.range (n' + 1), n.choose (p * j) ^ (2 * m) : ℕ) : ZMod (p ^ (r + 1))) := by
      rw [hsplit]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hinner : ∀ t ∈ Finset.range p,
          ((n.choose (p * j + t) : ZMod (p ^ (r + 1))) ^ (2 * m)) =
            (n.choose (p * j) : ZMod (p ^ (r + 1))) ^ (2 * m) := by
        intro t ht
        rw [pb029_choose_block_zmod hp hdiv hn hj' t (Finset.mem_range.mp ht), mul_pow,
          ← pow_mul, show t * (2 * m) = 2 * (t * m) by ring, pow_mul]
        norm_num
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_r : ((∑ j ∈ Finset.range (n' + 1), n.choose (p * j) ^ (2 * m) : ℕ) : ZMod (p ^ r)) = 0 := by
      push_cast
      have hcongr : (∑ j ∈ Finset.range (n' + 1), (n.choose (p * j) : ZMod (p ^ r)) ^ (2 * m)) =
          ∑ j ∈ Finset.range (n' + 1), (n'.choose j : ZMod (p ^ r)) ^ (2 * m) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ≤ n' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simpa using pb029_choose_mul_pow_zmod (m := m) hp hdiv hn hj'
      rw [hcongr]
      have hih := ih n' hdiv'
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ (p ^ r)).mpr hih
    have hdvd_r : p ^ r ∣ ∑ j ∈ Finset.range (n' + 1), n.choose (p * j) ^ (2 * m) :=
      (ZMod.natCast_eq_zero_iff _ (p ^ r)).mp hsum_r
    have hdvd_top : p ^ (r + 1) ∣ p * ∑ j ∈ Finset.range (n' + 1), n.choose (p * j) ^ (2 * m) := by
      rw [pow_succ']
      exact mul_dvd_mul_left p hdvd_r
    have hzero_top : ((p * ∑ j ∈ Finset.range (n' + 1), n.choose (p * j) ^ (2 * m) : ℕ) : ZMod (p ^ (r + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ (p ^ (r + 1))).mpr hdvd_top
    rw [Nat.cast_mul] at hzero_top
    rw [hzero_top] at hmod_top
    exact (ZMod.natCast_eq_zero_iff _ (p ^ (r + 1))).mp hmod_top

private lemma PB029_backward (k : ℕ) (hk : 0 < k) (heven : Even k) :
    ∀ n > (0 : ℕ), ∃ (m : ℕ),
      1 / (n + 1 : ℚ) * ∑ i ∈ Finset.range (n + 1), n.choose i ^ k = m := by
  rcases heven with ⟨t, rfl⟩
  rw [← two_mul]
  intro n _
  have hdvd : (n + 1) ∣ ∑ i ∈ Finset.range (n + 1), n.choose i ^ (2 * t) := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p r hp hpr
    exact pb029_prime_pow_dvd p hp t r n hpr
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hq' : ((∑ i ∈ Finset.range (n + 1), n.choose i ^ (2 * t) : ℕ) : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (q : ℚ) := by
    exact_mod_cast hq
  rw [hq']
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at hne ⊢
  field_simp

/-
Determine, with proof, all positive integers $k$ such that
\[
\frac{1}{n+1} \sum_{i=0}^{n} \binom{n}{i}^k
\]
is an integer for every positive integer $n$.

-/
theorem PBAdvanced029 :
    {(k : ℕ) | 0 < k ∧ ∀ n > (0 : ℕ), ∃ (m : ℕ),
      1 / (n + 1 : ℚ) * ∑ i ∈ Finset.range (n + 1), n.choose i ^ k = m }
    = {(k : ℕ) | 0 < k ∧ Even k} := by
  ext k
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    by_contra hno
    rw [Nat.not_even_iff_odd] at hno
    exact PB029_forward k hk hno h
  · rintro ⟨hk, he⟩
    exact ⟨hk, PB029_backward k hk he⟩
