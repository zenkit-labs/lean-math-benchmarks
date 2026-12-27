import Mathlib

/-
Let $p$ be a prime number and $a, b$ be positive integers such that

\[
p^{n}=a^{4}+b^{4}
\]

for some integer $n \geq 2$. Prove that $n \geq 5$.
-/

private lemma nat_coprime_mul_eq_pow {x y z k : ℕ} (hcop : Nat.Coprime x y)
    (h : x * y = z ^ k) : (∃ r : ℕ, x = r ^ k) ∧ (∃ s : ℕ, y = s ^ k) := by
  have hx : ∃ r : ℕ, x = r ^ k := by
    obtain ⟨r, hr⟩ := exists_associated_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) h
    exact ⟨r, (associated_iff_eq.mp hr).symm⟩
  have hy : ∃ s : ℕ, y = s ^ k := by
    obtain ⟨s, hs⟩ :=
      exists_associated_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm) (by rw [mul_comm]; exact h)
    exact ⟨s, (associated_iff_eq.mp hs).symm⟩
  exact ⟨hx, hy⟩

private lemma mod_three_sq_ne_two (z : ℤ) : z ^ 2 % 3 ≠ 2 := by
  have h0 := Int.emod_nonneg z (by norm_num : (3 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 3)
  have hsq : z ^ 2 % 3 = (z % 3) ^ 2 % 3 := by
    rw [sq, sq, Int.mul_emod]
  rw [hsq]
  have hz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases hz with h | h | h <;> rw [h] <;> norm_num

private lemma gaussian_unit_cube {ε : GaussianInt} (hε : IsUnit ε) :
    ∃ η : GaussianInt, ε = η ^ 3 := by
  have hnorm : ε.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) ε).mpr hε
  rw [Zsqrtd.norm_def] at hnorm
  have hsq : ε.re * ε.re + ε.im * ε.im = 1 := by
    have : ε.re * ε.re + ε.im * ε.im = ε.re * ε.re - (-1) * ε.im * ε.im := by ring
    linarith only [hnorm, this]
  have hre_sq : ε.re * ε.re ≤ 1 := by linarith only [hsq, mul_self_nonneg ε.im]
  have him_sq : ε.im * ε.im ≤ 1 := by linarith only [hsq, mul_self_nonneg ε.re]
  have hre_cases : ε.re = -1 ∨ ε.re = 0 ∨ ε.re = 1 := by
    have h1 : -1 ≤ ε.re := by nlinarith only [hre_sq]
    have h2 : ε.re ≤ 1 := by nlinarith only [hre_sq]
    omega
  have him_cases : ε.im = -1 ∨ ε.im = 0 ∨ ε.im = 1 := by
    have h1 : -1 ≤ ε.im := by nlinarith only [him_sq]
    have h2 : ε.im ≤ 1 := by nlinarith only [him_sq]
    omega
  rcases hre_cases with hre | hre | hre <;> rcases him_cases with him | him | him
  · exfalso; rw [hre, him] at hsq; norm_num at hsq
  · refine ⟨⟨-1, 0⟩, ?_⟩; ext <;> simp [hre, him, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
  · exfalso; rw [hre, him] at hsq; norm_num at hsq
  · refine ⟨⟨0, 1⟩, ?_⟩; ext <;> simp [hre, him, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
  · exfalso; rw [hre, him] at hsq; norm_num at hsq
  · refine ⟨⟨0, -1⟩, ?_⟩; ext <;> simp [hre, him, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
  · exfalso; rw [hre, him] at hsq; norm_num at hsq
  · refine ⟨⟨1, 0⟩, ?_⟩; ext <;> simp [hre, him, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
  · exfalso; rw [hre, him] at hsq; norm_num at hsq

private lemma gaussian_cube_of_prime_cube {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ^ 3 = a ^ 4 + b ^ 4) :
    ∃ u v : ℤ, u ^ 2 + v ^ 2 = p ∧
      (a : ℤ) ^ 2 = u * (u ^ 2 - 3 * v ^ 2) ∧
      (b : ℤ) ^ 2 = v * (3 * u ^ 2 - v ^ 2) := by
  have hcop_ab : Nat.Coprime a b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hqa : q ∣ a := dvd_trans hq_dvd (Nat.gcd_dvd_left a b)
    have hqb : q ∣ b := dvd_trans hq_dvd (Nat.gcd_dvd_right a b)
    have hqp3 : q ∣ p ^ 3 := by
      rw [h]
      exact dvd_add (dvd_pow hqa (by norm_num)) (dvd_pow hqb (by norm_num))
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hqp3)
    rw [hqp] at hqa hqb
    have hp4 : p ^ 4 ∣ p ^ 3 := by
      rw [h]
      exact dvd_add (pow_dvd_pow_of_dvd hqa 4) (pow_dvd_pow_of_dvd hqb 4)
    have hle : p ^ 4 ≤ p ^ 3 := Nat.le_of_dvd (pow_pos hp.pos 3) hp4
    have hlt : p ^ 3 < p ^ 4 := by
      rw [pow_succ]
      nlinarith only [hp.two_le, pow_pos hp.pos 3]
    omega
  let z : GaussianInt := ⟨(a : ℤ) ^ 2, (b : ℤ) ^ 2⟩
  let zbar : GaussianInt := ⟨(a : ℤ) ^ 2, -((b : ℤ) ^ 2)⟩
  have hmul : z * zbar = (p : GaussianInt) ^ 3 := by
    have hz_nat : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (p : ℤ) ^ 3 := by exact_mod_cast h.symm
    ext
    · simp only [z, zbar, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul,
        Zsqrtd.re_natCast, Zsqrtd.im_natCast]
      trans (a : ℤ) ^ 4 + (b : ℤ) ^ 4
      · ring
      · rw [hz_nat]; ring
    · simp only [z, zbar, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul,
        Zsqrtd.re_natCast, Zsqrtd.im_natCast]
      ring
  have hcop_z : IsCoprime z zbar := by
    let g : GaussianInt := EuclideanDomain.gcd z zbar
    have hg1 : g ∣ z := EuclideanDomain.gcd_dvd_left z zbar
    have hg2 : g ∣ zbar := EuclideanDomain.gcd_dvd_right z zbar
    have hg_sum : g ∣ z + zbar := dvd_add hg1 hg2
    have hg_sub : g ∣ z - zbar := dvd_sub hg1 hg2
    have hgn_dvd_z : g.norm ∣ z.norm := by
      rcases hg1 with ⟨k, hk⟩
      exact ⟨k.norm, by rw [hk, Zsqrtd.norm_mul]⟩
    have hgn_dvd_sum : g.norm ∣ (z + zbar).norm := by
      rcases hg_sum with ⟨k, hk⟩
      exact ⟨k.norm, by rw [hk, Zsqrtd.norm_mul]⟩
    have hgn_dvd_sub : g.norm ∣ (z - zbar).norm := by
      rcases hg_sub with ⟨k, hk⟩
      exact ⟨k.norm, by rw [hk, Zsqrtd.norm_mul]⟩
    have hzn : z.norm = (p : ℤ) ^ 3 := by
      rw [Zsqrtd.norm_def]
      have hz_nat : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (p : ℤ) ^ 3 := by exact_mod_cast h.symm
      simp only [z]
      rw [← hz_nat]; ring
    have hsumn : (z + zbar).norm = ((4 * a ^ 4 : ℕ) : ℤ) := by
      rw [Zsqrtd.norm_def]
      simp only [z, zbar, Zsqrtd.re_add, Zsqrtd.im_add]
      push_cast; ring
    have hsubn : (z - zbar).norm = ((4 * b ^ 4 : ℕ) : ℤ) := by
      rw [Zsqrtd.norm_def]
      simp only [z, zbar, Zsqrtd.re_sub, Zsqrtd.im_sub]
      push_cast; ring
    have hgn_nonneg : 0 ≤ g.norm := GaussianInt.norm_nonneg g
    obtain ⟨gn, hgn_cast⟩ := Int.eq_ofNat_of_zero_le hgn_nonneg
    have hd1 : gn ∣ p ^ 3 := by
      rw [hzn, hgn_cast] at hgn_dvd_z
      exact_mod_cast hgn_dvd_z
    have hd2 : gn ∣ 4 * a ^ 4 := by
      rw [hsumn, hgn_cast] at hgn_dvd_sum
      exact_mod_cast hgn_dvd_sum
    have hd3 : gn ∣ 4 * b ^ 4 := by
      rw [hsubn, hgn_cast] at hgn_dvd_sub
      exact_mod_cast hgn_dvd_sub
    have hd4 : gn ∣ 4 := by
      have hgcd := Nat.dvd_gcd hd2 hd3
      rw [Nat.gcd_mul_left, (hcop_ab.pow 4 4).gcd_eq_one, mul_one] at hgcd
      exact hgcd
    have hcop_p4 : Nat.Coprime (p ^ 3) 4 := by
      have hcop_p2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h2 =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      simpa using hcop_p2.pow 3 2
    have hgn1 : gn = 1 := by
      have hgcd := Nat.dvd_gcd hd1 hd4
      rw [hcop_p4.gcd_eq_one] at hgcd
      exact Nat.dvd_one.mp hgcd
    have hgnorm1 : g.norm = 1 := by omega
    have hunit : IsUnit g := (Zsqrtd.norm_eq_one_iff' (by norm_num) g).mp hgnorm1
    rcases hunit with ⟨u, hu⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab z zbar
    change g = z * EuclideanDomain.gcdA z zbar + zbar * EuclideanDomain.gcdB z zbar at hbez
    rw [← hu] at hbez
    refine ⟨(u⁻¹ : GaussianIntˣ) * EuclideanDomain.gcdA z zbar,
            (u⁻¹ : GaussianIntˣ) * EuclideanDomain.gcdB z zbar, ?_⟩
    calc
      (↑u⁻¹ : GaussianInt) * EuclideanDomain.gcdA z zbar * z +
          (↑u⁻¹ : GaussianInt) * EuclideanDomain.gcdB z zbar * zbar
          = (↑u⁻¹ : GaussianInt) * (z * EuclideanDomain.gcdA z zbar +
              zbar * EuclideanDomain.gcdB z zbar) := by ring
      _ = (↑u⁻¹ : GaussianInt) * (u : GaussianInt) := by rw [← hbez]
      _ = 1 := Units.inv_mul u
  obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow' hcop_z (k := 3) hmul
  rcases hw with ⟨u, hu⟩
  obtain ⟨η, hη⟩ := gaussian_unit_cube u.isUnit
  let q : GaussianInt := w * η
  have hq3 : q ^ 3 = z := by
    calc
      q ^ 3 = w ^ 3 * η ^ 3 := by dsimp [q]; ring
      _ = w ^ 3 * (u : GaussianInt) := by rw [← hη]
      _ = z := hu
  refine ⟨q.re, q.im, ?_, ?_, ?_⟩
  · have hqn : (q ^ 3).norm = z.norm := congrArg Zsqrtd.norm hq3
    have hqpow : (q ^ 3).norm = q.norm ^ 3 := by
      rw [pow_succ, pow_succ, pow_one, Zsqrtd.norm_mul, Zsqrtd.norm_mul]
      ring
    have hzn : z.norm = (p : ℤ) ^ 3 := by
      rw [Zsqrtd.norm_def]
      have hz_nat : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (p : ℤ) ^ 3 := by exact_mod_cast h.symm
      simp only [z]
      rw [← hz_nat]; ring
    have hqdef : q.norm = q.re ^ 2 + q.im ^ 2 := by
      rw [Zsqrtd.norm_def]; ring
    rw [hqpow, hqdef, hzn] at hqn
    set N : ℤ := q.re ^ 2 + q.im ^ 2
    have hN_nonneg : 0 ≤ N := by dsimp only [N]; positivity
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hdiff : (N - (p : ℤ)) * (N ^ 2 + N * (p : ℤ) + (p : ℤ) ^ 2) = 0 := by
      calc
        (N - (p : ℤ)) * (N ^ 2 + N * (p : ℤ) + (p : ℤ) ^ 2) = N ^ 3 - (p : ℤ) ^ 3 := by ring
        _ = 0 := by linarith only [hqn]
    have hpos : 0 < N ^ 2 + N * (p : ℤ) + (p : ℤ) ^ 2 := by positivity
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith only [h1]
    · linarith only [hpos, h2]
  · have hre := congrArg Zsqrtd.re hq3
    simp only [z, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre
    rw [sq, ← hre]; ring
  · have him := congrArg Zsqrtd.im hq3
    simp only [z, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at him
    rw [sq, ← him]; ring

private lemma coprime_int_of_sum_sq_prime {p : ℕ} {u v : ℤ} (hp : p.Prime)
    (huv : u ^ 2 + v ^ 2 = p) : Int.gcd u v = 1 := by
  set d : ℕ := Int.gcd u v
  have hdu : (d : ℤ) ∣ u := Int.gcd_dvd_left u v
  have hdv : (d : ℤ) ∣ v := Int.gcd_dvd_right u v
  have hd2 : (d : ℤ) ^ 2 ∣ (p : ℤ) := by
    rw [← huv]
    exact dvd_add (pow_dvd_pow_of_dvd hdu 2) (pow_dvd_pow_of_dvd hdv 2)
  have hd2_nat : d ^ 2 ∣ p := by exact_mod_cast hd2
  rcases hp.eq_one_or_self_of_dvd d (dvd_trans (dvd_pow_self d (by norm_num)) hd2_nat) with h1 | h2
  · exact h1
  · rw [h2] at hd2_nat
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hd2_nat
    have hlt : p < p ^ 2 := by rw [sq]; nlinarith only [hp.two_le]
    omega

private lemma pos_of_not_dvd_three_u {p a : ℕ} {u v : ℤ} (hp : p.Prime) (ha : a ≠ 0)
    (huv : u ^ 2 + v ^ 2 = p) (ha2 : (a : ℤ) ^ 2 = u * (u ^ 2 - 3 * v ^ 2))
    (h3u : ¬ (3 : ℤ) ∣ u) : 0 < u ∧ 3 * v ^ 2 < u ^ 2 := by
  have hgcd_uv : Int.gcd u v = 1 := coprime_int_of_sum_sq_prime hp huv
  have hgcd : Int.gcd u (u ^ 2 - 3 * v ^ 2) = 1 := by
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hqu : (q : ℤ) ∣ u := dvd_trans (Int.natCast_dvd_natCast.mpr hq_dvd) (Int.gcd_dvd_left _ _)
    have hq2 : (q : ℤ) ∣ u ^ 2 - 3 * v ^ 2 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hq_dvd) (Int.gcd_dvd_right _ _)
    have hq3v2 : (q : ℤ) ∣ 3 * v ^ 2 := by
      have : 3 * v ^ 2 = u ^ 2 - (u ^ 2 - 3 * v ^ 2) := by ring
      rw [this]
      exact dvd_sub (dvd_pow hqu (by norm_num)) hq2
    have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
    rcases hqp.dvd_or_dvd hq3v2 with hq3 | hqv2
    · have hq3n : q ∣ 3 := by exact_mod_cast hq3
      have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp hq3n
      subst hqeq
      exact h3u hqu
    · have hqv : (q : ℤ) ∣ v := hqp.dvd_of_dvd_pow hqv2
      have hqd : q ∣ Int.gcd u v := Int.dvd_gcd hqu hqv
      rw [hgcd_uv] at hqd
      exact hq_prime.not_dvd_one hqd
  have ha2_pos : (0 : ℤ) < (a : ℤ) ^ 2 := by positivity
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, zero_mul] at ha2; linarith only [ha2, ha2_pos]
  rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
  · exfalso
    have hneg : u ^ 2 - 3 * v ^ 2 < 0 := by nlinarith only [ha2, ha2_pos, hu_neg]
    obtain ⟨u0, hu0⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -u by omega)
    obtain ⟨w0, hw0⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 3 * v ^ 2 - u ^ 2 by omega)
    have hmul : u0 * w0 = a ^ 2 := by
      have : (u0 : ℤ) * (w0 : ℤ) = (a : ℤ) ^ 2 := by
        rw [← hu0, ← hw0, ha2]; ring
      exact_mod_cast this
    have hcop_uw : Nat.Coprime u0 w0 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Int.gcd (-u) (3 * v ^ 2 - u ^ 2) = Int.gcd u (u ^ 2 - 3 * v ^ 2) := by
        have : 3 * v ^ 2 - u ^ 2 = -(u ^ 2 - 3 * v ^ 2) := by ring
        rw [this]
        simp only [Int.gcd, Int.natAbs_neg]
      rw [hu0, hw0] at h1
      simpa [Int.gcd] using h1.trans hgcd
    obtain ⟨_, ⟨r, hr⟩⟩ := nat_coprime_mul_eq_pow hcop_uw hmul
    have hr_int : 3 * v ^ 2 - u ^ 2 = (r : ℤ) ^ 2 := by rw [hw0, hr]; push_cast; rfl
    have hmod_r := mod_three_sq_ne_two (r : ℤ)
    rw [← hr_int] at hmod_r
    have hu_mod : u % 3 = 1 ∨ u % 3 = 2 := by
      have h0 := Int.emod_nonneg u (by norm_num : (3 : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos u (by norm_num : (0 : ℤ) < 3)
      have hne0 : u % 3 ≠ 0 := fun h0 => h3u (Int.dvd_of_emod_eq_zero h0)
      omega
    have hmod2 : (3 * v ^ 2 - u ^ 2) % 3 = 2 := by
      rw [Int.sub_emod, Int.mul_emod]
      have hsq : u ^ 2 % 3 = (u % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
      rw [hsq]
      rcases hu_mod with h | h <;> rw [h] <;> norm_num
    exact hmod_r hmod2
  · exact ⟨hu_pos, by nlinarith only [ha2, ha2_pos, hu_pos]⟩

private lemma no_cd_prime_factorization {p x y s c d : ℕ} (hp : p.Prime)
    (hx_pos : 0 < x) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (h_s_eq : s ^ 2 + 3 * x ^ 4 = y ^ 4)
    (h_p_eq : y ^ 4 + 9 * x ^ 4 = p)
    (hcd_eq : c * d = y) (hcd_sum : c ^ 4 + 2 * d ^ 4 = 3 * s) : False := by
  have hs_z : (s : ℤ) ^ 2 + 3 * (x : ℤ) ^ 4 = (y : ℤ) ^ 4 := by exact_mod_cast h_s_eq
  have hp_z : (y : ℤ) ^ 4 + 9 * (x : ℤ) ^ 4 = (p : ℤ) := by exact_mod_cast h_p_eq
  have hy_z : (y : ℤ) = (c : ℤ) * (d : ℤ) := by exact_mod_cast hcd_eq.symm
  have h3s_z : 3 * (s : ℤ) = (c : ℤ) ^ 4 + 2 * (d : ℤ) ^ 4 := by exact_mod_cast hcd_sum.symm
  have hx4_fact :
      27 * (x : ℤ) ^ 4 = ((c : ℤ) ^ 4 - (d : ℤ) ^ 4) * (4 * (d : ℤ) ^ 4 - (c : ℤ) ^ 4) := by
    have h9s2 : 9 * (s : ℤ) ^ 2 = ((c : ℤ) ^ 4 + 2 * (d : ℤ) ^ 4) ^ 2 := by
      calc
        9 * (s : ℤ) ^ 2 = (3 * (s : ℤ)) ^ 2 := by ring
        _ = ((c : ℤ) ^ 4 + 2 * (d : ℤ) ^ 4) ^ 2 := by rw [h3s_z]
    calc
      27 * (x : ℤ) ^ 4 = 9 * (y : ℤ) ^ 4 - 9 * (s : ℤ) ^ 2 := by linarith only [hs_z]
      _ = 9 * ((c : ℤ) * (d : ℤ)) ^ 4 - ((c : ℤ) ^ 4 + 2 * (d : ℤ) ^ 4) ^ 2 := by rw [hy_z, h9s2]
      _ = ((c : ℤ) ^ 4 - (d : ℤ) ^ 4) * (4 * (d : ℤ) ^ 4 - (c : ℤ) ^ 4) := by ring
  have hx4_pos : (0 : ℤ) < 27 * (x : ℤ) ^ 4 := by positivity
  have hd_lt_c4 : (d : ℤ) ^ 4 < (c : ℤ) ^ 4 := by
    by_contra hle
    push_neg at hle
    have hd4_pos : (0 : ℤ) < (d : ℤ) ^ 4 := by positivity
    have h4 : 0 < 4 * (d : ℤ) ^ 4 - (c : ℤ) ^ 4 := by linarith only [hle, hd4_pos]
    have hprod : ((c : ℤ) ^ 4 - (d : ℤ) ^ 4) * (4 * (d : ℤ) ^ 4 - (c : ℤ) ^ 4) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) (le_of_lt h4)
    linarith only [hx4_fact, hx4_pos, hprod]
  have hc4_lt_4d4 : (c : ℤ) ^ 4 < 4 * (d : ℤ) ^ 4 := by
    by_contra hle
    push_neg at hle
    have hprod : ((c : ℤ) ^ 4 - (d : ℤ) ^ 4) * (4 * (d : ℤ) ^ 4 - (c : ℤ) ^ 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hd_lt_c4]) (by linarith only [hle])
    linarith only [hx4_fact, hx4_pos, hprod]
  have hd_lt_c : d < c := by
    by_contra hle
    push_neg at hle
    have : c ^ 4 ≤ d ^ 4 := Nat.pow_le_pow_left hle 4
    have : (c : ℤ) ^ 4 ≤ (d : ℤ) ^ 4 := by exact_mod_cast this
    linarith only [hd_lt_c4, this]
  set F1 : ℤ := 2 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 + 2 * (d : ℤ) ^ 4 - (c : ℤ) ^ 4
  set F2 : ℤ := 2 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 + (c : ℤ) ^ 4 - 2 * (d : ℤ) ^ 4
  have hF_mul : F1 * F2 = 3 * (p : ℤ) := by
    calc
      F1 * F2 = 3 * ((c : ℤ) * (d : ℤ)) ^ 4 +
          ((c : ℤ) ^ 4 - (d : ℤ) ^ 4) * (4 * (d : ℤ) ^ 4 - (c : ℤ) ^ 4) := by
            dsimp only [F1, F2]; ring
      _ = 3 * (y : ℤ) ^ 4 + 27 * (x : ℤ) ^ 4 := by rw [← hy_z, ← hx4_fact]
      _ = 3 * (p : ℤ) := by linarith only [hp_z]
  have hc_ge2 : (2 : ℤ) ≤ (c : ℤ) := by omega
  have hd_ge1 : (1 : ℤ) ≤ (d : ℤ) := by omega
  have hcd_sq : (3 : ℤ) ≤ (c : ℤ) ^ 2 - (d : ℤ) ^ 2 := by
    have hdiff : (1 : ℤ) ≤ (c : ℤ) - (d : ℤ) := by omega
    have hsum : (3 : ℤ) ≤ (c : ℤ) + (d : ℤ) := by omega
    have hmul : (1 : ℤ) * 3 ≤ ((c : ℤ) - (d : ℤ)) * ((c : ℤ) + (d : ℤ)) :=
      mul_le_mul hdiff hsum (by norm_num) (by omega)
    linarith only [hmul, show ((c : ℤ) - (d : ℤ)) * ((c : ℤ) + (d : ℤ)) = (c : ℤ) ^ 2 - (d : ℤ) ^ 2 by ring]
  have hd2_ge1 : (1 : ℤ) ≤ (d : ℤ) ^ 2 := by
    have : (1 : ℤ) * 1 ≤ (d : ℤ) * (d : ℤ) := mul_le_mul hd_ge1 hd_ge1 (by norm_num) (by omega)
    linarith only [this, sq (d : ℤ)]
  have hF1_gt3 : 3 < F1 := by
    have hrew : F1 = (4 * (d : ℤ) ^ 4 - (c : ℤ) ^ 4) +
        2 * (d : ℤ) ^ 2 * ((c : ℤ) ^ 2 - (d : ℤ) ^ 2) := by dsimp only [F1]; ring
    have hprod : (2 : ℤ) * 1 * 3 ≤ 2 * (d : ℤ) ^ 2 * ((c : ℤ) ^ 2 - (d : ℤ) ^ 2) := by
      have h1 : (2 : ℤ) * 1 ≤ 2 * (d : ℤ) ^ 2 := by linarith only [hd2_ge1]
      exact mul_le_mul h1 hcd_sq (by norm_num) (by linarith only [h1])
    linarith only [hrew, hc4_lt_4d4, hprod]
  have hF2_gt3 : 3 < F2 := by
    have hrew : F2 = ((c : ℤ) ^ 4 - (d : ℤ) ^ 4) +
        (d : ℤ) ^ 2 * (2 * (c : ℤ) ^ 2 - (d : ℤ) ^ 2) := by dsimp only [F2]; ring
    have h2c2 : (3 : ℤ) ≤ 2 * (c : ℤ) ^ 2 - (d : ℤ) ^ 2 := by
      have : (0 : ℤ) ≤ (c : ℤ) ^ 2 := sq_nonneg (c : ℤ)
      linarith only [hcd_sq, this]
    have hprod : (1 : ℤ) * 3 ≤ (d : ℤ) ^ 2 * (2 * (c : ℤ) ^ 2 - (d : ℤ) ^ 2) :=
      mul_le_mul hd2_ge1 h2c2 (by norm_num) (by linarith only [hd2_ge1])
    linarith only [hrew, hd_lt_c4, hprod]
  obtain ⟨f1, hf1⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ F1 by omega)
  obtain ⟨f2, hf2⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ F2 by omega)
  have hf_mul : f1 * f2 = 3 * p := by
    have : (f1 : ℤ) * (f2 : ℤ) = 3 * (p : ℤ) := by rw [← hf1, ← hf2]; exact hF_mul
    exact_mod_cast this
  have hf1_gt3 : 3 < f1 := by omega
  have hf2_gt3 : 3 < f2 := by omega
  have hp_dvd : p ∣ f1 * f2 := by rw [hf_mul]; exact dvd_mul_left p 3
  rcases hp.dvd_mul.mp hp_dvd with hp_f1 | hp_f2
  · have hle : p ≤ f1 := Nat.le_of_dvd (by omega) hp_f1
    have hmul_le : p * f2 ≤ p * 3 := by
      have : p * f2 ≤ 3 * p := by rw [← hf_mul]; exact Nat.mul_le_mul_right f2 hle
      rwa [mul_comm 3 p] at this
    have : f2 ≤ 3 := Nat.le_of_mul_le_mul_left hmul_le hp.pos
    omega
  · have hle : p ≤ f2 := Nat.le_of_dvd (by omega) hp_f2
    have hmul_le : f1 * p ≤ 3 * p := by rw [← hf_mul]; exact Nat.mul_le_mul_left f1 hle
    have : f1 ≤ 3 := Nat.le_of_mul_le_mul_right hmul_le hp.pos
    omega

private lemma no_quartic_system {p x y s t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx_pos : 0 < x) (hy_pos : 0 < y) (hcop_xy : Nat.Coprime x y) (h3_ndvd_y : ¬ (3 ∣ y))
    (h_s_eq : s ^ 2 + 3 * x ^ 4 = y ^ 4)
    (h_t_eq : t ^ 2 + 27 * x ^ 4 = y ^ 4)
    (h_p_eq : y ^ 4 + 9 * x ^ 4 = p) : False := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have hy_odd : y % 2 = 1 := by
    by_contra hy_ne
    have hy_even : y % 2 = 0 := by omega
    have hx_odd : x % 2 = 1 := by
      have hy4 : y ^ 4 % 2 = 0 := by simp [Nat.pow_mod, hy_even]
      by_contra hxe
      have hx0 : x % 2 = 0 := by omega
      have hx4 : (9 * x ^ 4) % 2 = 0 := by simp [Nat.mul_mod, Nat.pow_mod, hx0]
      have hmod : (y ^ 4 + 9 * x ^ 4) % 2 = p % 2 := congrArg (· % 2) h_p_eq
      rw [Nat.add_mod, hy4, hx4] at hmod
      omega
    have hy4_8 : y ^ 4 % 8 = 0 := by
      obtain ⟨k, rfl⟩ : 2 ∣ y := Nat.dvd_of_mod_eq_zero hy_even
      have : (2 * k) ^ 4 = 8 * (2 * k ^ 4) := by ring
      rw [this]; omega
    have hx4_8 : x ^ 4 % 8 = 1 := by
      have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
      rw [Nat.pow_mod]
      rcases this with h | h | h | h <;> simp [h]
    have hs2_8 : s ^ 2 % 8 = 5 := by
      have hmod : (s ^ 2 + 3 * x ^ 4) % 8 = y ^ 4 % 8 := congrArg (· % 8) h_s_eq
      rw [Nat.add_mod, Nat.mul_mod, hx4_8, hy4_8] at hmod
      omega
    have hs_cases : s % 8 = 0 ∨ s % 8 = 1 ∨ s % 8 = 2 ∨ s % 8 = 3 ∨
        s % 8 = 4 ∨ s % 8 = 5 ∨ s % 8 = 6 ∨ s % 8 = 7 := by omega
    rw [Nat.pow_mod] at hs2_8
    rcases hs_cases with h | h | h | h | h | h | h | h <;> rw [h] at hs2_8 <;> norm_num at hs2_8
  have hx_even : x % 2 = 0 := by
    have hy4 : y ^ 4 % 2 = 1 := by simp [Nat.pow_mod, hy_odd]
    by_contra hxo
    have hx1 : x % 2 = 1 := by omega
    have hx4 : (9 * x ^ 4) % 2 = 1 := by simp [Nat.mul_mod, Nat.pow_mod, hx1]
    have hmod : (y ^ 4 + 9 * x ^ 4) % 2 = p % 2 := congrArg (· % 2) h_p_eq
    rw [Nat.add_mod, hy4, hx4] at hmod
    omega
  have hs_odd : s % 2 = 1 := by
    have hy4 : y ^ 4 % 2 = 1 := by simp [Nat.pow_mod, hy_odd]
    have hx4 : (3 * x ^ 4) % 2 = 0 := by simp [Nat.mul_mod, Nat.pow_mod, hx_even]
    have hmod : (s ^ 2 + 3 * x ^ 4) % 2 = y ^ 4 % 2 := congrArg (· % 2) h_s_eq
    rw [Nat.add_mod, hx4, hy4] at hmod
    by_contra hse
    have hs0 : s % 2 = 0 := by omega
    have hs2 : s ^ 2 % 2 = 0 := by simp [Nat.pow_mod, hs0]
    omega
  have ht_odd : t % 2 = 1 := by
    have hy4 : y ^ 4 % 2 = 1 := by simp [Nat.pow_mod, hy_odd]
    have hx4 : (27 * x ^ 4) % 2 = 0 := by simp [Nat.mul_mod, Nat.pow_mod, hx_even]
    have hmod : (t ^ 2 + 27 * x ^ 4) % 2 = y ^ 4 % 2 := congrArg (· % 2) h_t_eq
    rw [Nat.add_mod, hx4, hy4] at hmod
    by_contra hte
    have ht0 : t % 2 = 0 := by omega
    have ht2 : t ^ 2 % 2 = 0 := by simp [Nat.pow_mod, ht0]
    omega
  have h9s2 : 9 * s ^ 2 = t ^ 2 + 8 * y ^ 4 := by linarith only [h_s_eq, h_t_eq]
  have ht_lt_3s : t < 3 * s := by
    have hy4_pos : 0 < y ^ 4 := by positivity
    have : t ^ 2 < (3 * s) ^ 2 := by linarith only [h9s2, hy4_pos, show (3 * s) ^ 2 = 9 * s ^ 2 by ring]
    by_contra hle
    push_neg at hle
    have := Nat.pow_le_pow_left hle 2
    omega
  set A : ℕ := (3 * s - t) / 2
  set B : ℕ := (3 * s + t) / 2
  have hAB_sum : A + B = 3 * s := by omega
  have hAB_mul : A * B = 2 * y ^ 4 := by
    have hA2z : (2 * A : ℤ) = 3 * (s : ℤ) - (t : ℤ) := by omega
    have hB2z : (2 * B : ℤ) = 3 * (s : ℤ) + (t : ℤ) := by omega
    have h9z : 9 * (s : ℤ) ^ 2 = (t : ℤ) ^ 2 + 8 * (y : ℤ) ^ 4 := by exact_mod_cast h9s2
    have h4 : 4 * ((A : ℤ) * (B : ℤ)) = 8 * (y : ℤ) ^ 4 := by
      calc
        4 * ((A : ℤ) * (B : ℤ)) = (2 * (A : ℤ)) * (2 * (B : ℤ)) := by ring
        _ = (3 * (s : ℤ) - (t : ℤ)) * (3 * (s : ℤ) + (t : ℤ)) := by rw [hA2z, hB2z]
        _ = 9 * (s : ℤ) ^ 2 - (t : ℤ) ^ 2 := by ring
        _ = 8 * (y : ℤ) ^ 4 := by linarith only [h9z]
    have : (A : ℤ) * (B : ℤ) = 2 * (y : ℤ) ^ 4 := by linarith only [h4]
    exact_mod_cast this
  have hcop_AB : Nat.Coprime A B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hqA : q ∣ A := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
    have hqB : q ∣ B := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
    have hq_mul : q ∣ 2 * y ^ 4 := by rw [← hAB_mul]; exact dvd_mul_of_dvd_left hqA B
    rcases hq_prime.dvd_mul.mp hq_mul with hq2 | hqy4
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp hq2
      subst hqeq
      have h4 : 4 ∣ A * B := by
        rcases hqA with ⟨k1, hk1⟩; rcases hqB with ⟨k2, hk2⟩
        exact ⟨k1 * k2, by rw [hk1, hk2]; ring⟩
      rw [hAB_mul] at h4
      rcases h4 with ⟨k, hk⟩
      have h2y4 : 2 ∣ y ^ 4 := ⟨k, by omega⟩
      have h2y : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow h2y4
      omega
    · have hqy : q ∣ y := hq_prime.dvd_of_dvd_pow hqy4
      have hq_ne3 : q ≠ 3 := fun hq3 => h3_ndvd_y (hq3 ▸ hqy)
      have hq3s : q ∣ 3 * s := by rw [← hAB_sum]; exact dvd_add hqA hqB
      have hqs : q ∣ s := by
        rcases hq_prime.dvd_mul.mp hq3s with hq3 | hqs
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp hq3) hq_ne3
        · exact hqs
      have hq3x4 : q ∣ 3 * x ^ 4 := by
        have h1 : q ∣ s ^ 2 := dvd_pow hqs (by norm_num)
        have h2 : q ∣ y ^ 4 := dvd_pow hqy (by norm_num)
        rw [← h_s_eq] at h2
        exact (Nat.dvd_add_right h1).mp h2
      have hqx : q ∣ x := by
        rcases hq_prime.dvd_mul.mp hq3x4 with hq3 | hqx4
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp hq3) hq_ne3
        · exact hq_prime.dvd_of_dvd_pow hqx4
      have hqd : q ∣ Nat.gcd x y := Nat.dvd_gcd hqx hqy
      rw [hcop_xy.gcd_eq_one] at hqd
      exact hq_prime.not_dvd_one hqd
  have hcd : ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c * d = y ∧ c ^ 4 + 2 * d ^ 4 = 3 * s := by
    have h2AB : 2 ∣ A * B := by rw [hAB_mul]; exact dvd_mul_right 2 _
    rcases Nat.prime_two.dvd_mul.mp h2AB with ⟨A', hA'⟩ | ⟨B', hB'⟩
    · have hmul' : A' * B = y ^ 4 := by
        have : 2 * (A' * B) = 2 * y ^ 4 := by rw [← mul_assoc, ← hA']; exact hAB_mul
        omega
      have hcop' : Nat.Coprime A' B := by
        rw [hA'] at hcop_AB
        exact hcop_AB.coprime_dvd_left (dvd_mul_left A' 2)
      obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := nat_coprime_mul_eq_pow hcop' hmul'
      have hcd4 : (c * d) ^ 4 = y ^ 4 := by rw [mul_pow, ← hc, ← hd, mul_comm]; exact hmul'
      have hcd_eq : c * d = y := Nat.pow_left_injective (by norm_num : 4 ≠ 0) hcd4
      have hc_pos : 0 < c := by by_contra h0; simp [show c = 0 by omega] at hcd_eq; omega
      have hd_pos : 0 < d := by by_contra h0; simp [show d = 0 by omega] at hcd_eq; omega
      exact ⟨c, d, hc_pos, hd_pos, hcd_eq, by rw [← hc, ← hd, ← hA', add_comm]; exact hAB_sum⟩
    · have hmul' : A * B' = y ^ 4 := by
        have : 2 * (A * B') = 2 * y ^ 4 := by rw [← mul_left_comm, ← hB']; exact hAB_mul
        omega
      have hcop' : Nat.Coprime A B' := by
        rw [hB'] at hcop_AB
        exact hcop_AB.coprime_dvd_right (dvd_mul_left B' 2)
      obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := nat_coprime_mul_eq_pow hcop' hmul'
      have hcd4 : (c * d) ^ 4 = y ^ 4 := by rw [mul_pow, ← hc, ← hd]; exact hmul'
      have hcd_eq : c * d = y := Nat.pow_left_injective (by norm_num : 4 ≠ 0) hcd4
      have hc_pos : 0 < c := by by_contra h0; simp [show c = 0 by omega] at hcd_eq; omega
      have hd_pos : 0 < d := by by_contra h0; simp [show d = 0 by omega] at hcd_eq; omega
      exact ⟨c, d, hc_pos, hd_pos, hcd_eq, by rw [← hc, ← hd, ← hB']; exact hAB_sum⟩
  rcases hcd with ⟨c, d, hc_pos, hd_pos, hcd_eq, hcd_sum⟩
  exact no_cd_prime_factorization hp hx_pos hc_pos hd_pos h_s_eq h_p_eq hcd_eq hcd_sum

private lemma no_cubic_system_div3 {p a b : ℕ} {u v : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (huv : u ^ 2 + v ^ 2 = p)
    (ha2 : (a : ℤ) ^ 2 = u * (u ^ 2 - 3 * v ^ 2))
    (hb2 : (b : ℤ) ^ 2 = v * (3 * u ^ 2 - v ^ 2))
    (h3v : (3 : ℤ) ∣ v) : False := by
  have hgcd_uv : Int.gcd u v = 1 := coprime_int_of_sum_sq_prime hp huv
  have h3u : ¬ (3 : ℤ) ∣ u := by
    intro h3u
    have h3d : 3 ∣ Int.gcd u v := Int.dvd_gcd h3u h3v
    rw [hgcd_uv] at h3d
    omega
  obtain ⟨hu_pos, huv_ineq⟩ := pos_of_not_dvd_three_u hp ha huv ha2 h3u
  have hv_pos : 0 < v := by
    have hb2_pos : (0 : ℤ) < (b : ℤ) ^ 2 := by positivity
    have h3u2 : 0 < 3 * u ^ 2 - v ^ 2 := by linarith only [huv_ineq, sq_nonneg v]
    nlinarith only [hb2, hb2_pos, h3u2]
  obtain ⟨u0, hu0⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hu_pos)
  obtain ⟨t0, ht0⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u ^ 2 - 3 * v ^ 2 by linarith only [huv_ineq])
  have hgcd_ut : Nat.Coprime u0 t0 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hqu : (q : ℤ) ∣ u := by
      rw [hu0]; exact Int.natCast_dvd_natCast.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_left _ _))
    have hqt : (q : ℤ) ∣ u ^ 2 - 3 * v ^ 2 := by
      rw [ht0]; exact Int.natCast_dvd_natCast.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_right _ _))
    have hq3v2 : (q : ℤ) ∣ 3 * v ^ 2 := by
      have : 3 * v ^ 2 = u ^ 2 - (u ^ 2 - 3 * v ^ 2) := by ring
      rw [this]; exact dvd_sub (dvd_pow hqu (by norm_num)) hqt
    have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
    rcases hqp.dvd_or_dvd hq3v2 with hq3 | hqv2
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp (by exact_mod_cast hq3)
      subst hqeq; exact h3u hqu
    · have hqv : (q : ℤ) ∣ v := hqp.dvd_of_dvd_pow hqv2
      have hqd : q ∣ Int.gcd u v := Int.dvd_gcd hqu hqv
      rw [hgcd_uv] at hqd; exact hq_prime.not_dvd_one hqd
  have hmul_a : u0 * t0 = a ^ 2 := by
    have : (u0 : ℤ) * (t0 : ℤ) = (a : ℤ) ^ 2 := by rw [← hu0, ← ht0, ha2]
    exact_mod_cast this
  obtain ⟨⟨y, hy_eq⟩, ⟨t, ht_eq⟩⟩ := nat_coprime_mul_eq_pow hgcd_ut hmul_a
  rcases h3v with ⟨w_int, hw_int⟩
  have hw_pos : 0 < w_int := by omega
  obtain ⟨w0, hw0⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hw_pos)
  have hv_eq : v = 3 * (w0 : ℤ) := by rw [hw_int, hw0]
  have h3_dvd_b : 3 ∣ b := by
    have h9 : (9 : ℤ) ∣ (b : ℤ) ^ 2 := by
      refine ⟨(w0 : ℤ) * (u ^ 2 - 3 * (w0 : ℤ) ^ 2), ?_⟩
      rw [hb2, hv_eq]; ring
    have h3z : (3 : ℤ) ∣ (b : ℤ) ^ 2 := dvd_trans (by norm_num) h9
    have h3n : 3 ∣ b ^ 2 := by exact_mod_cast h3z
    exact Nat.prime_three.dvd_of_dvd_pow h3n
  rcases h3_dvd_b with ⟨b1, hb1⟩
  have hu2_ge : 0 ≤ u ^ 2 - 3 * (w0 : ℤ) ^ 2 := by
    have hv2 : v ^ 2 = 9 * (w0 : ℤ) ^ 2 := by rw [hv_eq]; ring
    linarith only [huv_ineq, hv2, sq_nonneg (w0 : ℤ)]
  obtain ⟨s0, hs0⟩ := Int.eq_ofNat_of_zero_le hu2_ge
  have hmul_b : w0 * s0 = b1 ^ 2 := by
    have : 9 * ((w0 : ℤ) * (s0 : ℤ)) = 9 * (b1 : ℤ) ^ 2 := by
      rw [← hs0]
      have hb1z : (b : ℤ) = 3 * (b1 : ℤ) := by exact_mod_cast hb1
      have : (b : ℤ) ^ 2 = 9 * (b1 : ℤ) ^ 2 := by rw [hb1z]; ring
      rw [← this, hb2, hv_eq]; ring
    have : (w0 : ℤ) * (s0 : ℤ) = (b1 : ℤ) ^ 2 := by linarith only [this]
    exact_mod_cast this
  have hgcd_ws : Nat.Coprime w0 s0 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hqw : (q : ℤ) ∣ (w0 : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_left _ _))
    have hqs : (q : ℤ) ∣ u ^ 2 - 3 * (w0 : ℤ) ^ 2 := by
      rw [hs0]; exact Int.natCast_dvd_natCast.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_right _ _))
    have hqu2 : (q : ℤ) ∣ u ^ 2 := by
      have : u ^ 2 = (u ^ 2 - 3 * (w0 : ℤ) ^ 2) + 3 * (w0 : ℤ) ^ 2 := by ring
      rw [this]; exact dvd_add hqs (dvd_mul_of_dvd_right (dvd_pow hqw (by norm_num)) 3)
    have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
    have hqu : (q : ℤ) ∣ u := hqp.dvd_of_dvd_pow hqu2
    have hqv : (q : ℤ) ∣ v := by rw [hv_eq]; exact dvd_mul_of_dvd_right hqw 3
    have hqd : q ∣ Int.gcd u v := Int.dvd_gcd hqu hqv
    rw [hgcd_uv] at hqd; exact hq_prime.not_dvd_one hqd
  obtain ⟨⟨x, hx_eq⟩, ⟨s, hs_eq⟩⟩ := nat_coprime_mul_eq_pow hgcd_ws hmul_b
  have hu_y2 : u = (y : ℤ) ^ 2 := by rw [hu0, hy_eq]; push_cast; rfl
  have hv_3x2 : v = 3 * (x : ℤ) ^ 2 := by rw [hv_eq, hx_eq]; push_cast; rfl
  have h_s_eq : s ^ 2 + 3 * x ^ 4 = y ^ 4 := by
    have : (s : ℤ) ^ 2 = (y : ℤ) ^ 4 - 3 * (x : ℤ) ^ 4 := by
      have h1 : (s0 : ℤ) = (s : ℤ) ^ 2 := by rw [hs_eq]; push_cast; rfl
      rw [← h1, ← hs0, hu_y2, hx_eq]; push_cast; ring
    exact_mod_cast (show (s : ℤ) ^ 2 + 3 * (x : ℤ) ^ 4 = (y : ℤ) ^ 4 by linarith only [this])
  have h_t_eq : t ^ 2 + 27 * x ^ 4 = y ^ 4 := by
    have : (t : ℤ) ^ 2 = (y : ℤ) ^ 4 - 27 * (x : ℤ) ^ 4 := by
      have h1 : (t0 : ℤ) = (t : ℤ) ^ 2 := by rw [ht_eq]; push_cast; rfl
      rw [← h1, ← ht0, hu_y2, hv_3x2]; ring
    exact_mod_cast (show (t : ℤ) ^ 2 + 27 * (x : ℤ) ^ 4 = (y : ℤ) ^ 4 by linarith only [this])
  have h_p_eq : y ^ 4 + 9 * x ^ 4 = p := by
    have : (y : ℤ) ^ 4 + 9 * (x : ℤ) ^ 4 = (p : ℤ) := by
      rw [← huv, hu_y2, hv_3x2]; ring
    exact_mod_cast this
  have hx_pos : 0 < x := by
    by_contra h0
    have hx0 : x = 0 := by omega
    rw [hx0] at hx_eq
    omega
  have hy_pos : 0 < y := by
    by_contra h0
    have hy0 : y = 0 := by omega
    rw [hy0] at hy_eq
    omega
  have hcop_xy : Nat.Coprime x y := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hqx : (q : ℤ) ∣ (x : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_left _ _))
    have hqy : (q : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_right _ _))
    have hqu : (q : ℤ) ∣ u := by rw [hu_y2]; exact dvd_pow hqy (by norm_num)
    have hqv : (q : ℤ) ∣ v := by rw [hv_3x2]; exact dvd_mul_of_dvd_right (dvd_pow hqx (by norm_num)) 3
    have hqd : q ∣ Int.gcd u v := Int.dvd_gcd hqu hqv
    rw [hgcd_uv] at hqd; exact hq_prime.not_dvd_one hqd
  have h3_ndvd_y : ¬ (3 ∣ y) := by
    intro h3y
    apply h3u
    rw [hu_y2]
    exact dvd_pow (Int.natCast_dvd_natCast.mpr h3y) (by norm_num)
  exact no_quartic_system hp hp2 hx_pos hy_pos hcop_xy h3_ndvd_y h_s_eq h_t_eq h_p_eq

private lemma no_prime_cube (p a b : ℕ) (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : p ^ 3 = a ^ 4 + b ^ 4) : False := by
  by_cases hp2 : p = 2
  · subst hp2
    have ha_le : a ≤ 1 := by
      by_contra hgt
      have hge : 2 ≤ a := by omega
      have h16 : 16 ≤ a ^ 4 := by simpa using Nat.pow_le_pow_left hge 4
      omega
    have hb_le : b ≤ 1 := by
      by_contra hgt
      have hge : 2 ≤ b := by omega
      have h16 : 16 ≤ b ^ 4 := by simpa using Nat.pow_le_pow_left hge 4
      omega
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    subst ha1; subst hb1; norm_num at h
  · obtain ⟨u, v, huv, ha2, hb2⟩ := gaussian_cube_of_prime_cube hp hp2 h
    by_cases h3v : (3 : ℤ) ∣ v
    · exact no_cubic_system_div3 hp hp2 ha hb huv ha2 hb2 h3v
    · by_cases h3u : (3 : ℤ) ∣ u
      · refine no_cubic_system_div3 hp hp2 hb ha (u := -v) (v := -u) ?_ ?_ ?_ ?_
        · rw [← huv]; ring
        · rw [hb2]; ring
        · rw [ha2]; ring
        · exact dvd_neg.mpr h3u
      · obtain ⟨_, hu_ineq⟩ := pos_of_not_dvd_three_u hp ha huv ha2 h3u
        have h3nv : ¬ (3 : ℤ) ∣ -v := fun h => h3v (dvd_neg.mp h)
        obtain ⟨_, hv_ineq⟩ := pos_of_not_dvd_three_u hp hb (u := -v) (v := -u)
          (by rw [← huv]; ring) (by rw [hb2]; ring) h3nv
        have hv_ineq' : 3 * u ^ 2 < v ^ 2 := by rw [neg_sq, neg_sq] at hv_ineq; exact hv_ineq
        linarith only [hu_ineq, hv_ineq', sq_nonneg v]

theorem PBAdvanced012
    (p a b n : ℕ) (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hp' : p ^ n = a ^ 4 + b ^ 4) (hn : 2 ≤ n) : 5 ≤ n := by
  by_contra hlt
  push_neg at hlt
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · have h42 : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (p : ℤ) ^ 2 := by exact_mod_cast hp'.symm
    exact not_fermat_42 (by exact_mod_cast ha) (by exact_mod_cast hb) h42
  · exact no_prime_cube p a b hp ha hb hp'
  · have h42 : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = ((p : ℤ) ^ 2) ^ 2 := by
      have : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (p : ℤ) ^ 4 := by exact_mod_cast hp'.symm
      rw [this]; ring
    exact not_fermat_42 (by exact_mod_cast ha) (by exact_mod_cast hb) h42
