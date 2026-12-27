import Mathlib

private lemma pb008_F_ge (F : ℕ → ℕ) (hF1 : F 1 = 1)
    (hF_rec : ∀ n ≥ 1, F (n + 1) = (n + 1) ^ F n) :
    ∀ n ≥ 1, n ≤ F n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [hF1]
  | succ k hk ih =>
    rw [hF_rec k hk]
    have hFk : 1 ≤ F k := le_trans hk ih
    calc k + 1 = (k + 1) ^ 1 := (pow_one _).symm
      _ ≤ (k + 1) ^ F k := Nat.pow_le_pow_right (by omega) hFk

private lemma pb008_split_prime_pow (r : ℕ) (hr : r.Prime) :
    ∀ M, 0 < M → ∃ e m, M = r ^ e * m ∧ 0 < m ∧ ¬ (r ∣ m) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    by_cases hd : r ∣ M
    · rcases hd with ⟨M', rfl⟩
      have hM'pos : 0 < M' := by
        by_contra h0
        have : M' = 0 := by omega
        subst this; omega
      have hlt : M' < r * M' := lt_mul_of_one_lt_left hM'pos hr.one_lt
      rcases ih M' hlt hM'pos with ⟨e, m, hEq, hmpos, hnd⟩
      refine ⟨e + 1, m, ?_, hmpos, hnd⟩
      rw [hEq, pow_succ']
      ring
    · exact ⟨0, M, by simp, hM, hd⟩

private lemma pb008_pow_dvd_split {r e m d : ℕ} (hr : r.Prime) (hnd : ¬ (r ∣ m))
    (hd : r ^ d ∣ r ^ e * m) : d ≤ e := by
  by_contra hgt
  push_neg at hgt
  have h1 : r ^ e * r ∣ r ^ d := by
    rw [← pow_succ]
    exact pow_dvd_pow r hgt
  have h2 : r ^ e * r ∣ r ^ e * m := dvd_trans h1 hd
  have h3 : r ∣ m := Nat.dvd_of_mul_dvd_mul_left (pow_pos hr.pos e) h2
  exact hnd h3

private lemma pb008_not_pow_dvd_lcm {P k a b : ℕ} (hP : P.Prime) (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ (P ^ k ∣ a)) (hnb : ¬ (P ^ k ∣ b)) : ¬ (P ^ k ∣ Nat.lcm a b) := by
  rcases pb008_split_prime_pow P hP a ha with ⟨e₁, m₁, rfl, hm1, hnd1⟩
  rcases pb008_split_prime_pow P hP b hb with ⟨e₂, m₂, rfl, hm2, hnd2⟩
  have he1 : e₁ < k := by
    by_contra hle; push_neg at hle
    exact hna (dvd_mul_of_dvd_left (pow_dvd_pow P hle) m₁)
  have he2 : e₂ < k := by
    by_contra hle; push_neg at hle
    exact hnb (dvd_mul_of_dvd_left (pow_dvd_pow P hle) m₂)
  set e := max e₁ e₂
  have hda : P ^ e₁ * m₁ ∣ P ^ e * (m₁ * m₂) := by
    have : P ^ e * (m₁ * m₂) = (P ^ e₁ * m₁) * (P ^ (e - e₁) * m₂) := by
      have hpow : P ^ e = P ^ e₁ * P ^ (e - e₁) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_left e₁ e₂)]
      rw [hpow]; ring
    exact ⟨P ^ (e - e₁) * m₂, this⟩
  have hdb : P ^ e₂ * m₂ ∣ P ^ e * (m₁ * m₂) := by
    have : P ^ e * (m₁ * m₂) = (P ^ e₂ * m₂) * (P ^ (e - e₂) * m₁) := by
      have hpow : P ^ e = P ^ e₂ * P ^ (e - e₂) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_right e₁ e₂)]
      rw [hpow]; ring
    exact ⟨P ^ (e - e₂) * m₁, this⟩
  have hlcm : Nat.lcm (P ^ e₁ * m₁) (P ^ e₂ * m₂) ∣ P ^ e * (m₁ * m₂) := Nat.lcm_dvd hda hdb
  intro hdiv
  have hdiv' : P ^ k ∣ P ^ e * (m₁ * m₂) := dvd_trans hdiv hlcm
  have hnd12 : ¬ (P ∣ m₁ * m₂) := by
    intro h
    rcases hP.dvd_mul.mp h with h1 | h2
    · exact hnd1 h1
    · exact hnd2 h2
  have hle := pb008_pow_dvd_split hP hnd12 hdiv'
  omega

private lemma pb008_totient_primes_le (P : ℕ) :
    ∀ M, 0 < M → (∀ q, q.Prime → q ∣ M → q ≤ P) →
      ∀ q, q.Prime → q ∣ M.totient → q ≤ P := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM hle q hq hqtot
    by_cases hM1 : M = 1
    · subst hM1
      simp at hqtot
      exact absurd hqtot hq.ne_one
    · set r := M.minFac with hr_def
      have hr : r.Prime := Nat.minFac_prime hM1
      have hrM : r ∣ M := Nat.minFac_dvd M
      have hrP : r ≤ P := hle r hr hrM
      rcases pb008_split_prime_pow r hr M hM with ⟨e, m, hEq, hmpos, hnd⟩
      have hepos : 0 < e := by
        by_contra h0
        have he0 : e = 0 := by omega
        subst he0
        simp at hEq
        subst hEq
        exact hnd hrM
      have hcop : Nat.Coprime (r ^ e) m :=
        (hr.coprime_iff_not_dvd.mpr hnd).pow_left e
      have htot : M.totient = r ^ (e - 1) * (r - 1) * m.totient := by
        rw [hEq, Nat.totient_mul hcop, Nat.totient_prime_pow hr hepos]
      rw [htot] at hqtot
      rcases hq.dvd_mul.mp hqtot with hleft | hm_tot
      · rcases hq.dvd_mul.mp hleft with hpow | hsub
        · have hqr : q ∣ r := hq.dvd_of_dvd_pow hpow
          have : q ≤ r := Nat.le_of_dvd hr.pos hqr
          omega
        · have hsub_pos : 0 < r - 1 := by have := hr.two_le; omega
          have : q ≤ r - 1 := Nat.le_of_dvd hsub_pos hsub
          omega
      · have hmlt : m < M := by
          rw [hEq]
          have hpow_gt : 1 < r ^ e := one_lt_pow₀ hr.one_lt (by omega)
          exact lt_mul_of_one_lt_left hmpos hpow_gt
        have hmle : ∀ r', r'.Prime → r' ∣ m → r' ≤ P := by
          intro r' hr' hrm
          exact hle r' hr' (dvd_trans hrm ⟨r ^ e, by rw [hEq, mul_comm]⟩)
        exact ih m hmlt hmpos hmle q hq hm_tot

private lemma pb008_totient_not_pow_dvd {P k M : ℕ} (hP : P.Prime) (hM : 0 < M)
    (hle : ∀ q, q.Prime → q ∣ M → q ≤ P) (hnd : ¬ (P ^ (k + 1) ∣ M)) :
    ¬ (P ^ (k + 1) ∣ M.totient) := by
  rcases pb008_split_prime_pow P hP M hM with ⟨e, m, hEq, hmpos, hndm⟩
  have hmle : ∀ q, q.Prime → q ∣ m → q ≤ P - 1 := by
    intro q hq hqm
    have hqP : q ≤ P := hle q hq (dvd_trans hqm ⟨P ^ e, by rw [hEq, mul_comm]⟩)
    have hqne : q ≠ P := by intro h; subst h; exact hndm hqm
    omega
  have hPnd_mtot : ¬ (P ∣ m.totient) := by
    intro hd
    have := pb008_totient_primes_le (P - 1) m hmpos hmle P hP hd
    have := hP.two_le
    omega
  by_cases he0 : e = 0
  · subst he0
    simp at hEq
    subst hEq
    intro hdiv
    exact hPnd_mtot (dvd_trans (dvd_pow_self P (Nat.succ_ne_zero k)) hdiv)
  · have hepos : 0 < e := by omega
    have he_le : e ≤ k := by
      by_contra hgt; push_neg at hgt
      exact hnd (dvd_mul_of_dvd_left (pow_dvd_pow P hgt) m |>.trans (by rw [hEq]))
    have hcop : Nat.Coprime (P ^ e) m := (hP.coprime_iff_not_dvd.mpr hndm).pow_left e
    have htot : M.totient = P ^ (e - 1) * ((P - 1) * m.totient) := by
      rw [hEq, Nat.totient_mul hcop, Nat.totient_prime_pow hP hepos]
      ring
    have hnd_sub : ¬ (P ∣ P - 1) := by
      intro hd
      have h1 : 0 < P - 1 := by have := hP.two_le; omega
      have h2 := Nat.le_of_dvd h1 hd
      omega
    have hnd_rest : ¬ (P ∣ (P - 1) * m.totient) := by
      intro hd
      rcases hP.dvd_mul.mp hd with h1 | h2
      · exact hnd_sub h1
      · exact hPnd_mtot h2
    intro hdiv
    rw [htot] at hdiv
    have := pb008_pow_dvd_split hP hnd_rest hdiv
    omega

private lemma pb008_totient_val_drop {P k M : ℕ} (hP : P.Prime) (hM : 0 < M)
    (hle : ∀ q, q.Prime → q ∣ M → q ≤ P) (hPM : P ∣ M) (hnd : ¬ (P ^ (k + 2) ∣ M)) :
    ¬ (P ^ (k + 1) ∣ M.totient) := by
  rcases pb008_split_prime_pow P hP M hM with ⟨e, m, hEq, hmpos, hndm⟩
  have hepos : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    subst he0; simp at hEq; subst hEq; exact hndm hPM
  have he_le : e ≤ k + 1 := by
    by_contra hgt; push_neg at hgt
    exact hnd (dvd_mul_of_dvd_left (pow_dvd_pow P hgt) m |>.trans (by rw [hEq]))
  have hmle : ∀ q, q.Prime → q ∣ m → q ≤ P - 1 := by
    intro q hq hqm
    have hqP : q ≤ P := hle q hq (dvd_trans hqm ⟨P ^ e, by rw [hEq, mul_comm]⟩)
    have hqne : q ≠ P := by intro h; subst h; exact hndm hqm
    omega
  have hPnd_mtot : ¬ (P ∣ m.totient) := by
    intro hd
    have := pb008_totient_primes_le (P - 1) m hmpos hmle P hP hd
    have := hP.two_le
    omega
  have hcop : Nat.Coprime (P ^ e) m := (hP.coprime_iff_not_dvd.mpr hndm).pow_left e
  have htot : M.totient = P ^ (e - 1) * ((P - 1) * m.totient) := by
    rw [hEq, Nat.totient_mul hcop, Nat.totient_prime_pow hP hepos]
    ring
  have hnd_sub : ¬ (P ∣ P - 1) := by
    intro hd
    have h1 : 0 < P - 1 := by have := hP.two_le; omega
    have h2 := Nat.le_of_dvd h1 hd
    omega
  have hnd_rest : ¬ (P ∣ (P - 1) * m.totient) := by
    intro hd
    rcases hP.dvd_mul.mp hd with h1 | h2
    · exact hnd_sub h1
    · exact hPnd_mtot h2
  intro hdiv
  rw [htot] at hdiv
  have := pb008_pow_dvd_split hP hnd_rest hdiv
  omega

private lemma pb008_pow_modeq_prime_pow {y e₁ e₂ M p r : ℕ} (hM : 0 < M)
    (hp : p.Prime) (hpr : p ^ r ∣ M)
    (he : e₁ ≡ e₂ [MOD M.totient]) (h1 : M ≤ e₁) (h2 : M ≤ e₂) :
    y ^ e₁ ≡ y ^ e₂ [MOD p ^ r] := by
  have hr_le_M : r ≤ M := by
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    have hpow : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
    have hdvd : p ^ r ≤ M := Nat.le_of_dvd hM hpr
    omega
  by_cases hpy : p ∣ y
  · have hd1 : p ^ r ∣ y ^ e₁ :=
      dvd_trans (pow_dvd_pow_of_dvd hpy r) (pow_dvd_pow y (by omega))
    have hd2 : p ^ r ∣ y ^ e₂ :=
      dvd_trans (pow_dvd_pow_of_dvd hpy r) (pow_dvd_pow y (by omega))
    exact (Nat.modEq_zero_iff_dvd.mpr hd1).trans (Nat.modEq_zero_iff_dvd.mpr hd2).symm
  · have hcop : Nat.Coprime y (p ^ r) := (hp.coprime_iff_not_dvd.mpr hpy).symm.pow_right r
    have heul : y ^ (p ^ r).totient ≡ 1 [MOD p ^ r] := Nat.ModEq.pow_totient hcop
    have htdvd : (p ^ r).totient ∣ M.totient := Nat.totient_dvd_of_dvd hpr
    have htot1 : y ^ M.totient ≡ 1 [MOD p ^ r] := by
      rcases htdvd with ⟨q, hq⟩
      rw [hq, pow_mul]
      simpa using heul.pow q
    have hstep : ∀ a b, a ≤ b → a ≡ b [MOD M.totient] → y ^ a ≡ y ^ b [MOD p ^ r] := by
      intro a b hab hmod
      have hd : M.totient ∣ b - a := (Nat.modEq_iff_dvd' hab).mp hmod
      rcases hd with ⟨d, hd⟩
      have hb : b = a + M.totient * d := by omega
      rw [hb, pow_add, pow_mul]
      have h1' : (y ^ M.totient) ^ d ≡ 1 ^ d [MOD p ^ r] := htot1.pow d
      simpa using (Nat.ModEq.refl (y ^ a)).mul h1'.symm
    rcases le_total e₁ e₂ with hle | hle
    · exact hstep e₁ e₂ hle he
    · exact (hstep e₂ e₁ hle he.symm).symm

private lemma pb008_pow_modeq {y e₁ e₂ M : ℕ} (hM : 0 < M)
    (he : e₁ ≡ e₂ [MOD M.totient]) (h1 : M ≤ e₁) (h2 : M ≤ e₂) :
    y ^ e₁ ≡ y ^ e₂ [MOD M] := by
  have haux : ∀ a b, y ^ a ≤ y ^ b → a ≡ b [MOD M.totient] → M ≤ a → M ≤ b →
      y ^ a ≡ y ^ b [MOD M] := by
    intro a b hle hmod ha hb
    rw [Nat.modEq_iff_dvd' hle, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p r hp hpr
    rw [← Nat.modEq_iff_dvd' hle]
    exact pb008_pow_modeq_prime_pow hM hp hpr hmod ha hb
  rcases le_total (y ^ e₁) (y ^ e₂) with hle | hle
  · exact haux e₁ e₂ hle he h1 h2
  · exact (haux e₂ e₁ hle he.symm h2 h1).symm

private lemma pb008_F_periodic
    (F : ℕ → ℕ) (hF1 : F 1 = 1) (hF_rec : ∀ n ≥ 1, F (n + 1) = (n + 1) ^ F n)
    (P : ℕ) (hP : P.Prime) (k : ℕ) :
    ∀ M, 0 < M → (∀ q, q.Prime → q ∣ M → q ≤ P) → ¬ (P ^ (k + 1) ∣ M) →
      ∃ N₀ ≥ 1, ∃ T ≥ 1,
        (∀ q, q.Prime → q ∣ T → q ≤ P) ∧
        ¬ (P ^ (k + 1) ∣ T) ∧
        (∀ n ≥ N₀, ∀ t : ℕ, F (n + t * T) ≡ F n [MOD M]) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM hle hnd
    by_cases hM1 : M = 1
    · subst hM1
      refine ⟨1, le_rfl, 1, le_rfl, ?_, ?_, ?_⟩
      · intro q hq hd; exact absurd hd hq.not_dvd_one
      · intro hd
        have : P ^ (k + 1) ≤ 1 := Nat.le_of_dvd (by norm_num) hd
        have : 2 ≤ P ^ (k + 1) := le_trans hP.two_le (Nat.le_self_pow (Nat.succ_ne_zero k) P)
        omega
      · intro n _ t; exact Nat.modEq_one
    · have hMgt1 : 1 < M := by omega
      have htot_pos : 0 < M.totient := Nat.totient_pos.mpr hM
      have htot_lt : M.totient < M := Nat.totient_lt M hMgt1
      have htot_le : ∀ q, q.Prime → q ∣ M.totient → q ≤ P :=
        pb008_totient_primes_le P M hM hle
      have htot_nd : ¬ (P ^ (k + 1) ∣ M.totient) :=
        pb008_totient_not_pow_dvd hP hM hle hnd
      rcases ih M.totient htot_lt htot_pos htot_le htot_nd with
        ⟨N₁, hN1, T₁, hT1, hT1_le, hT1_nd, hT1_per⟩
      set T := Nat.lcm M T₁
      have hTpos : 0 < T := Nat.lcm_pos hM hT1
      have hT_le : ∀ q, q.Prime → q ∣ T → q ≤ P := by
        intro q hq hqT
        have hqmul : q ∣ M * T₁ :=
          dvd_trans hqT (Nat.lcm_dvd (dvd_mul_right M T₁) (dvd_mul_left T₁ M))
        rcases hq.dvd_mul.mp hqmul with h1 | h2
        · exact hle q hq h1
        · exact hT1_le q hq h2
      have hT_nd : ¬ (P ^ (k + 1) ∣ T) :=
        pb008_not_pow_dvd_lcm hP hM hT1 hnd hT1_nd
      set N₀ := max (N₁ + 1) (M + 1)
      have hstep : ∀ n ≥ N₀, F (n + T) ≡ F n [MOD M] := by
        intro n hn
        have hn1 : 1 ≤ n - 1 := by omega
        have hn_eq : n = (n - 1) + 1 := by omega
        have hnT_eq : n + T = (n - 1 + T) + 1 := by omega
        have hF_n : F n = n ^ F (n - 1) := by
          conv_lhs => rw [hn_eq]
          rw [hF_rec (n - 1) hn1, ← hn_eq]
        have hF_nT : F (n + T) = (n + T) ^ F (n - 1 + T) := by
          conv_lhs => rw [hnT_eq]
          rw [hF_rec (n - 1 + T) (by omega), ← hnT_eq]
        rw [hF_nT, hF_n]
        have hMT : M ∣ T := Nat.dvd_lcm_left M T₁
        have hbase : n + T ≡ n [MOD M] := by
          rcases hMT with ⟨q, hq⟩
          rw [hq]
          have := (Nat.ModEq.refl n).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M q))
          simpa using this
        have h1 : (n + T) ^ F (n - 1 + T) ≡ n ^ F (n - 1 + T) [MOD M] :=
          hbase.pow (F (n - 1 + T))
        have hT1T : T₁ ∣ T := Nat.dvd_lcm_right M T₁
        have hexp : F (n - 1 + T) ≡ F (n - 1) [MOD M.totient] := by
          rcases hT1T with ⟨q, hq⟩
          rw [hq, mul_comm]
          exact hT1_per (n - 1) (by omega) q
        have hge1 : M ≤ F (n - 1 + T) :=
          le_trans (by omega) (pb008_F_ge F hF1 hF_rec (n - 1 + T) (by omega))
        have hge2 : M ≤ F (n - 1) :=
          le_trans (by omega) (pb008_F_ge F hF1 hF_rec (n - 1) hn1)
        have h2 : n ^ F (n - 1 + T) ≡ n ^ F (n - 1) [MOD M] :=
          pb008_pow_modeq hM hexp hge1 hge2
        exact h1.trans h2
      refine ⟨N₀, by omega, T, hTpos, hT_le, hT_nd, ?_⟩
      intro n hn t
      induction t with
      | zero => simpa using Nat.ModEq.refl (F n)
      | succ t iht =>
        have hrew : n + (t + 1) * T = (n + t * T) + T := by ring
        rw [hrew]
        exact (hstep (n + t * T) (by omega)).trans iht

private lemma pb008_solve
    (F : ℕ → ℕ) (hF1 : F 1 = 1) (hF_rec : ∀ n ≥ 1, F (n + 1) = (n + 1) ^ F n)
    (a : ℤ) (ha : 0 < a) :
    ∀ P : ℕ, ∀ c : ℕ, 0 < c → (∀ q, q.Prime → q ∣ c → q ≤ P) →
      ∀ b : ℤ, ∀ N ≥ 1, ∃ n ≥ N, (c : ℤ) ∣ a ^ F n + (n : ℤ) - b := by
  intro P
  induction P with
  | zero =>
    intro c hc hle b N hN
    have hc1 : c = 1 := by
      by_contra hne
      have hp := Nat.minFac_prime hne
      have hd := Nat.minFac_dvd c
      have := hle c.minFac hp hd
      have := hp.two_le
      omega
    subst hc1
    exact ⟨N, le_rfl, one_dvd _⟩
  | succ P ihP =>
    by_cases hP : (P + 1).Prime
    · have hinner : ∀ k : ℕ, ∀ c : ℕ, 0 < c →
          (∀ q, q.Prime → q ∣ c → q ≤ P + 1) → ¬ ((P + 1) ^ (k + 1) ∣ c) →
          ∀ b : ℤ, ∀ N ≥ 1, ∃ n ≥ N, (c : ℤ) ∣ a ^ F n + (n : ℤ) - b := by
        intro k
        induction k with
        | zero =>
          intro c hc hle hnd b N hN
          have hle' : ∀ q, q.Prime → q ∣ c → q ≤ P := by
            intro q hq hqc
            have hqle := hle q hq hqc
            have hqne : q ≠ P + 1 := by
              intro h; subst h; exact hnd (by simpa using hqc)
            omega
          exact ihP c hc hle' b N hN
        | succ k ihk =>
          intro c hc hle hnd b N hN
          by_cases hnd' : ¬ ((P + 1) ^ (k + 1) ∣ c)
          · exact ihk c hc hle hnd' b N hN
          · push_neg at hnd'
            have hPc : P + 1 ∣ c := dvd_trans (dvd_pow_self (P + 1) (Nat.succ_ne_zero k)) hnd'
            rcases hPc with ⟨c', hc'⟩
            have hc'_pos : 0 < c' := by
              by_contra h0
              have : c' = 0 := by omega
              subst this; omega
            have hc'_le : ∀ q, q.Prime → q ∣ c' → q ≤ P + 1 := by
              intro q hq hqc'
              exact hle q hq (dvd_trans hqc' ⟨P + 1, by rw [hc', mul_comm]⟩)
            have hc'_nd : ¬ ((P + 1) ^ (k + 1) ∣ c') := by
              intro hd
              apply hnd
              rw [hc', pow_succ']
              exact mul_dvd_mul_left (P + 1) hd
            have htot_pos : 0 < c.totient := Nat.totient_pos.mpr hc
            have htot_le : ∀ q, q.Prime → q ∣ c.totient → q ≤ P + 1 :=
              pb008_totient_primes_le (P + 1) c hc hle
            have htot_nd : ¬ ((P + 1) ^ (k + 1) ∣ c.totient) :=
              pb008_totient_val_drop hP hc hle ⟨c', hc'⟩ hnd
            rcases pb008_F_periodic F hF1 hF_rec (P + 1) hP k c.totient
                htot_pos htot_le htot_nd with
              ⟨N₀, hN0, T, hTpos, hT_le, hT_nd, hT_per⟩
            set D := Nat.lcm c' T
            have hDpos : 0 < D := Nat.lcm_pos hc'_pos hTpos
            have hD_le : ∀ q, q.Prime → q ∣ D → q ≤ P + 1 := by
              intro q hq hqD
              have hqmul : q ∣ c' * T :=
                dvd_trans hqD (Nat.lcm_dvd (dvd_mul_right c' T) (dvd_mul_left T c'))
              rcases hq.dvd_mul.mp hqmul with h1 | h2
              · exact hc'_le q hq h1
              · exact hT_le q hq h2
            have hD_nd : ¬ ((P + 1) ^ (k + 1) ∣ D) :=
              pb008_not_pow_dvd_lcm hP hc'_pos hTpos hc'_nd hT_nd
            rcases ihk D hDpos hD_le hD_nd b (max N (max N₀ c)) (by omega) with
              ⟨n₀, hn₀, hD_dvd⟩
            rcases hD_dvd with ⟨q, hq⟩
            set t : ℕ := ((-q) % ((P + 1 : ℕ) : ℤ)).toNat
            have ht_cast : (t : ℤ) = (-q) % ((P + 1 : ℕ) : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg (-q) (by positivity))
            have hP_dvd_qt : ((P + 1 : ℕ) : ℤ) ∣ q + (t : ℤ) := by
              have hdiv := Int.emod_add_mul_ediv (-q) ((P + 1 : ℕ) : ℤ)
              refine ⟨-((-q) / ((P + 1 : ℕ) : ℤ)), ?_⟩
              linarith [ht_cast, hdiv]
            set n := n₀ + t * D
            refine ⟨n, by omega, ?_⟩
            have hTD : T ∣ D := Nat.dvd_lcm_right c' T
            have hF_mod : F n ≡ F n₀ [MOD c.totient] := by
              rcases hTD with ⟨u, hu⟩
              have hn_rew : n = n₀ + (t * u) * T := by
                show n₀ + t * D = n₀ + (t * u) * T
                rw [hu]; ring
              rw [hn_rew]
              exact hT_per n₀ (by omega) (t * u)
            have hFn_ge : c ≤ F n :=
              le_trans (by omega) (pb008_F_ge F hF1 hF_rec n (by omega))
            have hFn0_ge : c ≤ F n₀ :=
              le_trans (by omega) (pb008_F_ge F hF1 hF_rec n₀ (by omega))
            have ha_mod : a.toNat ^ F n ≡ a.toNat ^ F n₀ [MOD c] :=
              pb008_pow_modeq hc hF_mod hFn_ge hFn0_ge
            have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
            have ha_dvd : (c : ℤ) ∣ a ^ F n - a ^ F n₀ := by
              have h1 : ((a.toNat ^ F n : ℕ) : ℤ) ≡ ((a.toNat ^ F n₀ : ℕ) : ℤ) [ZMOD (c : ℤ)] :=
                Int.natCast_modEq_iff.mpr ha_mod
              rw [Int.modEq_iff_dvd] at h1
              push_cast [ha_eq] at h1
              have h2 : (c : ℤ) ∣ -(a ^ F n₀ - a ^ F n) := dvd_neg.mpr h1
              simpa [neg_sub] using h2
            have hc'_D : (c' : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_lcm_left c' T)
            have hc_Dqt : (c : ℤ) ∣ (D : ℤ) * (q + (t : ℤ)) := by
              have hceq : (c : ℤ) = (c' : ℤ) * ((P + 1 : ℕ) : ℤ) := by
                exact_mod_cast (show c = c' * (P + 1) by rw [hc', mul_comm])
              rw [hceq]
              exact mul_dvd_mul hc'_D hP_dvd_qt
            have hexpr : a ^ F n + (n : ℤ) - b =
                (a ^ F n - a ^ F n₀) + (D : ℤ) * (q + (t : ℤ)) := by
              have hn_cast : (n : ℤ) = (n₀ : ℤ) + (t : ℤ) * (D : ℤ) := by
                show ((n₀ + t * D : ℕ) : ℤ) = (n₀ : ℤ) + (t : ℤ) * (D : ℤ)
                push_cast; ring
              linarith [hq, hn_cast]
            rw [hexpr]
            exact dvd_add ha_dvd hc_Dqt
      intro c hc hle b N hN
      have hnd : ¬ ((P + 1) ^ (c + 1) ∣ c) := by
        intro hd
        have h1 : (P + 1) ^ (c + 1) ≤ c := Nat.le_of_dvd hc hd
        have h2 : c + 1 < 2 ^ (c + 1) := Nat.lt_two_pow_self
        have h3 : 2 ^ (c + 1) ≤ (P + 1) ^ (c + 1) := Nat.pow_le_pow_left hP.two_le (c + 1)
        omega
      exact hinner c c hc hle hnd b N hN
    · intro c hc hle b N hN
      have hle' : ∀ q, q.Prime → q ∣ c → q ≤ P := by
        intro q hq hqc
        have hqle := hle q hq hqc
        have hqne : q ≠ P + 1 := by intro h; subst h; exact hP hq
        omega
      exact ihP c hc hle' b N hN

/-
Let $\left\{F_{n}\right\}_{n \geq 1}$ be a sequence of integers satisfying $F_{1}=1$ and for $n \geq 2$,
\[
F_{n}=n^{F_{n-1}}.
\]
For example, $F_3 = 3^2= 9$ and $F_4 = 4^9$.

Prove that for any positive integers $a, c$ and integer $b$, there exists a positive integer $n$ such that the following expression is an integer:

\[
\frac{a^{F_{n}}+n-b}{c}.
\]
-/
theorem PBAdvanced008
    (F : ℕ → ℕ) (hF1 : F 1 = 1) (hF_rec : ∀ n ≥ 1, F (n+1) = (n+1) ^ F n)
    (a b c : ℤ) (ha : 0 < a) (hc : 0 < c) :
    ∃ᵉ (n ≥ 1) (m : ℤ), (a ^ F n + n - b : ℚ) / c = m := by
  have hc_pos : 0 < c.toNat := by omega
  have hc_eq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc.le
  have hle : ∀ q, q.Prime → q ∣ c.toNat → q ≤ c.toNat := fun q _ hd => Nat.le_of_dvd hc_pos hd
  rcases pb008_solve F hF1 hF_rec a ha c.toNat c.toNat hc_pos hle b 1 le_rfl with
    ⟨n, hn, hdvd⟩
  rw [hc_eq] at hdvd
  rcases hdvd with ⟨m, hm⟩
  refine ⟨n, hn, m, ?_⟩
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hm' : (a ^ F n + (n : ℚ) - b : ℚ) = (c : ℚ) * (m : ℚ) := by
    have h1 : ((a ^ F n + (n : ℤ) - b : ℤ) : ℚ) = ((c * m : ℤ) : ℚ) := by exact_mod_cast hm
    push_cast at h1
    exact h1
  rw [hm']
  field_simp
