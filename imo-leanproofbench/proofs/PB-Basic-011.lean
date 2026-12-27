import Mathlib

-- Let $A\subset \{1,2,\ldots,2000\}$, $|A|=1000$, such that $a$ does not divide $b$ for all distinct elements $a,b\in A$. For a set $X$ as above let us denote with $m_{X}$ the smallest element in $X$. Find $\min m_{A}$ (for all $A$ with the above properties).
-- Answer: 64

variable (A : Finset ℕ)

def Acond := A ⊆ Finset.Icc 1 2000 ∧ A.card = 1000 ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

private def twoExp (n : ℕ) : ℕ := n.factorization 2
private def oddPart (n : ℕ) : ℕ := n / 2 ^ (n.factorization 2)

private lemma eq_pow_two_mul_oddPart (n : ℕ) : n = 2 ^ twoExp n * oddPart n := by
  have hdvd : 2 ^ twoExp n ∣ n := Nat.ordProj_dvd n 2
  exact (Nat.mul_div_cancel' hdvd).symm

private lemma oddPart_odd {n : ℕ} (hn : n ≠ 0) : oddPart n % 2 = 1 := by
  have hndvd : ¬ 2 ∣ oddPart n := Nat.not_dvd_ordCompl Nat.prime_two hn
  omega

private lemma oddPart_le (n : ℕ) : oddPart n ≤ n := Nat.div_le_self n _

private lemma oddPart_pow_two_mul {u : ℕ} (hu : u % 2 = 1) (k : ℕ) :
    oddPart (2 ^ k * u) = u := by
  have hu0 : u ≠ 0 := by omega
  have h2ndvd : ¬ 2 ∣ u := by omega
  have hfac : (2 ^ k * u).factorization 2 = k := by
    rw [Nat.factorization_mul (by positivity) hu0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2ndvd, add_zero]
  simp only [oddPart, hfac]
  exact Nat.mul_div_cancel_left u (by positivity)

private lemma pow_three_mul_odd {u : ℕ} (hu : u % 2 = 1) (j : ℕ) : (3 ^ j * u) % 2 = 1 := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    omega

private lemma lower_bound (S : Finset ℕ) (h : Acond S) : (64 : WithTop ℕ) ≤ S.min := by
  rcases h with ⟨hsub, hcard, hanti⟩
  let odds : Finset ℕ := (Finset.range 1000).image (fun i => 2 * i + 1)
  have hodds_card : odds.card = 1000 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  have himg_sub : S.image oddPart ⊆ odds := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    have haIcc := Finset.mem_Icc.mp (hsub ha)
    have hodd := oddPart_odd (by omega : a ≠ 0)
    have hle := oddPart_le a
    exact Finset.mem_image.mpr ⟨oddPart a / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hinj : Set.InjOn oddPart (S : Set ℕ) := by
    intro a ha b hb heq
    by_contra hne
    have h1 := eq_pow_two_mul_oddPart a
    have h2 := eq_pow_two_mul_oddPart b
    rcases le_total (twoExp a) (twoExp b) with hle | hle
    · have hdvd : a ∣ b := by
        rw [h1, h2, heq]
        exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 hle) _
      exact hanti a ha b hb hne hdvd
    · have hdvd : b ∣ a := by
        rw [h1, h2, heq]
        exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 hle) _
      exact hanti b hb a ha (Ne.symm hne) hdvd
  have himg_eq : S.image oddPart = odds := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injOn hinj, hcard, hodds_card]
  have hexists : ∀ v, v % 2 = 1 → v ≤ 2000 → ∃ b ∈ S, oddPart b = v := by
    intro v hv1 hv2
    have hv_mem : v ∈ S.image oddPart := by
      rw [himg_eq]
      exact Finset.mem_image.mpr ⟨v / 2, Finset.mem_range.mpr (by omega), by omega⟩
    exact Finset.mem_image.mp hv_mem
  apply Finset.le_min
  intro a ha
  have haIcc := Finset.mem_Icc.mp (hsub ha)
  change ((64 : ℕ) : WithTop ℕ) ≤ (a : WithTop ℕ)
  apply WithTop.coe_le_coe.mpr
  by_contra hlt
  push_neg at hlt
  set k := twoExp a
  set u := oddPart a
  have ha0 : a ≠ 0 := by omega
  have ha_eq : a = 2 ^ k * u := eq_pow_two_mul_oddPart a
  have hu_odd : u % 2 = 1 := oddPart_odd ha0
  have hu_pos : 1 ≤ u := by omega
  have hk_le : k ≤ 5 := by
    by_contra hk6
    have hpow : 64 ≤ 2 ^ k := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hku : 2 ^ k * u < 64 := by linarith
  have h3_le : 3 ^ (k + 1) * u ≤ 2000 := by
    revert hku
    interval_cases k <;> intro hku <;> omega
  have hchain : ∀ j ≤ k + 1, ∃ b ∈ S, oddPart b = 3 ^ j * u ∧ twoExp b + j ≤ k := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨a, ha, by simp [u], by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨b, hb, hbu, hbe⟩ := ih (by omega)
      have hv_odd : (3 ^ (j + 1) * u) % 2 = 1 := pow_three_mul_odd hu_odd (j + 1)
      have hv_le : 3 ^ (j + 1) * u ≤ 2000 := by
        have hpow : 3 ^ (j + 1) ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) hj
        nlinarith
      obtain ⟨c, hc, hcu⟩ := hexists (3 ^ (j + 1) * u) hv_odd hv_le
      have hbc_ne : b ≠ c := by
        intro heq
        subst heq
        have heq' : 3 ^ j * u = 3 * (3 ^ j * u) := by
          calc 3 ^ j * u = 3 ^ (j + 1) * u := hbu.symm.trans hcu
            _ = 3 * (3 ^ j * u) := by rw [pow_succ']; ring
        have hpos : 0 < 3 ^ j * u := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        omega
      have hce_lt : twoExp c < twoExp b := by
        by_contra hge
        push_neg at hge
        have hdvd : b ∣ c := by
          rw [eq_pow_two_mul_oddPart b, eq_pow_two_mul_oddPart c, hbu, hcu, pow_succ', mul_assoc]
          exact mul_dvd_mul (Nat.pow_dvd_pow 2 hge) (dvd_mul_left _ 3)
        exact hanti b hb c hc hbc_ne hdvd
      exact ⟨c, hc, hcu, by omega⟩
  obtain ⟨b, _, _, hbad⟩ := hchain (k + 1) le_rfl
  omega

private def kExp (u : ℕ) : ℕ :=
  if u < 3 then 6
  else if u < 9 then 5
  else if u < 27 then 4
  else if u < 81 then 3
  else if u < 243 then 2
  else if u < 729 then 1
  else 0

private def fElem (u : ℕ) : ℕ := 2 ^ kExp u * u

private lemma fElem_bounds {u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ 1999) :
    64 ≤ fElem u ∧ fElem u ≤ 2000 := by
  dsimp only [fElem, kExp]
  by_cases h1 : u < 3
  · simp only [h1, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : u < 9
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : u < 27
      · simp only [h3, ↓reduceIte]; omega
      · simp only [h3, ↓reduceIte]
        by_cases h4 : u < 81
        · simp only [h4, ↓reduceIte]; omega
        · simp only [h4, ↓reduceIte]
          by_cases h5 : u < 243
          · simp only [h5, ↓reduceIte]; omega
          · simp only [h5, ↓reduceIte]
            by_cases h6 : u < 729
            · simp only [h6, ↓reduceIte]; omega
            · simp only [h6, ↓reduceIte]; omega

private lemma kExp_lt_of_three_mul_le {u v : ℕ} (hu1 : 1 ≤ u) (hv2 : v ≤ 1999) (h : 3 * u ≤ v) :
    kExp v < kExp u := by
  dsimp only [kExp]
  by_cases h1 : u < 3
  · have hv : ¬ v < 3 := by omega
    simp only [h1, hv, ↓reduceIte]
    split_ifs <;> omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : u < 9
    · have hv1 : ¬ v < 3 := by omega
      have hv2 : ¬ v < 9 := by omega
      simp only [h2, hv1, hv2, ↓reduceIte]
      split_ifs <;> omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : u < 27
      · have hv1 : ¬ v < 3 := by omega
        have hv2 : ¬ v < 9 := by omega
        have hv3 : ¬ v < 27 := by omega
        simp only [h3, hv1, hv2, hv3, ↓reduceIte]
        split_ifs <;> omega
      · simp only [h3, ↓reduceIte]
        by_cases h4 : u < 81
        · have hv1 : ¬ v < 3 := by omega
          have hv2 : ¬ v < 9 := by omega
          have hv3 : ¬ v < 27 := by omega
          have hv4 : ¬ v < 81 := by omega
          simp only [h4, hv1, hv2, hv3, hv4, ↓reduceIte]
          split_ifs <;> omega
        · simp only [h4, ↓reduceIte]
          by_cases h5 : u < 243
          · have hv1 : ¬ v < 3 := by omega
            have hv2 : ¬ v < 9 := by omega
            have hv3 : ¬ v < 27 := by omega
            have hv4 : ¬ v < 81 := by omega
            have hv5 : ¬ v < 243 := by omega
            simp only [h5, hv1, hv2, hv3, hv4, hv5, ↓reduceIte]
            split_ifs <;> omega
          · simp only [h5, ↓reduceIte]
            by_cases h6 : u < 729
            · have hv1 : ¬ v < 3 := by omega
              have hv2 : ¬ v < 9 := by omega
              have hv3 : ¬ v < 27 := by omega
              have hv4 : ¬ v < 81 := by omega
              have hv5 : ¬ v < 243 := by omega
              have hv6 : ¬ v < 729 := by omega
              simp only [h6, hv1, hv2, hv3, hv4, hv5, hv6, ↓reduceIte]
              omega
            · omega

private lemma upper_construction : ∃ S : Finset ℕ, Acond S ∧ S.min = 64 := by
  let S : Finset ℕ := (Finset.range 1000).image (fun i => fElem (2 * i + 1))
  refine ⟨S, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    have hb := fElem_bounds (u := 2 * i + 1) (by omega) (by omega)
    exact Finset.mem_Icc.mpr ⟨by omega, hb.2⟩
  · rw [Finset.card_image_of_injective]
    · exact Finset.card_range 1000
    · intro i j hij
      have h1 := oddPart_pow_two_mul (u := 2 * i + 1) (by omega) (kExp (2 * i + 1))
      have h2 := oddPart_pow_two_mul (u := 2 * j + 1) (by omega) (kExp (2 * j + 1))
      have hEq : oddPart (fElem (2 * i + 1)) = oddPart (fElem (2 * j + 1)) := congrArg oddPart hij
      simp only [fElem] at hEq
      omega
  · intro a ha b hb hne hdvd
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hi hj
    set u := 2 * i + 1
    set v := 2 * j + 1
    have hu_odd : u % 2 = 1 := by omega
    have hv_odd : v % 2 = 1 := by omega
    have huv_ne : u ≠ v := by
      intro h; apply hne; rw [h]
    have huv_dvd : u ∣ v := by
      have h1 : u ∣ 2 ^ kExp v * v := dvd_trans (dvd_mul_left u _) hdvd
      have hcop : Nat.Coprime u (2 ^ kExp v) := by
        apply Nat.Coprime.pow_right
        exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hu_odd))
      exact hcop.dvd_of_dvd_mul_left h1
    have hv_ge : 3 * u ≤ v := by
      rcases huv_dvd with ⟨q, hq⟩
      have hq1 : q ≠ 1 := by
        intro h; subst h; exact huv_ne (by omega)
      have hq_odd : q % 2 = 1 := by
        by_contra h
        have hq0 : q % 2 = 0 := by omega
        have h2 : (u * q) % 2 = 0 := by rw [Nat.mul_mod, hq0]; simp
        omega
      have hq3 : 3 ≤ q := by omega
      nlinarith
    have hk_le : kExp u ≤ kExp v := by
      have h1 : 2 ^ kExp u ∣ 2 ^ kExp v * v := dvd_trans (dvd_mul_right _ u) hdvd
      have hcop : Nat.Coprime (2 ^ kExp u) v := by
        apply Nat.Coprime.pow_left
        exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hv_odd)
      have h2 : 2 ^ kExp u ∣ 2 ^ kExp v := hcop.dvd_of_dvd_mul_right h1
      exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp h2
    have hk_gt : kExp v < kExp u := kExp_lt_of_three_mul_le (by omega) (by omega) hv_ge
    omega
  · apply le_antisymm
    · apply Finset.min_le
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by norm_num [fElem, kExp]⟩
    · apply Finset.le_min
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      change ((64 : ℕ) : WithTop ℕ) ≤ (fElem (2 * i + 1) : WithTop ℕ)
      exact WithTop.coe_le_coe.mpr (fElem_bounds (u := 2 * i + 1) (by omega) (by omega)).1

theorem PBBasic011 : sInf { Finset.min A | (A : Finset ℕ) (_ : Acond A) } = 64 := by
  apply le_antisymm
  · rcases upper_construction with ⟨S, hS, hmin⟩
    exact sInf_le ⟨S, hS, hmin⟩
  · apply le_sInf
    rintro x ⟨S, hS, rfl⟩
    exact lower_bound S hS
