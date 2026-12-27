import Mathlib

abbrev Coin := Fin 2

abbrev Coin.H : Coin := 0

abbrev Coin.T : Coin := 1

abbrev CoinConfig (n : ℕ) := Fin n → Coin

def CoinConfig.countH {n : ℕ} (c : CoinConfig n) : ℕ := (List.ofFn c).count .H

def CoinConfig.flip {n : ℕ} (c : CoinConfig n) (k : ℕ) : CoinConfig n :=
  fun i => if i.val + 1 = k then
    match c i with
    | .H => .T
    | .T => .H
  else c i

def CoinConfig.update {n : ℕ} (c : CoinConfig n) : Option (CoinConfig n) :=
  if c.countH = 0 then none else .some <| c.flip c.countH

def CoinConfig.updateMultipleTimes {n : ℕ} (c : CoinConfig n) : ℕ → Option (CoinConfig n)
  | 0 => if c.countH = 0 then none else .some c
  | k+1 => c.updateMultipleTimes k >>= update

abbrev imo_2019_p5_2_solution : ℕ → ℚ :=
  fun n => (n : ℚ) * ((n : ℚ) + 1) / 4 + 1 - 1 / (2 : ℚ) ^ n

private lemma coin_cases (x : Coin) : x = Coin.H ∨ x = Coin.T := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma countH_eq_sum {n : ℕ} (c : CoinConfig n) :
    c.countH = ∑ i : Fin n, if c i = Coin.H then 1 else 0 := by
  induction n with
  | zero => simp [CoinConfig.countH]
  | succ n ih =>
    rw [CoinConfig.countH, List.ofFn_succ, List.count_cons, Fin.sum_univ_succ]
    have hrec := ih (fun i : Fin n => c i.succ)
    simp only [CoinConfig.countH] at hrec
    rw [hrec]
    rcases coin_cases (c 0) with h | h
    · simp [h, Coin.H]; omega
    · simp [h, Coin.H, Coin.T]

private lemma countH_le {n : ℕ} (c : CoinConfig n) : c.countH ≤ n := by
  rw [countH_eq_sum]
  calc ∑ i : Fin n, (if c i = Coin.H then 1 else 0)
      ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = n := by simp

private def wt {n : ℕ} (c : CoinConfig n) : ℤ :=
  ∑ i : Fin n, if c i = Coin.H then (i.val + 1 : ℤ) else 0

private def pot {n : ℕ} (c : CoinConfig n) : ℤ :=
  2 * wt c - (c.countH : ℤ) ^ 2

private lemma countH_snoc {n : ℕ} (c : CoinConfig n) (x : Coin) :
    CoinConfig.countH (Fin.snoc c x) = c.countH + (if x = Coin.H then 1 else 0) := by
  rw [countH_eq_sum, countH_eq_sum, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma wt_snoc {n : ℕ} (c : CoinConfig n) (x : Coin) :
    wt (Fin.snoc c x : CoinConfig (n + 1)) = wt c + (if x = Coin.H then (n + 1 : ℤ) else 0) := by
  unfold wt
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma pot_snoc_T {n : ℕ} (c : CoinConfig n) :
    pot (Fin.snoc c Coin.T : CoinConfig (n + 1)) = pot c := by
  unfold pot
  rw [wt_snoc, countH_snoc]
  have hne : Coin.T ≠ Coin.H := by decide
  simp [hne]

private lemma pot_snoc_H {n : ℕ} (c : CoinConfig n) :
    pot (Fin.snoc c Coin.H : CoinConfig (n + 1)) = pot c + 2 * (n : ℤ) + 1 - 2 * (c.countH : ℤ) := by
  unfold pot
  rw [wt_snoc, countH_snoc]
  simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
  ring

private lemma pot_ge_countH : ∀ {n : ℕ} (c : CoinConfig n), pot c ≥ (c.countH : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro c
    simp [pot, wt, countH_eq_sum]
  | succ n ih =>
    intro c
    let c' : CoinConfig n := fun i => c i.castSucc
    have hc_eq : c = Fin.snoc c' (c (Fin.last n)) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last]
      · intro j; simp [c', Fin.snoc_castSucc]
    rw [hc_eq]
    have hih := ih c'
    have hle : (c'.countH : ℤ) ≤ n := by exact_mod_cast countH_le c'
    rcases coin_cases (c (Fin.last n)) with h | h
    · rw [h, pot_snoc_H, countH_snoc]
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      omega
    · rw [h, pot_snoc_T, countH_snoc]
      have hne : Coin.T ≠ Coin.H := by decide
      simp only [hne, ↓reduceIte, add_zero]
      exact hih

private lemma pot_eq_zero_iff {n : ℕ} (c : CoinConfig n) : pot c = 0 ↔ c.countH = 0 := by
  constructor
  · intro h
    have hge := pot_ge_countH c
    omega
  · intro h
    have hall : ∀ i : Fin n, c i ≠ Coin.H := by
      rw [countH_eq_sum, Finset.sum_eq_zero_iff] at h
      intro i hi
      have := h i (Finset.mem_univ i)
      simp [hi] at this
    have hwt : wt c = 0 := by
      unfold wt
      apply Finset.sum_eq_zero
      intro i _
      simp [hall i]
    simp [pot, hwt, h]

private lemma pot_step {n : ℕ} (c : CoinConfig n) (hc : c.countH ≠ 0) :
    pot (c.flip c.countH) = pot c - 1 := by
  have hle : c.countH ≤ n := countH_le c
  let idx : Fin n := ⟨c.countH - 1, by omega⟩
  have hidx_val : idx.val + 1 = c.countH := by simp [idx]; omega
  have hflip_ne : ∀ i : Fin n, i ≠ idx → c.flip c.countH i = c i := by
    intro i hi
    have hne : i.val + 1 ≠ c.countH := by
      intro h; apply hi; ext; simp [idx]; omega
    simp [CoinConfig.flip, hne]
  have hflip_eq : c.flip c.countH idx = if c idx = Coin.H then Coin.T else Coin.H := by
    simp only [CoinConfig.flip, hidx_val, ↓reduceIte]
    rcases coin_cases (c idx) with h | h <;> simp [h, Coin.H, Coin.T]
  have hcnt_split : ∀ (d : CoinConfig n),
      (d.countH : ℤ) = (if d idx = Coin.H then (1 : ℤ) else 0) +
        ∑ i ∈ Finset.univ.erase idx, (if d i = Coin.H then (1 : ℤ) else 0) := by
    intro d
    rw [countH_eq_sum, Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> simp
  have hwt_split : ∀ (d : CoinConfig n),
      wt d = (if d idx = Coin.H then (idx.val + 1 : ℤ) else 0) +
        ∑ i ∈ Finset.univ.erase idx, (if d i = Coin.H then (i.val + 1 : ℤ) else 0) := by
    intro d
    unfold wt
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
  have hcnt_rest :
      (∑ i ∈ Finset.univ.erase idx, if c.flip c.countH i = Coin.H then (1 : ℤ) else 0) =
      (∑ i ∈ Finset.univ.erase idx, if c i = Coin.H then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hflip_ne i (Finset.ne_of_mem_erase hi)]
  have hwt_rest :
      (∑ i ∈ Finset.univ.erase idx, if c.flip c.countH i = Coin.H then (i.val + 1 : ℤ) else 0) =
      (∑ i ∈ Finset.univ.erase idx, if c i = Coin.H then (i.val + 1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hflip_ne i (Finset.ne_of_mem_erase hi)]
  have hcnt1 := hcnt_split c
  have hcnt2 := hcnt_split (c.flip c.countH)
  have hwt1 := hwt_split c
  have hwt2 := hwt_split (c.flip c.countH)
  rw [hcnt_rest] at hcnt2
  rw [hwt_rest] at hwt2
  have hidx_z : (idx.val + 1 : ℤ) = (c.countH : ℤ) := by exact_mod_cast hidx_val
  rcases coin_cases (c idx) with h | h
  · have hf : c.flip c.countH idx = Coin.T := by rw [hflip_eq, if_pos h]
    have hne : Coin.T ≠ Coin.H := by decide
    simp only [h, ↓reduceIte] at hcnt1 hwt1
    simp only [hf, hne, ↓reduceIte, zero_add] at hcnt2 hwt2
    have hcnt_diff : ((c.flip c.countH).countH : ℤ) = (c.countH : ℤ) - 1 := by omega
    have hwt_diff : wt (c.flip c.countH) = wt c - (c.countH : ℤ) := by omega
    unfold pot
    rw [hcnt_diff, hwt_diff]
    ring
  · have hf : c.flip c.countH idx = Coin.H := by
      have hne : Coin.T ≠ Coin.H := by decide
      rw [hflip_eq, if_neg (by rw [h]; exact hne)]
    have hne : Coin.T ≠ Coin.H := by decide
    simp only [h, hne, ↓reduceIte, zero_add] at hcnt1 hwt1
    simp only [hf, ↓reduceIte] at hcnt2 hwt2
    have hcnt_diff : ((c.flip c.countH).countH : ℤ) = (c.countH : ℤ) + 1 := by omega
    have hwt_diff : wt (c.flip c.countH) = wt c + (c.countH : ℤ) := by omega
    unfold pot
    rw [hcnt_diff, hwt_diff]
    ring

private lemma updateMultipleTimes_some {n : ℕ} (c : CoinConfig n) (hpos : 0 < pot c) :
    ∀ t : ℕ, (t : ℤ) ≤ pot c →
      ∃ c' : CoinConfig n, c.updateMultipleTimes t = .some c' ∧ pot c' = pot c - t := by
  intro t
  induction t with
  | zero =>
    intro _
    have hne : c.countH ≠ 0 := by
      intro h0
      have := (pot_eq_zero_iff c).mpr h0
      omega
    exact ⟨c, by simp [CoinConfig.updateMultipleTimes, hne], by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨c', hc', hpot'⟩ := ih (by omega)
    have hpos' : 0 < pot c' := by omega
    have hne' : c'.countH ≠ 0 := by
      intro h0
      have := (pot_eq_zero_iff c').mpr h0
      omega
    refine ⟨c'.flip c'.countH, ?_, ?_⟩
    · simp [CoinConfig.updateMultipleTimes, hc', CoinConfig.update, hne']
    · rw [pot_step c' hne', hpot']
      push_cast
      omega

private lemma updateMultipleTimes_none_pos {n : ℕ} (c : CoinConfig n) (hpos : 0 < pot c) :
    c.updateMultipleTimes ((pot c).toNat + 1) = .none := by
  have hle : ((pot c).toNat : ℤ) ≤ pot c := by omega
  obtain ⟨c', hc', hpot'⟩ := updateMultipleTimes_some c hpos (pot c).toNat hle
  have hpot0 : pot c' = 0 := by omega
  have hcnt0 : c'.countH = 0 := (pot_eq_zero_iff c').mp hpot0
  simp [CoinConfig.updateMultipleTimes, hc', CoinConfig.update, hcnt0]

private lemma exists_none {n : ℕ} (c : CoinConfig n) :
    ∃ N : ℕ, c.updateMultipleTimes N = .none := by
  have hge := pot_ge_countH c
  by_cases hpos : 0 < pot c
  · exact ⟨(pot c).toNat + 1, updateMultipleTimes_none_pos c hpos⟩
  · have hpot0 : pot c = 0 := by omega
    have hcnt0 : c.countH = 0 := (pot_eq_zero_iff c).mp hpot0
    exact ⟨0, by simp [CoinConfig.updateMultipleTimes, hcnt0]⟩

private lemma find_eq_pot {n : ℕ} (c : CoinConfig n) (h : ∃ N : ℕ, c.updateMultipleTimes N = .none) :
    (Nat.find h : ℤ) = pot c + (if c.countH = 0 then 0 else 1) := by
  classical
  have hge := pot_ge_countH c
  by_cases h0 : c.countH = 0
  · have hpot0 : pot c = 0 := (pot_eq_zero_iff c).mpr h0
    have hfind : Nat.find h = 0 := by
      rw [Nat.find_eq_zero]
      simp [CoinConfig.updateMultipleTimes, h0]
    simp [hfind, h0, hpot0]
  · have hpos : 0 < pot c := by omega
    have hfind : Nat.find h = (pot c).toNat + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨updateMultipleTimes_none_pos c hpos, ?_⟩
      intro m hm
      obtain ⟨c', hc', _⟩ := updateMultipleTimes_some c hpos m (by omega)
      rw [hc']
      simp
    simp only [hfind, h0, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    omega

private lemma sum_countH (n : ℕ) :
    2 * (∑ c : CoinConfig n, (c.countH : ℤ)) = (2 : ℤ) ^ n * n := by
  let inv : CoinConfig n → CoinConfig n :=
    fun c i => if c i = Coin.H then Coin.T else Coin.H
  have hinv_invol : ∀ c : CoinConfig n, inv (inv c) = c := by
    intro c; ext i
    rcases coin_cases (c i) with h | h
    · have hne : Coin.T ≠ Coin.H := by decide
      simp [inv, h, hne]
    · have hne : Coin.T ≠ Coin.H := by decide
      simp [inv, h, hne]
  have hinv_sum : ∀ c : CoinConfig n, (c.countH : ℤ) + ((inv c).countH : ℤ) = n := by
    intro c
    simp only [countH_eq_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin n,
        ((if c i = Coin.H then 1 else 0 : ℕ) : ℤ) +
        ((if inv c i = Coin.H then 1 else 0 : ℕ) : ℤ) = 1 := by
      intro i
      rcases coin_cases (c i) with h | h
      · have hne : Coin.T ≠ Coin.H := by decide
        simp [inv, h, hne]
      · have hne : Coin.T ≠ Coin.H := by decide
        simp [inv, h, hne]
    calc ∑ i : Fin n, (((if c i = Coin.H then 1 else 0 : ℕ) : ℤ) +
            ((if inv c i = Coin.H then 1 else 0 : ℕ) : ℤ))
        = ∑ _i : Fin n, (1 : ℤ) := Finset.sum_congr rfl (fun i _ => h1 i)
      _ = n := by simp
  have hbij : ∑ c : CoinConfig n, ((inv c).countH : ℤ) = ∑ c : CoinConfig n, (c.countH : ℤ) := by
    refine Fintype.sum_equiv ⟨inv, inv, hinv_invol, hinv_invol⟩ _ _ (fun _ => rfl)
  calc 2 * (∑ c : CoinConfig n, (c.countH : ℤ))
      = (∑ c : CoinConfig n, (c.countH : ℤ)) + (∑ c : CoinConfig n, ((inv c).countH : ℤ)) := by
        rw [hbij]; ring
    _ = ∑ c : CoinConfig n, ((c.countH : ℤ) + ((inv c).countH : ℤ)) := by
        rw [← Finset.sum_add_distrib]
    _ = ∑ _c : CoinConfig n, (n : ℤ) := Finset.sum_congr rfl (fun c _ => hinv_sum c)
    _ = (2 : ℤ) ^ n * n := by
        simp [Fintype.card_pi, Fintype.card_fin]

private lemma sum_pot (n : ℕ) :
    4 * (∑ c : CoinConfig n, pot c) = (2 : ℤ) ^ n * n * (n + 1) := by
  induction n with
  | zero =>
    have h0 : ∀ c : CoinConfig 0, pot c = 0 := fun c => by simp [pot, wt, countH_eq_sum]
    simp [h0]
  | succ n ih =>
    let e : CoinConfig (n + 1) ≃ CoinConfig n × Coin :=
      { toFun := fun c => (fun i => c i.castSucc, c (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun c => by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro j; simp [Fin.snoc_castSucc]
        right_inv := fun p => by
          ext
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    have hsplit : ∑ c : CoinConfig (n + 1), pot c =
        ∑ c : CoinConfig n, (pot (Fin.snoc c Coin.H) + pot (Fin.snoc c Coin.T)) := by
      rw [Fintype.sum_equiv e _ (fun p => pot (Fin.snoc p.1 p.2))]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Fin.sum_univ_two]
      · intro c
        congr 1
        exact (e.left_inv c).symm
    have hrec : ∑ c : CoinConfig (n + 1), pot c =
        2 * (∑ c : CoinConfig n, pot c) + (2 * (n : ℤ) + 1) * (2 : ℤ) ^ n -
          2 * (∑ c : CoinConfig n, (c.countH : ℤ)) := by
      rw [hsplit]
      have hterm : ∀ c : CoinConfig n,
          pot (Fin.snoc c Coin.H) + pot (Fin.snoc c Coin.T) =
          2 * pot c + (2 * (n : ℤ) + 1) - 2 * (c.countH : ℤ) := by
        intro c
        rw [pot_snoc_H, pot_snoc_T]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Fintype.card_pi, Fintype.card_fin]
      ring
    have hcnt := sum_countH n
    have hstep : 4 * (∑ c : CoinConfig (n + 1), pot c) =
        2 * (4 * (∑ c : CoinConfig n, pot c)) + 4 * ((n : ℤ) + 1) * (2 : ℤ) ^ n := by
      linarith
    rw [hstep, ih]
    push_cast
    ring

private lemma sum_nonzero_countH (n : ℕ) :
    (∑ c : CoinConfig n, (if c.countH = 0 then (0 : ℤ) else 1)) = (2 : ℤ) ^ n - 1 := by
  let allT : CoinConfig n := fun _ => Coin.T
  have hiff : ∀ c : CoinConfig n, c.countH = 0 ↔ c = allT := by
    intro c
    constructor
    · intro h
      rw [countH_eq_sum, Finset.sum_eq_zero_iff] at h
      funext i
      have hi := h i (Finset.mem_univ i)
      rcases coin_cases (c i) with hc | hc
      · simp [hc] at hi
      · exact hc
    · rintro rfl
      rw [countH_eq_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hne : Coin.T ≠ Coin.H := by decide
      simp [allT, hne]
  have hrew : ∀ c : CoinConfig n,
      (if c.countH = 0 then (0 : ℤ) else 1) = 1 - (if c = allT then (1 : ℤ) else 0) := by
    intro c
    by_cases h : c = allT
    · have h0 : c.countH = 0 := (hiff c).mpr h
      rw [if_pos h0, if_pos h]
      norm_num
    · have h0 : c.countH ≠ 0 := mt (hiff c).mp h
      simp [h, h0]
  simp_rw [hrew, Finset.sum_sub_distrib]
  simp [Fintype.card_pi, Fintype.card_fin]

/--
The Bank of Bath issues coins with an $H$ on one side and a $T$ on the other. Harry has $n$ of these coins arranged in a line from left to right. He repeatedly performs the following operation: If there are exactly $k > 0$ coins showing $H$, then he turns over the $k^{th}$ coin from the left; otherwise, all coins show $T$ and he stops. For example, if $n = 3$ the process starting with the configuration $THT$ would be $THT \rightarrow HHT \rightarrow HTT \rightarrow TTT$, which stops after three operations. (a) Show that, for each initial configuration, Harry stops after a finite number of operations. (b) For each initial configuration $C$, let $L(C)$ be the number of operations before Harry stops. For example, $L(THT) = 3$ and $L(TTT) = 0$. Determine the average value of $L(C)$ over all $2^n$ possible initial configurations $C$.
-/
theorem imo_2019_p5_1 {n : ℕ} (hn : n > 0) : ∀ (c : CoinConfig n), ∃ N : ℕ, c.updateMultipleTimes N = .none := by
  intro c
  exact exists_none c

theorem imo_2019_p5_2 {n : ℕ} (hn : n > 0) : imo_2019_p5_2_solution n =
    ∑ c : CoinConfig n, (Nat.find (imo_2019_p5_1 hn c) : ℚ) / (Fintype.card (CoinConfig n)) := by
  have hcard : (Fintype.card (CoinConfig n) : ℚ) = (2 : ℚ) ^ n := by
    simp [Fintype.card_pi, Fintype.card_fin]
  have h2ne : (2 : ℚ) ^ n ≠ 0 := by positivity
  rw [← Finset.sum_div, hcard]
  have hsum_z : (∑ c : CoinConfig n, (Nat.find (imo_2019_p5_1 hn c) : ℤ)) =
      (∑ c : CoinConfig n, pot c) + ((2 : ℤ) ^ n - 1) := by
    calc (∑ c : CoinConfig n, (Nat.find (imo_2019_p5_1 hn c) : ℤ))
        = ∑ c : CoinConfig n, (pot c + (if c.countH = 0 then (0 : ℤ) else 1)) := by
          refine Finset.sum_congr rfl (fun c _ => find_eq_pot c (imo_2019_p5_1 hn c))
      _ = (∑ c : CoinConfig n, pot c) + ∑ c : CoinConfig n, (if c.countH = 0 then (0 : ℤ) else 1) := by
          rw [Finset.sum_add_distrib]
      _ = (∑ c : CoinConfig n, pot c) + ((2 : ℤ) ^ n - 1) := by
          rw [sum_nonzero_countH]
  have hsum_q : (∑ c : CoinConfig n, (Nat.find (imo_2019_p5_1 hn c) : ℚ)) =
      (2 : ℚ) ^ n * (n : ℚ) * ((n : ℚ) + 1) / 4 + ((2 : ℚ) ^ n - 1) := by
    have hpot_q : 4 * (∑ c : CoinConfig n, (pot c : ℚ)) = (2 : ℚ) ^ n * (n : ℚ) * ((n : ℚ) + 1) := by
      exact_mod_cast sum_pot n
    have hz_q : (∑ c : CoinConfig n, (Nat.find (imo_2019_p5_1 hn c) : ℚ)) =
        (∑ c : CoinConfig n, (pot c : ℚ)) + ((2 : ℚ) ^ n - 1) := by
      exact_mod_cast hsum_z
    linarith
  rw [hsum_q]
  simp only [imo_2019_p5_2_solution]
  field_simp [h2ne]
  ring
