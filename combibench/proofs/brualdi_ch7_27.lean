import Mathlib

abbrev S (n : ℕ) : Finset ℕ :=
  {m < 10^n | (Nat.digits 10 m).length = n ∧
  (∀ i : Fin (Nat.digits 10 m).length, Odd ((Nat.digits 10 m).get i)) ∧
  Even ((Nat.digits 10 m).count 1) ∧ Even ((Nat.digits 10 m).count 3) ∧
  ((Nat.digits 10 m).count 1) ≠ 0 ∧ ((Nat.digits 10 m).count 3) ≠ 0}

abbrev brualdi_ch7_27_solution : ℕ → ℕ :=
  fun n => (5 ^ n + 6 * 3 ^ n + 1 - 4 * 4 ^ n - 4 * 2 ^ n) / 4

namespace BC727

def oddDigit (a : Fin 5) : ℕ := 2 * a.val + 1

def enc (n : ℕ) (f : Fin n → Fin 5) : ℕ :=
  Nat.ofDigits 10 (List.ofFn fun i => oddDigit (f i))

def cnt (n : ℕ) (j : Fin 5) (f : Fin n → Fin 5) : ℕ :=
  (Finset.univ.filter fun i => f i = j).card

def I0 {n : ℕ} (f : Fin n → Fin 5) : ℤ := ∏ i, if f i = 0 then 0 else 1
def I1 {n : ℕ} (f : Fin n → Fin 5) : ℤ := ∏ i, if f i = 1 then 0 else 1
def P0 {n : ℕ} (f : Fin n → Fin 5) : ℤ := ∏ i, if f i = 0 then -1 else 1
def P1 {n : ℕ} (f : Fin n → Fin 5) : ℤ := ∏ i, if f i = 1 then -1 else 1

lemma oddDigit_inj : Function.Injective oddDigit := by
  intro a b h
  simp only [oddDigit] at h
  exact Fin.ext (by omega)

lemma count_ofFn_eq_card_filter {n : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin n → α) (x : α) :
    (List.ofFn f).count x = (Finset.univ.filter (fun i => f i = x)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ,
      ← Finset.card_filter, ih]
    by_cases h : f 0 = x
    · simp [h, Nat.add_comm]
    · simp [h]

lemma count_ofFn_oddDigit (n : ℕ) (f : Fin n → Fin 5) (j : Fin 5) :
    (List.ofFn fun i => oddDigit (f i)).count (oddDigit j) = cnt n j f := by
  rw [count_ofFn_eq_card_filter]
  simp only [cnt, oddDigit_inj.eq_iff]

lemma ofDigits_lt_pow (l : List ℕ) (hl : ∀ x ∈ l, x < 10) :
    Nat.ofDigits 10 l < 10 ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    have ha : a < 10 := hl a (List.mem_cons_self ..)
    have ht : Nat.ofDigits 10 t < 10 ^ t.length :=
      ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    omega

lemma digits_enc (n : ℕ) (f : Fin n → Fin 5) :
    Nat.digits 10 (enc n f) = List.ofFn (fun i => oddDigit (f i)) := by
  apply Nat.digits_ofDigits 10 (by norm_num)
  · simp only [List.mem_ofFn, oddDigit]
    rintro _ ⟨i, rfl⟩
    omega
  · intro hne
    have hmem := List.getLast_mem hne
    rw [List.mem_ofFn] at hmem
    rcases hmem with ⟨i, hi⟩
    rw [← hi]
    simp [oddDigit]

lemma enc_lt (n : ℕ) (f : Fin n → Fin 5) : enc n f < 10 ^ n := by
  have h := ofDigits_lt_pow (List.ofFn fun i => oddDigit (f i)) (by
    simp only [List.mem_ofFn, oddDigit]
    rintro _ ⟨i, rfl⟩
    omega)
  rw [List.length_ofFn] at h
  exact h

lemma enc_inj (n : ℕ) : Function.Injective (enc n) := by
  intro f g h
  have hd : Nat.digits 10 (enc n f) = Nat.digits 10 (enc n g) := congrArg (Nat.digits 10) h
  rw [digits_enc, digits_enc] at hd
  funext i
  have hi := congrArg (fun l => l[i.val]?) hd
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
  exact oddDigit_inj hi

lemma card_S_eq_filter (n : ℕ) :
    (S n).card = (Finset.univ.filter fun f : Fin n → Fin 5 =>
      Even (cnt n 0 f) ∧ Even (cnt n 1 f) ∧
      cnt n 0 f ≠ 0 ∧ cnt n 1 f ≠ 0).card := by
  symm
  refine Finset.card_bij (fun f _ => enc n f) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases hf with ⟨h0, h1, h0z, h1z⟩
    simp only [S, Finset.mem_filter, Finset.mem_Iio]
    refine ⟨enc_lt n f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [digits_enc, List.length_ofFn]
    · intro i
      have hmem : (Nat.digits 10 (enc n f)).get i ∈ List.ofFn (fun i => oddDigit (f i)) := by
        rw [← digits_enc]
        exact List.get_mem ..
      rw [List.mem_ofFn] at hmem
      rcases hmem with ⟨j, hj⟩
      rw [← hj]
      exact ⟨(f j).val, by simp [oddDigit]⟩
    · rw [digits_enc]
      change Even ((List.ofFn fun i => oddDigit (f i)).count (oddDigit 0))
      rw [count_ofFn_oddDigit]; exact h0
    · rw [digits_enc]
      change Even ((List.ofFn fun i => oddDigit (f i)).count (oddDigit 1))
      rw [count_ofFn_oddDigit]; exact h1
    · rw [digits_enc]
      change (List.ofFn fun i => oddDigit (f i)).count (oddDigit 0) ≠ 0
      rw [count_ofFn_oddDigit]; exact h0z
    · rw [digits_enc]
      change (List.ofFn fun i => oddDigit (f i)).count (oddDigit 1) ≠ 0
      rw [count_ofFn_oddDigit]; exact h1z
  · intro f _ g _ h
    exact enc_inj n h
  · intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_Iio] at hm
    rcases hm with ⟨_, hlen, hodd, he1, he3, hn1, hn3⟩
    let f : Fin n → Fin 5 := fun i =>
      ⟨(Nat.digits 10 m).get (i.cast hlen.symm) / 2, by
        have hlt : (Nat.digits 10 m).get (i.cast hlen.symm) < 10 :=
          Nat.digits_lt_base (by norm_num) (List.get_mem ..)
        omega⟩
    have hl : List.ofFn (fun i => oddDigit (f i)) = Nat.digits 10 m := by
      apply List.ext_getElem
      · rw [List.length_ofFn, hlen]
      · intro k hk1 hk2
        have ho := hodd ⟨k, hk2⟩
        rcases ho with ⟨r, hr⟩
        simp only [List.getElem_ofFn, oddDigit, f, List.get_eq_getElem, Fin.coe_cast] at hr ⊢
        omega
    have henc : enc n f = m := by
      rw [enc, hl, Nat.ofDigits_digits]
    have hc0 : cnt n 0 f = (Nat.digits 10 m).count 1 := by
      rw [← count_ofFn_oddDigit n f 0, hl]; rfl
    have hc1 : cnt n 1 f = (Nat.digits 10 m).count 3 := by
      rw [← count_ofFn_oddDigit n f 1, hl]; rfl
    refine ⟨f, ?_, henc⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc0, hc1]
    exact ⟨he1, he3, hn1, hn3⟩

lemma sum_prod_weight_eq (n : ℕ) (w : Fin 5 → ℤ) (c : ℤ)
    (hc : w 0 + w 1 + w 2 + w 3 + w 4 = c) :
    ∑ f : Fin n → Fin 5, ∏ i : Fin n, w (f i) = c ^ n := by
  rw [← Fintype.prod_sum]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_five, hc]

lemma prod_zero_one (n : ℕ) (j : Fin 5) (f : Fin n → Fin 5) :
    (∏ i : Fin n, if f i = j then (0 : ℤ) else 1) = if cnt n j f = 0 then 1 else 0 := by
  by_cases hc : cnt n j f = 0
  · rw [if_pos hc]
    apply Finset.prod_eq_one
    intro i _
    have hne : f i ≠ j := by
      intro hij
      have hpos : 0 < cnt n j f := Finset.card_pos.mpr ⟨i, by simp [hij]⟩
      omega
    rw [if_neg hne]
  · rw [if_neg hc]
    have hpos : 0 < cnt n j f := Nat.pos_of_ne_zero hc
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)

lemma prod_neg_one (n : ℕ) (j : Fin 5) (f : Fin n → Fin 5) :
    (∏ i : Fin n, if f i = j then (-1 : ℤ) else 1) = (-1 : ℤ) ^ cnt n j f := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

lemma even_nz_indicator (k : ℕ) :
    (1 : ℤ) + (-1 : ℤ) ^ k - 2 * (if k = 0 then (1 : ℤ) else 0) =
      if Even k ∧ k ≠ 0 then 2 else 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases he : Even k
    · rcases he with ⟨m, rfl⟩
      have hm : m ≠ 0 := by omega
      simp [hm, ← two_mul, pow_mul]
    · have ho : Odd k := Nat.not_even_iff_odd.mp he
      rcases ho with ⟨m, rfl⟩
      simp [he, pow_add, pow_mul]

lemma poly_exp (a b c d : ℤ) :
    (1 + a - 2 * b) * (1 + c - 2 * d) =
      1 + a + c + a * c - 2 * b - 2 * d - 2 * (b * c) - 2 * (a * d) + 4 * (b * d) := by
  ring

lemma card_target (n : ℕ) :
    (Finset.univ.filter fun f : Fin n → Fin 5 =>
      Even (cnt n 0 f) ∧ Even (cnt n 1 f) ∧
      cnt n 0 f ≠ 0 ∧ cnt n 1 f ≠ 0).card * 4 =
      5 ^ n + 6 * 3 ^ n + 1 - 4 * 4 ^ n - 4 * 2 ^ n := by
  set k := (Finset.univ.filter fun f : Fin n → Fin 5 =>
    Even (cnt n 0 f) ∧ Even (cnt n 1 f) ∧ cnt n 0 f ≠ 0 ∧ cnt n 1 f ≠ 0).card
  have hind : ∀ f : Fin n → Fin 5,
      (1 + P0 f - 2 * I0 f) * (1 + P1 f - 2 * I1 f) =
        if Even (cnt n 0 f) ∧ Even (cnt n 1 f) ∧ cnt n 0 f ≠ 0 ∧ cnt n 1 f ≠ 0
        then (4 : ℤ) else 0 := by
    intro f
    have h0 : 1 + P0 f - 2 * I0 f = if Even (cnt n 0 f) ∧ cnt n 0 f ≠ 0 then 2 else 0 := by
      simp only [P0, I0, prod_neg_one, prod_zero_one]
      exact even_nz_indicator (cnt n 0 f)
    have h1 : 1 + P1 f - 2 * I1 f = if Even (cnt n 1 f) ∧ cnt n 1 f ≠ 0 then 2 else 0 := by
      simp only [P1, I1, prod_neg_one, prod_zero_one]
      exact even_nz_indicator (cnt n 1 f)
    rw [h0, h1]
    split_ifs <;> simp_all
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have hP01 : ∀ f : Fin n → Fin 5,
      P0 f * P1 f = ∏ i, if f i = 0 ∨ f i = 1 then (-1 : ℤ) else 1 := by
    intro f
    rw [P0, P1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases ha : f i = 0
    · have hb : f i ≠ 1 := ha ▸ h01
      simp [ha, hb]
    · by_cases hb : f i = 1 <;> simp [ha, hb]
  have hI0P1 : ∀ f : Fin n → Fin 5,
      I0 f * P1 f = ∏ i, if f i = 0 then (0 : ℤ) else if f i = 1 then -1 else 1 := by
    intro f
    rw [I0, P1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases ha : f i = 0
    · simp [ha]
    · by_cases hb : f i = 1 <;> simp [ha, hb]
  have hP0I1 : ∀ f : Fin n → Fin 5,
      P0 f * I1 f = ∏ i, if f i = 1 then (0 : ℤ) else if f i = 0 then -1 else 1 := by
    intro f
    rw [P0, I1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hb : f i = 1
    · simp [hb]
    · by_cases ha : f i = 0 <;> simp [ha, hb]
  have hI0I1 : ∀ f : Fin n → Fin 5,
      I0 f * I1 f = ∏ i, if f i = 0 ∨ f i = 1 then (0 : ℤ) else 1 := by
    intro f
    rw [I0, I1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases ha : f i = 0
    · simp [ha]
    · by_cases hb : f i = 1 <;> simp [ha, hb]
  have hsum_lhs :
      ∑ f : Fin n → Fin 5, (1 + P0 f - 2 * I0 f) * (1 + P1 f - 2 * I1 f) = (k : ℤ) * 4 := by
    rw [Finset.sum_congr rfl fun f _ => hind f, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul]
  have hsum_rhs :
      ∑ f : Fin n → Fin 5, (1 + P0 f - 2 * I0 f) * (1 + P1 f - 2 * I1 f) =
        (5 : ℤ) ^ n + 6 * 3 ^ n + 1 - 4 * 4 ^ n - 4 * 2 ^ n := by
    rw [Finset.sum_congr rfl fun f _ => poly_exp (P0 f) (I0 f) (P1 f) (I1 f)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have s1 : (∑ _f : Fin n → Fin 5, (1 : ℤ)) = 5 ^ n := by
      have := sum_prod_weight_eq n (fun _ => (1 : ℤ)) 5 (by decide)
      simp only [Finset.prod_const_one] at this
      exact this
    have sP0 : (∑ f : Fin n → Fin 5, P0 f) = 3 ^ n :=
      sum_prod_weight_eq n (fun a => if a = 0 then (-1 : ℤ) else 1) 3 (by decide)
    have sP1 : (∑ f : Fin n → Fin 5, P1 f) = 3 ^ n :=
      sum_prod_weight_eq n (fun a => if a = 1 then (-1 : ℤ) else 1) 3 (by decide)
    have sP01 : (∑ f : Fin n → Fin 5, P0 f * P1 f) = 1 := by
      rw [Finset.sum_congr rfl fun f _ => hP01 f]
      have := sum_prod_weight_eq n (fun a => if a = 0 ∨ a = 1 then (-1 : ℤ) else 1) 1 (by decide)
      rwa [one_pow] at this
    have sI0 : (∑ f : Fin n → Fin 5, I0 f) = 4 ^ n :=
      sum_prod_weight_eq n (fun a => if a = 0 then (0 : ℤ) else 1) 4 (by decide)
    have sI1 : (∑ f : Fin n → Fin 5, I1 f) = 4 ^ n :=
      sum_prod_weight_eq n (fun a => if a = 1 then (0 : ℤ) else 1) 4 (by decide)
    have sI0P1 : (∑ f : Fin n → Fin 5, I0 f * P1 f) = 2 ^ n := by
      rw [Finset.sum_congr rfl fun f _ => hI0P1 f]
      exact sum_prod_weight_eq n (fun a => if a = 0 then (0 : ℤ) else if a = 1 then -1 else 1) 2
        (by decide)
    have sP0I1 : (∑ f : Fin n → Fin 5, P0 f * I1 f) = 2 ^ n := by
      rw [Finset.sum_congr rfl fun f _ => hP0I1 f]
      exact sum_prod_weight_eq n (fun a => if a = 1 then (0 : ℤ) else if a = 0 then -1 else 1) 2
        (by decide)
    have sI0I1 : (∑ f : Fin n → Fin 5, I0 f * I1 f) = 3 ^ n := by
      rw [Finset.sum_congr rfl fun f _ => hI0I1 f]
      exact sum_prod_weight_eq n (fun a => if a = 0 ∨ a = 1 then (0 : ℤ) else 1) 3 (by decide)
    rw [s1, sP0, sP1, sP01, sI0, sI1, sI0P1, sP0I1, sI0I1]
    ring
  have hZ : (k : ℤ) * 4 = (5 : ℤ) ^ n + 6 * 3 ^ n + 1 - 4 * 4 ^ n - 4 * 2 ^ n := by
    rw [← hsum_lhs, hsum_rhs]
  have hnat : k * 4 + (4 * 4 ^ n + 4 * 2 ^ n) = 5 ^ n + 6 * 3 ^ n + 1 := by
    have h2 : ((k * 4 + (4 * 4 ^ n + 4 * 2 ^ n) : ℕ) : ℤ) =
        ((5 ^ n + 6 * 3 ^ n + 1 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast h2
  omega

end BC727

/--
Determine the number of n-digit numbers with all digits odd, such that 1 and 3 each occur a nonzero, even number of times.
-/
theorem brualdi_ch7_27 (n : ℕ) : (S n).card = brualdi_ch7_27_solution n := by
  rw [BC727.card_S_eq_filter, brualdi_ch7_27_solution]
  have h := BC727.card_target n
  omega
