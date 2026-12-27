import Mathlib

open Equiv Fintype Finset

def IsBeautiful {n} (e : Perm (Fin (n + 1))) : Prop :=
  ∀ ⦃a b⦄, a < b → ∀ ⦃c⦄, b < c → ∀ ⦃d⦄, c < d → a.val + d.val = b.val + c.val →
    -- a bc d
    e a < e b ∧ e b < e d ∧ e a < e c ∧ e c < e d ∨
    -- d bc a
    e d < e b ∧ e b < e a ∧ e d < e c ∧ e c < e a ∨
    -- b ad c
    e b < e a ∧ e a < e c ∧ e b < e d ∧ e d < e c ∨
    -- c ad b
    e c < e a ∧ e a < e b ∧ e c < e d ∧ e d < e b ∨
    -- ad bc
    e a < e b ∧ e a < e c ∧ e d < e b ∧ e d < e c ∨
    -- bc ad
    e b < e a ∧ e c < e a ∧ e b < e d ∧ e c < e d

instance {n} : DecidablePred (IsBeautiful (n := n)) := by unfold IsBeautiful; infer_instance

def M (n : ℕ) : ℕ := #{e : Perm (Fin (n + 1)) | IsBeautiful e} / (n + 1)

def N (n : ℕ) : ℕ := #{xy ∈ .Icc 1 n ×ˢ .Icc 1 n | xy.1 + xy.2 ≤ n ∧ xy.1.gcd xy.2 = 1}

section Helpers

-- 1. NonCrossing predicate, rotation invariance, and M n = (B n).card

private def NonCrossing {α : Type*} [LT α] (a b c d : α) : Prop :=
  (a < b ∧ b < d ∧ a < c ∧ c < d) ∨
  (d < b ∧ b < a ∧ d < c ∧ c < a) ∨
  (b < a ∧ a < c ∧ b < d ∧ d < c) ∨
  (c < a ∧ a < b ∧ c < d ∧ d < b) ∨
  (a < b ∧ a < c ∧ d < b ∧ d < c) ∨
  (b < a ∧ c < a ∧ b < d ∧ c < d)

private lemma isBeautiful_iff_nonCrossing {n : ℕ} (e : Perm (Fin (n + 1))) :
    IsBeautiful e ↔
      ∀ ⦃a b c d : Fin (n + 1)⦄, a < b → b < c → c < d → a.val + d.val = b.val + c.val →
        NonCrossing (e a) (e b) (e c) (e d) := by
  constructor
  · intro h a b c d hab hbc hcd hsum; exact h hab hbc hcd hsum
  · intro h a b hab c hbc d hcd hsum; exact h hab hbc hcd hsum

private def rotOne (n : ℕ) : Perm (Fin (n + 1)) where
  toFun i := ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  invFun i := ⟨(i.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  left_inv i := by
    ext
    change ((i.val + 1) % (n + 1) + n) % (n + 1) = i.val
    rw [Nat.mod_add_mod, show i.val + 1 + n = i.val + (n + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    change ((i.val + n) % (n + 1) + 1) % (n + 1) = i.val
    rw [Nat.mod_add_mod, show i.val + n + 1 = i.val + (n + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma rotOne_val {n : ℕ} (i : Fin (n + 1)) :
    (rotOne n i).val = if i.val = n then 0 else i.val + 1 := by
  change (i.val + 1) % (n + 1) = _
  have hi := i.isLt
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma nonCrossing_rotOne {n : ℕ} {a b c d : Fin (n + 1)}
    (h : NonCrossing a b c d) :
    NonCrossing (rotOne n a) (rotOne n b) (rotOne n c) (rotOne n d) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  simp only [NonCrossing, Fin.lt_def, rotOne_val] at h ⊢
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · by_cases hdn : d.val = n
    · right; right; right; right; left; split_ifs <;> omega
    · left; split_ifs <;> omega
  · by_cases han : a.val = n
    · right; right; right; right; left; split_ifs <;> omega
    · right; left; split_ifs <;> omega
  · by_cases hcn : c.val = n
    · right; right; right; right; right; split_ifs <;> omega
    · right; right; left; split_ifs <;> omega
  · by_cases hbn : b.val = n
    · right; right; right; right; right; split_ifs <;> omega
    · right; right; right; left; split_ifs <;> omega
  · by_cases hbn : b.val = n
    · by_cases hcn : c.val = n
      · right; right; right; right; right; split_ifs <;> omega
      · right; right; left; split_ifs <;> omega
    · by_cases hcn : c.val = n
      · right; right; right; left; split_ifs <;> omega
      · right; right; right; right; left; split_ifs <;> omega
  · by_cases han : a.val = n
    · by_cases hdn : d.val = n
      · right; right; right; right; left; split_ifs <;> omega
      · left; split_ifs <;> omega
    · by_cases hdn : d.val = n
      · right; left; split_ifs <;> omega
      · right; right; right; right; right; split_ifs <;> omega

private lemma isBeautiful_trans_rotOne {n : ℕ} {e : Perm (Fin (n + 1))} (he : IsBeautiful e) :
    IsBeautiful (e.trans (rotOne n)) := by
  rw [isBeautiful_iff_nonCrossing] at he ⊢
  intro a b c d hab hbc hcd hsum
  exact nonCrossing_rotOne (he hab hbc hcd hsum)

private def rotPow (n r : ℕ) : Perm (Fin (n + 1)) := (rotOne n) ^ r

private lemma rotPow_succ_eq (n r : ℕ) : rotPow n (r + 1) = (rotPow n r).trans (rotOne n) := by
  ext x
  simp only [rotPow, pow_succ', Perm.mul_apply, Equiv.trans_apply]

private lemma isBeautiful_trans_rotPow {n : ℕ} {e : Perm (Fin (n + 1))} (he : IsBeautiful e)
    (r : ℕ) : IsBeautiful (e.trans (rotPow n r)) := by
  induction r with
  | zero => simpa [rotPow] using he
  | succ r ih =>
    rw [rotPow_succ_eq, ← Equiv.trans_assoc]
    exact isBeautiful_trans_rotOne ih

private lemma rotPow_apply_val (n r : ℕ) (x : Fin (n + 1)) :
    (rotPow n r x).val = (x.val + r) % (n + 1) := by
  induction r with
  | zero => simp [rotPow, Nat.mod_eq_of_lt x.isLt]
  | succ r ih =>
    rw [rotPow_succ_eq, Equiv.trans_apply]
    change ((rotPow n r x).val + 1) % (n + 1) = (x.val + (r + 1)) % (n + 1)
    rw [ih, Nat.mod_add_mod, add_assoc]

private lemma rotPow_add (n r s : ℕ) : (rotPow n r).trans (rotPow n s) = rotPow n (r + s) := by
  ext x
  simp only [Equiv.trans_apply, rotPow_apply_val]
  rw [Nat.mod_add_mod, add_assoc]

private lemma rotPow_self (n : ℕ) : rotPow n (n + 1) = 1 := by
  ext x
  simp [rotPow_apply_val, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

private def B (n : ℕ) : Finset (Perm (Fin (n + 1))) :=
  Finset.univ.filter (fun e => IsBeautiful e ∧ e 0 = 0)

private lemma card_beautiful_eq_mul_B (n : ℕ) :
    #{e : Perm (Fin (n + 1)) | IsBeautiful e} = (n + 1) * (B n).card := by
  let S := Finset.univ.filter (fun e : Perm (Fin (n + 1)) => IsBeautiful e)
  change S.card = (n + 1) * (B n).card
  have hcard : S.card = (Finset.univ ×ˢ B n : Finset (Fin (n + 1) × Perm (Fin (n + 1)))).card := by
    refine Finset.card_bij (fun e _ => (e 0, e.trans (rotPow n (n + 1 - (e 0).val)))) ?_ ?_ ?_
    · intro e he
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [Finset.mem_product, Finset.mem_univ, true_and, B, Finset.mem_filter]
      refine ⟨isBeautiful_trans_rotPow he _, ?_⟩
      ext
      simp only [Equiv.trans_apply, rotPow_apply_val]
      have hlt := (e 0).isLt
      rw [show (e 0).val + (n + 1 - (e 0).val) = n + 1 by omega, Nat.mod_self]
      rfl
    · intro e₁ _ e₂ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h0, ht⟩
      have := congr_arg (fun σ : Perm (Fin (n + 1)) => σ.trans (rotPow n (e₁ 0).val)) ht
      dsimp only at this
      rw [h0] at this
      simp only [Equiv.trans_assoc, rotPow_add] at this
      have hsum : n + 1 - (e₂ 0).val + (e₂ 0).val = n + 1 := by
        have := (e₂ 0).isLt; omega
      rw [hsum, rotPow_self] at this
      simpa [h0] using this
    · rintro ⟨r, f⟩ hf
      simp only [Finset.mem_product, Finset.mem_univ, true_and, B, Finset.mem_filter] at hf
      refine ⟨f.trans (rotPow n r.val), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact isBeautiful_trans_rotPow hf.1 r.val
      · have hr0 : (f.trans (rotPow n r.val)) 0 = r := by
          ext
          simp only [Equiv.trans_apply, hf.2, rotPow_apply_val]
          change (0 + r.val) % (n + 1) = r.val
          rw [zero_add, Nat.mod_eq_of_lt r.isLt]
        ext
        · exact congr_arg Fin.val hr0
        · simp only [hr0, Equiv.trans_assoc, rotPow_add]
          have hsum : r.val + (n + 1 - r.val) = n + 1 := by
            have := r.isLt; omega
          rw [hsum, rotPow_self]
          rfl
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma M_eq_card_B (n : ℕ) : M n = (B n).card := by
  unfold M
  rw [card_beautiful_eq_mul_B, Nat.mul_div_right _ (Nat.succ_pos n)]

-- 2. Recurrence for N n

private lemma N_three : N 3 = 3 := by decide

private lemma N_succ (n : ℕ) (hn : 1 ≤ n) : N (n + 1) = N n + Nat.totient (n + 1) := by
  let S := fun m => (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun xy : ℕ × ℕ => xy.1 + xy.2 ≤ m ∧ xy.1.gcd xy.2 = 1)
  change (S (n + 1)).card = (S n).card + Nat.totient (n + 1)
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := S (n + 1))
    (p := fun xy : ℕ × ℕ => xy.1 + xy.2 ≤ n)
  have hleft : (S (n + 1)).filter (fun xy => xy.1 + xy.2 ≤ n) = S n := by
    ext ⟨x, y⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor <;> intro h <;> omega
  have hright : ((S (n + 1)).filter (fun xy => ¬ xy.1 + xy.2 ≤ n)).card = Nat.totient (n + 1) := by
    rw [Nat.totient]
    refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at h ⊢
      refine ⟨by omega, ?_⟩
      have hy : y = n + 1 - x := by omega
      rw [hy] at h
      have hcop : Nat.Coprime x (n + 1 - x) := h.1.2.2
      have hadd : n + 1 = x + (n + 1 - x) := by omega
      rw [hadd]
      exact Nat.coprime_self_add_left.mpr hcop.symm
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h₁ h₂
      dsimp only at heq
      ext <;> omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      have hx_pos : 1 ≤ x := by
        by_contra h0
        have hx0 : x = 0 := by omega
        rw [hx0, Nat.coprime_zero_right] at hx
        omega
      refine ⟨(x, n + 1 - x), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨hx_pos, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩, by omega⟩
      have hadd : n + 1 = x + (n + 1 - x) := by omega
      have h2 := hx.2
      rw [hadd] at h2
      exact (Nat.coprime_self_add_left.mp h2).symm
  rw [hleft, hright] at hsplit
  exact hsplit.symm

-- 3. Lower bound: N n + 1 ≤ (B n).card via lexicographic rational keys

private noncomputable def rankPerm {m : ℕ} {α : Type*} [LinearOrder α] (f : Fin m → α)
    (hf : Function.Injective f) : Perm (Fin m) :=
  Equiv.ofBijective
    (fun a => ⟨(Finset.univ.filter (fun x : Fin m => f x < f a)).card, by
      have hsub : Finset.univ.filter (fun x : Fin m => f x < f a) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro h
        have ha : a ∈ Finset.univ.filter (fun x : Fin m => f x < f a) := by
          rw [h]; exact Finset.mem_univ a
        simp at ha
      simpa using Finset.card_lt_card hsub⟩)
    (Finite.injective_iff_bijective.mp <| by
      intro a b hab
      have hcard : (Finset.univ.filter (fun x : Fin m => f x < f a)).card =
          (Finset.univ.filter (fun x : Fin m => f x < f b)).card := congr_arg Fin.val hab
      rcases lt_trichotomy (f a) (f b) with hlt | heq | hgt
      · exfalso
        have hss : Finset.univ.filter (fun x : Fin m => f x < f a) ⊂
            Finset.univ.filter (fun x : Fin m => f x < f b) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨a, by simp [hlt], by simp⟩
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.trans hlt
        exact (Finset.card_lt_card hss).ne hcard
      · exact hf heq
      · exfalso
        have hss : Finset.univ.filter (fun x : Fin m => f x < f b) ⊂
            Finset.univ.filter (fun x : Fin m => f x < f a) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨b, by simp [hgt], by simp⟩
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.trans hgt
        exact (Finset.card_lt_card hss).ne hcard.symm)

private lemma rankPerm_lt_iff {m : ℕ} {α : Type*} [LinearOrder α] {f : Fin m → α}
    (hf : Function.Injective f) (a b : Fin m) :
    rankPerm f hf a < rankPerm f hf b ↔ f a < f b := by
  constructor
  · intro hlt
    rcases lt_trichotomy (f a) (f b) with h | h | h
    · exact h
    · exfalso; rw [hf h] at hlt; exact lt_irrefl _ hlt
    · exfalso
      have hss : Finset.univ.filter (fun x : Fin m => f x < f b) ⊂
          Finset.univ.filter (fun x : Fin m => f x < f a) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨b, by simp [h], by simp⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.trans h
      have h1 : rankPerm f hf b < rankPerm f hf a := Finset.card_lt_card hss
      exact lt_asymm hlt h1
  · intro hlt
    have hss : Finset.univ.filter (fun x : Fin m => f x < f a) ⊂
        Finset.univ.filter (fun x : Fin m => f x < f b) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨a, by simp [hlt], by simp⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.trans hlt
    exact Finset.card_lt_card hss

private def ratKey (n : ℕ) (r : ℚ) (a : Fin (n + 1)) : ℚ ×ₗ ℕ :=
  toLex (Int.fract ((a.val : ℚ) * r), a.val)

private lemma ratKey_injective (n : ℕ) (r : ℚ) : Function.Injective (ratKey n r) := by
  intro a b h
  have h2 := congr_arg (fun p : ℚ ×ₗ ℕ => (ofLex p).2) h
  exact Fin.ext h2

private noncomputable def ratPerm (n : ℕ) (r : ℚ) : Perm (Fin (n + 1)) :=
  rankPerm (ratKey n r) (ratKey_injective n r)

private lemma ratPerm_zero (n : ℕ) (r : ℚ) : ratPerm n r 0 = 0 := by
  ext
  change (Finset.univ.filter (fun x : Fin (n + 1) => ratKey n r x < ratKey n r 0)).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  rw [not_lt]
  have h0 : ratKey n r 0 = toLex (0, 0) := by
    simp [ratKey]
  rw [h0]
  have hf : 0 ≤ Int.fract ((x.val : ℚ) * r) := Int.fract_nonneg _
  rcases eq_or_lt_of_le hf with heq | hlt
  · rw [Prod.Lex.le_iff]
    right
    exact ⟨by simpa [ratKey] using heq, Nat.zero_le _⟩
  · exact le_of_lt (Prod.Lex.lt_iff.mpr (Or.inl hlt))

private lemma ratPerm_isBeautiful (n : ℕ) (r : ℚ) : IsBeautiful (ratPerm n r) := by
  rw [isBeautiful_iff_nonCrossing]
  intro a b c d hab hbc hcd hsum
  have hlt_iff : ∀ x y : Fin (n + 1), ratPerm n r x < ratPerm n r y ↔ ratKey n r x < ratKey n r y :=
    fun x y => rankPerm_lt_iff (ratKey_injective n r) x y
  set ua := Int.fract ((a.val : ℚ) * r)
  set ub := Int.fract ((b.val : ℚ) * r)
  set uc := Int.fract ((c.val : ℚ) * r)
  set ud := Int.fract ((d.val : ℚ) * r)
  have hua0 : 0 ≤ ua := Int.fract_nonneg _
  have hub0 : 0 ≤ ub := Int.fract_nonneg _
  have huc0 : 0 ≤ uc := Int.fract_nonneg _
  have hud0 : 0 ≤ ud := Int.fract_nonneg _
  have hua1 : ua < 1 := Int.fract_lt_one _
  have hub1 : ub < 1 := Int.fract_lt_one _
  have huc1 : uc < 1 := Int.fract_lt_one _
  have hud1 : ud < 1 := Int.fract_lt_one _
  have hdiff_int : ∃ k : ℤ, ua + ud - (ub + uc) = k := by
    refine ⟨⌊(b.val : ℚ) * r⌋ + ⌊(c.val : ℚ) * r⌋ - ⌊(a.val : ℚ) * r⌋ - ⌊(d.val : ℚ) * r⌋, ?_⟩
    have hq : ((a.val : ℚ) + (d.val : ℚ)) = (b.val : ℚ) + (c.val : ℚ) := by exact_mod_cast hsum
    simp only [ua, ub, uc, ud, Int.fract]
    push_cast
    linear_combination hq * r
  rcases hdiff_int with ⟨k, hk⟩
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
    have hk_gt : (-2 : ℚ) < (k : ℚ) := by linarith
    have hk_lt : (k : ℚ) < (2 : ℚ) := by linarith
    have h1 : (-2 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < (2 : ℤ) := by exact_mod_cast hk_lt
    omega
  have mk_lt : ∀ {x y : Fin (n + 1)},
      Int.fract ((x.val : ℚ) * r) < Int.fract ((y.val : ℚ) * r) →
      ratPerm n r x < ratPerm n r y := fun h =>
    (hlt_iff _ _).mpr (Prod.Lex.lt_iff.mpr (Or.inl h))
  have mk_eq_lt : ∀ {x y : Fin (n + 1)},
      Int.fract ((x.val : ℚ) * r) = Int.fract ((y.val : ℚ) * r) → x < y →
      ratPerm n r x < ratPerm n r y := fun heq hxy =>
    (hlt_iff _ _).mpr (Prod.Lex.lt_iff.mpr (Or.inr ⟨heq, hxy⟩))
  rcases hk_cases with rfl | rfl | rfl
  · -- k = -1: ua + ud = ub + uc - 1 -> ua, ud < ub, uc
    have hk' : ua + ud - (ub + uc) = -1 := by simpa using hk
    right; right; right; right; left
    exact ⟨mk_lt (by linarith), mk_lt (by linarith), mk_lt (by linarith), mk_lt (by linarith)⟩
  · -- k = 0: ua + ud = ub + uc
    have hsum_u : ua + ud = ub + uc := by
      have hk' : ua + ud - (ub + uc) = 0 := by simpa using hk
      linarith
    rcases lt_trichotomy ua ub with hab_u | hab_u | hab_u
    · rcases lt_trichotomy ua uc with hac_u | hac_u | hac_u
      · left
        exact ⟨mk_lt hab_u, mk_lt (by linarith), mk_lt hac_u, mk_lt (by linarith)⟩
      · left
        exact ⟨mk_lt hab_u, mk_eq_lt (by linarith) (hbc.trans hcd),
          mk_eq_lt hac_u (hab.trans hbc), mk_lt (by linarith)⟩
      · right; right; right; left
        exact ⟨mk_lt hac_u, mk_lt hab_u, mk_lt (by linarith), mk_lt (by linarith)⟩
    · rcases lt_trichotomy ua uc with hac_u | hac_u | hac_u
      · left
        exact ⟨mk_eq_lt hab_u hab, mk_lt (by linarith), mk_lt hac_u, mk_eq_lt (by linarith) hcd⟩
      · left
        exact ⟨mk_eq_lt hab_u hab, mk_eq_lt (by linarith) (hbc.trans hcd),
          mk_eq_lt hac_u (hab.trans hbc), mk_eq_lt (by linarith) hcd⟩
      · right; right; right; left
        exact ⟨mk_lt hac_u, mk_eq_lt hab_u hab, mk_eq_lt (by linarith) hcd, mk_lt (by linarith)⟩
    · rcases lt_trichotomy ua uc with hac_u | hac_u | hac_u
      · right; right; left
        exact ⟨mk_lt hab_u, mk_lt hac_u, mk_lt (by linarith), mk_lt (by linarith)⟩
      · right; right; left
        exact ⟨mk_lt hab_u, mk_eq_lt hac_u (hab.trans hbc),
          mk_eq_lt (by linarith) (hbc.trans hcd), mk_lt (by linarith)⟩
      · right; left
        exact ⟨mk_lt (by linarith), mk_lt hab_u, mk_lt (by linarith), mk_lt hac_u⟩
  · -- k = 1: ua + ud = ub + uc + 1 -> ub, uc < ua, ud
    have hk' : ua + ud - (ub + uc) = 1 := by simpa using hk
    right; right; right; right; right
    exact ⟨mk_lt (by linarith), mk_lt (by linarith), mk_lt (by linarith), mk_lt (by linarith)⟩

private lemma ratPerm_mem_B (n : ℕ) (r : ℚ) : ratPerm n r ∈ B n := by
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨ratPerm_isBeautiful n r, ratPerm_zero n r⟩

private lemma ratPerm_count_lt_one {n : ℕ} (hn : 1 ≤ n) {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ q ≤ n,
      (((Finset.Icc 1 q).filter (fun x =>
        if h : x < n + 1 then ratPerm n r ⟨x, h⟩ < ratPerm n r ⟨1, by omega⟩ else False)).card : ℤ) =
        ⌊(q : ℚ) * r⌋ := by
  intro q hqn
  induction q with
  | zero => simp
  | succ q ih =>
    have hIcc : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : q + 1 ∉ Finset.Icc 1 q := by simp
    have hq1_lt : q + 1 < n + 1 := by omega
    have hstep : ⌊((q + 1 : ℕ) : ℚ) * r⌋ = ⌊(q : ℚ) * r⌋ ∨
        ⌊((q + 1 : ℕ) : ℚ) * r⌋ = ⌊(q : ℚ) * r⌋ + 1 := by
      have hle : ⌊(q : ℚ) * r⌋ ≤ ⌊((q + 1 : ℕ) : ℚ) * r⌋ :=
        Int.floor_mono (by push_cast; nlinarith)
      have hlt : ((q + 1 : ℕ) : ℚ) * r < (⌊(q : ℚ) * r⌋ + 2 : ℤ) := by
        have := Int.lt_floor_add_one ((q : ℚ) * r)
        push_cast; linarith
      have hle2 : ⌊((q + 1 : ℕ) : ℚ) * r⌋ < ⌊(q : ℚ) * r⌋ + 2 :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      omega
    have hiff : (ratPerm n r ⟨q + 1, hq1_lt⟩ < ratPerm n r ⟨1, by omega⟩) ↔
        ⌊(q : ℚ) * r⌋ < ⌊((q + 1 : ℕ) : ℚ) * r⌋ := by
      rw [ratPerm, rankPerm_lt_iff, ratKey, ratKey, Prod.Lex.lt_iff]
      have hfr1 : Int.fract (((1 : ℕ) : ℚ) * r) = r := by
        simp [Int.fract_eq_self.mpr ⟨hr0, hr1⟩]
      rw [hfr1]
      have hge1 : ¬ (q + 1 < 1) := by omega
      simp only [ofLex_toLex, hge1, and_false, or_false]
      simp only [Int.fract]
      have hq1 : ((q + 1 : ℕ) : ℚ) * r = (q : ℚ) * r + r := by push_cast; ring
      constructor
      · intro h
        have hlt : (q : ℚ) * r < (⌊((q + 1 : ℕ) : ℚ) * r⌋ : ℚ) := by
          linarith
        exact Int.floor_lt.mpr hlt
      · intro h
        have hle : (⌊(q : ℚ) * r⌋ + 1 : ℤ) ≤ ⌊((q + 1 : ℕ) : ℚ) * r⌋ := by omega
        have hlt := Int.lt_floor_add_one ((q : ℚ) * r)
        have hle' : ((⌊(q : ℚ) * r⌋ : ℚ) + 1) ≤ (⌊((q + 1 : ℕ) : ℚ) * r⌋ : ℚ) := by
          exact_mod_cast hle
        linarith
    rw [hIcc, Finset.filter_insert]
    split_ifs with hc
    · rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1)]
      push_cast
      rw [ih (by omega)]
      have hc' : ratPerm n r ⟨q + 1, hq1_lt⟩ < ratPerm n r ⟨1, by omega⟩ := by
        simpa [hq1_lt] using hc
      have hlt := hiff.mp hc'
      have hq1_eq : ⌊((q + 1 : ℕ) : ℚ) * r⌋ = ⌊(q : ℚ) * r⌋ + 1 := by omega
      push_cast at hq1_eq ⊢
      omega
    · rw [ih (by omega)]
      have hc' : ¬ (ratPerm n r ⟨q + 1, hq1_lt⟩ < ratPerm n r ⟨1, by omega⟩) := by
        simpa [hq1_lt] using hc
      have hle : ¬ (⌊(q : ℚ) * r⌋ < ⌊((q + 1 : ℕ) : ℚ) * r⌋) := fun h => hc' (hiff.mpr h)
      have hq1_eq : ⌊((q + 1 : ℕ) : ℚ) * r⌋ = ⌊(q : ℚ) * r⌋ := by omega
      push_cast at hq1_eq ⊢
      omega

private lemma card_B_ge_N_add_one (n : ℕ) (hn : 1 ≤ n) : N n + 1 ≤ (B n).card := by
  let S := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun xy : ℕ × ℕ => xy.1 + xy.2 ≤ n ∧ xy.1.gcd xy.2 = 1)
  let Q : Finset ℚ := insert 0 (S.image (fun xy => (xy.1 : ℚ) / (xy.1 + xy.2 : ℚ)))
  have hQ_card : Q.card = N n + 1 := by
    have h0 : (0 : ℚ) ∉ S.image (fun xy => (xy.1 : ℚ) / (xy.1 + xy.2 : ℚ)) := by
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      rintro ⟨⟨x, y⟩, ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, _, _⟩, heq⟩
      have hpos : (0 : ℚ) < (x : ℚ) / ((x : ℚ) + (y : ℚ)) := by positivity
      linarith
    rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn]
    · rfl
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h₁ h₂
      have hx1 : (0 : ℚ) < (x₁ : ℚ) := by exact_mod_cast (show 0 < x₁ by omega)
      have hy1 : (0 : ℚ) < (y₁ : ℚ) := by exact_mod_cast (show 0 < y₁ by omega)
      have hx2 : (0 : ℚ) < (x₂ : ℚ) := by exact_mod_cast (show 0 < x₂ by omega)
      have hy2 : (0 : ℚ) < (y₂ : ℚ) := by exact_mod_cast (show 0 < y₂ by omega)
      have hd1 : ((x₁ : ℚ) + (y₁ : ℚ)) ≠ 0 := by linarith
      have hd2 : ((x₂ : ℚ) + (y₂ : ℚ)) ≠ 0 := by linarith
      rw [div_eq_div_iff hd1 hd2] at heq
      have hnat : x₁ * (x₂ + y₂) = x₂ * (x₁ + y₁) := by exact_mod_cast heq
      have hmul : x₁ * y₂ = x₂ * y₁ := by nlinarith
      have hcop1 : Nat.Coprime x₁ y₁ := h₁.2.2
      have hcop2 : Nat.Coprime x₂ y₂ := h₂.2.2
      have hdvd1 : x₁ ∣ x₂ := hcop1.dvd_of_dvd_mul_right ⟨y₂, by linarith⟩
      have hdvd2 : x₂ ∣ x₁ := hcop2.dvd_of_dvd_mul_right ⟨y₁, by linarith⟩
      have hx : x₁ = x₂ := Nat.dvd_antisymm hdvd1 hdvd2
      subst hx
      have hy : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left (by omega) hmul.symm
      rw [hy]
  rw [← hQ_card]
  refine Finset.card_le_card_of_injOn (ratPerm n) (fun r _ => ratPerm_mem_B n r) ?_
  intro r₁ hr₁ r₂ hr₂ heq
  have hbounds : ∀ r ∈ Q, 0 ≤ r ∧ r < 1 := by
    intro r hr
    simp only [Q, Finset.mem_insert, Finset.mem_image, S, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc] at hr
    rcases hr with rfl | ⟨⟨x, y⟩, ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, _, _⟩, rfl⟩
    · exact ⟨le_rfl, zero_lt_one⟩
    · refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
      have hy0 : (0 : ℚ) < (y : ℚ) := by positivity
      linarith
  have hneq : ∀ a ∈ Q, ∀ b ∈ Q, a < b → ratPerm n a ≠ ratPerm n b := by
    intro a ha b hb hab hperm
    have hb_ne0 : b ≠ 0 := by
      have := (hbounds a ha).1
      linarith
    simp only [Q, Finset.mem_insert, Finset.mem_image, S, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc] at hb
    rcases hb with rfl | ⟨⟨p, y⟩, ⟨⟨⟨hp1, _⟩, ⟨hy1, _⟩⟩, hpy_le, _⟩, rfl⟩
    · exact absurd rfl hb_ne0
    · let q := p + y
      have hca := ratPerm_count_lt_one hn (hbounds a ha).1 (hbounds a ha).2 q hpy_le
      have hcb := ratPerm_count_lt_one hn (hbounds _ (by
        simp only [Q, Finset.mem_insert, Finset.mem_image, S, Finset.mem_filter,
          Finset.mem_product, Finset.mem_Icc]
        right; exact ⟨(p, y), ⟨⟨⟨hp1, by omega⟩, ⟨hy1, by omega⟩⟩, hpy_le, by omega⟩, rfl⟩)).1
        (hbounds _ (by
          simp only [Q, Finset.mem_insert, Finset.mem_image, S, Finset.mem_filter,
            Finset.mem_product, Finset.mem_Icc]
          right; exact ⟨(p, y), ⟨⟨⟨hp1, by omega⟩, ⟨hy1, by omega⟩⟩, hpy_le, by omega⟩, rfl⟩)).2 q hpy_le
      rw [hperm] at hca
      have hfl : ⌊(q : ℚ) * a⌋ = ⌊(q : ℚ) * ((p : ℚ) / ((p : ℚ) + (y : ℚ)))⌋ := hca.symm.trans hcb
      have hq_mul : (q : ℚ) * ((p : ℚ) / ((p : ℚ) + (y : ℚ))) = (p : ℚ) := by
        have hd : ((p : ℚ) + (y : ℚ)) ≠ 0 := by positivity
        simp only [q, Nat.cast_add]
        field_simp [hd]
      rw [hq_mul, Int.floor_natCast] at hfl
      have hlt : (q : ℚ) * a < (p : ℚ) := by
        have hqpos : (0 : ℚ) < (q : ℚ) := by positivity
        calc (q : ℚ) * a < (q : ℚ) * ((p : ℚ) / ((p : ℚ) + (y : ℚ))) :=
              mul_lt_mul_of_pos_left hab hqpos
          _ = (p : ℚ) := hq_mul
      have hfl_lt : ⌊(q : ℚ) * a⌋ < (p : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
      omega
  rcases lt_trichotomy r₁ r₂ with hlt | h | hgt
  · exact absurd heq (hneq r₁ hr₁ r₂ hr₂ hlt)
  · exact h
  · exact absurd heq.symm (hneq r₂ hr₂ r₁ hr₁ hgt)

-- 4. Upper bound: (B (n + 1)).card ≤ (B n).card + Nat.totient (n + 1)

private noncomputable def delPerm {n : ℕ} (e : Perm (Fin (n + 2))) : Perm (Fin (n + 1)) :=
  rankPerm (fun x : Fin (n + 1) => e (Fin.castSucc x))
    (fun _ _ h => Fin.castSucc_injective _ (e.injective h))

private lemma delPerm_lt_iff {n : ℕ} (e : Perm (Fin (n + 2))) (a b : Fin (n + 1)) :
    delPerm e a < delPerm e b ↔ e (Fin.castSucc a) < e (Fin.castSucc b) :=
  rankPerm_lt_iff _ a b

private lemma delPerm_val {n : ℕ} (e : Perm (Fin (n + 2))) (a : Fin (n + 1)) :
    (delPerm e a).val =
      if e (Fin.castSucc a) < e (Fin.last (n + 1)) then (e (Fin.castSucc a)).val
      else (e (Fin.castSucc a)).val - 1 := by
  let p := e (Fin.last (n + 1))
  let y := e (Fin.castSucc a)
  have hyp : y ≠ p := fun h => by
    have := e.injective h
    exact (Fin.castSucc_lt_last a).ne this
  change (Finset.univ.filter (fun x : Fin (n + 1) => e (Fin.castSucc x) < y)).card = _
  have h1 : (Finset.univ.filter (fun z : Fin (n + 2) => z < y)).card = y.val := by
    have hbij : (Finset.univ.filter (fun z : Fin (n + 2) => z < y)).card = (Finset.range y.val).card := by
      refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
      · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hz ⊢; exact hz
      · intro z₁ _ z₂ _ h; exact Fin.ext h
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk, rfl⟩
    rw [hbij, Finset.card_range]
  have h2 : (Finset.univ.filter (fun x : Fin (n + 1) => e (Fin.castSucc x) < y)).card =
      ((Finset.univ.filter (fun z : Fin (n + 2) => z < y)).erase p).card := by
    refine Finset.card_bij (fun x _ => e (Fin.castSucc x)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
      refine ⟨fun h => (Fin.castSucc_lt_last x).ne (e.injective h), hx⟩
    · intro x₁ _ x₂ _ h
      exact Fin.castSucc_injective _ (e.injective h)
    · intro z hz
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hne_last : e.symm z ≠ Fin.last (n + 1) := by
        intro h
        apply hz.1
        have := congr_arg e h
        simpa [p] using this
      have hlt_last : (e.symm z).val < n + 1 := by
        have := (e.symm z).isLt
        have : (e.symm z).val ≠ n + 1 := fun hv => hne_last (Fin.ext hv)
        omega
      refine ⟨⟨(e.symm z).val, hlt_last⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcast : Fin.castSucc (⟨(e.symm z).val, hlt_last⟩ : Fin (n + 1)) = e.symm z := Fin.ext rfl
        rw [hcast, e.apply_symm_apply]
        exact hz.2
      · have hcast : Fin.castSucc (⟨(e.symm z).val, hlt_last⟩ : Fin (n + 1)) = e.symm z := Fin.ext rfl
        change e (Fin.castSucc ⟨(e.symm z).val, hlt_last⟩) = z
        rw [hcast, e.apply_symm_apply]
  rw [h2]
  split_ifs with hlt
  · have hnot : p ∉ Finset.univ.filter (fun z : Fin (n + 2) => z < y) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact le_of_lt hlt
    rw [Finset.erase_eq_of_notMem hnot, h1]
  · have hplty : p < y := lt_of_le_of_ne (not_lt.mp hlt) hyp.symm
    have hp_mem : p ∈ Finset.univ.filter (fun z : Fin (n + 2) => z < y) := by simp [hplty]
    have := Finset.card_erase_add_one hp_mem
    omega

private lemma delPerm_mem_B {n : ℕ} {e : Perm (Fin (n + 2))} (he : e ∈ B (n + 1)) :
    delPerm e ∈ B n := by
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  refine ⟨?_, ?_⟩
  · rw [isBeautiful_iff_nonCrossing]
    intro a b c d hab hbc hcd hsum
    have hnc := (isBeautiful_iff_nonCrossing e).mp he.1
      (Fin.castSucc_lt_castSucc_iff.mpr hab)
      (Fin.castSucc_lt_castSucc_iff.mpr hbc)
      (Fin.castSucc_lt_castSucc_iff.mpr hcd)
      hsum
    simpa only [NonCrossing, delPerm_lt_iff] using hnc
  · ext
    rw [delPerm_val]
    have h0 : e (Fin.castSucc (0 : Fin (n + 1))) = 0 := he.2
    have hlast_pos : 0 < (e (Fin.last (n + 1))).val := by
      by_contra h
      have h0' : e (Fin.last (n + 1)) = 0 := Fin.ext (by change (e (Fin.last (n + 1))).val = 0; omega)
      have := e.injective (h0'.trans he.2.symm)
      have := congr_arg Fin.val this
      simp at this
    have h0_lt : e (Fin.castSucc (0 : Fin (n + 1))) < e (Fin.last (n + 1)) := by
      rw [h0]; exact hlast_pos
    rw [if_pos h0_lt, h0]
    rfl

private lemma perm_eq_of_delPerm_and_last {n : ℕ} {e₁ e₂ : Perm (Fin (n + 2))}
    (hdel : delPerm e₁ = delPerm e₂) (hlast : e₁ (Fin.last (n + 1)) = e₂ (Fin.last (n + 1))) :
    e₁ = e₂ := by
  ext x
  by_cases hx : x = Fin.last (n + 1)
  · rw [hx, hlast]
  · have hlt : x.val < n + 1 := by
      have := x.isLt
      have : x.val ≠ n + 1 := fun h => hx (Fin.ext h)
      omega
    let a : Fin (n + 1) := ⟨x.val, hlt⟩
    have ha : Fin.castSucc a = x := Fin.ext rfl
    have h1 := delPerm_val e₁ a
    have h2 := delPerm_val e₂ a
    rw [hdel, ha] at h1
    rw [ha] at h2
    rw [hlast] at h1
    have hne1 : e₁ x ≠ e₂ (Fin.last (n + 1)) := by
      rw [← hlast]; exact fun h => hx (e₁.injective h)
    have hne2 : e₂ x ≠ e₂ (Fin.last (n + 1)) := fun h => hx (e₂.injective h)
    by_cases c1 : e₁ x < e₂ (Fin.last (n + 1)) <;> by_cases c2 : e₂ x < e₂ (Fin.last (n + 1))
    · rw [if_pos c1] at h1; rw [if_pos c2] at h2; omega
    · rw [if_pos c1] at h1; rw [if_neg c2] at h2
      have : (e₁ x).val < (e₂ (Fin.last (n + 1))).val := c1
      have : (e₂ (Fin.last (n + 1))).val < (e₂ x).val :=
        lt_of_le_of_ne (not_lt.mp c2) (fun h => hne2 (Fin.ext h.symm))
      omega
    · rw [if_neg c1] at h1; rw [if_pos c2] at h2
      have : (e₂ x).val < (e₂ (Fin.last (n + 1))).val := c2
      have : (e₂ (Fin.last (n + 1))).val < (e₁ x).val :=
        lt_of_le_of_ne (not_lt.mp c1) (fun h => hne1 (Fin.ext h.symm))
      omega
    · rw [if_neg c1] at h1; rw [if_neg c2] at h2
      have : (e₂ (Fin.last (n + 1))).val < (e₁ x).val :=
        lt_of_le_of_ne (not_lt.mp c1) (fun h => hne1 (Fin.ext h.symm))
      have : (e₂ (Fin.last (n + 1))).val < (e₂ x).val :=
        lt_of_le_of_ne (not_lt.mp c2) (fun h => hne2 (Fin.ext h.symm))
      omega

private lemma nonCrossing_between_of_lt {a b c d : ℕ}
    (hnc : NonCrossing a b c d) (h1 : c < d) (h2 : d < b) : c < a ∧ a < b := by
  simp only [NonCrossing] at hnc
  rcases hnc with h | h | h | h | h | h <;> omega

private lemma nonCrossing_between_of_lt' {a b c d : ℕ}
    (hnc : NonCrossing a b c d) (h1 : b < d) (h2 : d < c) : b < a ∧ a < c := by
  simp only [NonCrossing] at hnc
  rcases hnc with h | h | h | h | h | h <;> omega

private lemma not_nonCrossing_interleave1 {a b c d : ℕ}
    (h1 : c < a) (h2 : a < b) (h3 : b < d) : ¬ NonCrossing a b c d := by
  simp only [NonCrossing]; rintro (h | h | h | h | h | h) <;> omega

private lemma not_nonCrossing_interleave2 {a b c d : ℕ}
    (h1 : d < b) (h2 : b < a) (h3 : a < c) : ¬ NonCrossing a b c d := by
  simp only [NonCrossing]; rintro (h | h | h | h | h | h) <;> omega

private lemma lift_slots_extreme {n : ℕ} (hn : 3 ≤ n) {e₁ e₂ : Perm (Fin (n + 2))}
    (he₁ : e₁ ∈ B (n + 1)) (he₂ : e₂ ∈ B (n + 1))
    (hdel : delPerm e₁ = delPerm e₂)
    (hlt : e₁ (Fin.last (n + 1)) < e₂ (Fin.last (n + 1))) :
    (e₁ (Fin.last (n + 1))).val = 1 ∧ e₂ (Fin.last (n + 1)) = Fin.last (n + 1) := by
  let f := delPerm e₁
  let p₁ := (e₁ (Fin.last (n + 1))).val
  let p₂ := (e₂ (Fin.last (n + 1))).val
  have hf_mem : f ∈ B n := delPerm_mem_B he₁
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂ hf_mem
  have hp1_pos : 1 ≤ p₁ := by
    by_contra h
    have h0 : e₁ (Fin.last (n + 1)) = 0 := Fin.ext (by change p₁ = 0; omega)
    have := e₁.injective (h0.trans he₁.2.symm)
    have := congr_arg Fin.val this
    simp at this
  have hp12 : p₁ < p₂ := hlt
  have hp2_le : p₂ ≤ n + 1 := by have := (e₂ (Fin.last (n + 1))).isLt; omega
  have he1_val : ∀ x : Fin (n + 1), (e₁ (Fin.castSucc x)).val =
      if (f x).val < p₁ then (f x).val else (f x).val + 1 := by
    intro x
    have hv := delPerm_val e₁ x
    change (f x).val = _ at hv
    have hne : e₁ (Fin.castSucc x) ≠ e₁ (Fin.last (n + 1)) := fun h =>
      (Fin.castSucc_lt_last x).ne (e₁.injective h)
    have hne' : (e₁ (Fin.castSucc x)).val ≠ p₁ := fun h => hne (Fin.ext h)
    by_cases h1 : e₁ (Fin.castSucc x) < e₁ (Fin.last (n + 1))
    · rw [if_pos h1] at hv
      have h1' : (e₁ (Fin.castSucc x)).val < p₁ := h1
      rw [if_pos (by omega)]
      exact hv.symm
    · rw [if_neg h1] at hv
      have h1' : p₁ < (e₁ (Fin.castSucc x)).val :=
        lt_of_le_of_ne (not_lt.mp h1) hne'.symm
      rw [if_neg (by omega)]
      omega
  have he2_val : ∀ x : Fin (n + 1), (e₂ (Fin.castSucc x)).val =
      if (f x).val < p₂ then (f x).val else (f x).val + 1 := by
    intro x
    have hv := delPerm_val e₂ x
    rw [← hdel] at hv
    change (f x).val = _ at hv
    have hne : e₂ (Fin.castSucc x) ≠ e₂ (Fin.last (n + 1)) := fun h =>
      (Fin.castSucc_lt_last x).ne (e₂.injective h)
    have hne' : (e₂ (Fin.castSucc x)).val ≠ p₂ := fun h => hne (Fin.ext h)
    by_cases h1 : e₂ (Fin.castSucc x) < e₂ (Fin.last (n + 1))
    · rw [if_pos h1] at hv
      have h1' : (e₂ (Fin.castSucc x)).val < p₂ := h1
      rw [if_pos (by omega)]
      exact hv.symm
    · rw [if_neg h1] at hv
      have h1' : p₂ < (e₂ (Fin.castSucc x)).val :=
        lt_of_le_of_ne (not_lt.mp h1) hne'.symm
      rw [if_neg (by omega)]
      omega
  -- Key claim: any b < c in {1..n} with b + c ≥ n + 1 lie on the same side of [p₁, p₂)
  have hsame : ∀ b c : Fin (n + 1), 1 ≤ b.val → b < c → n + 1 ≤ b.val + c.val →
      ((p₁ ≤ (f b).val ∧ (f b).val < p₂) ↔ (p₁ ≤ (f c).val ∧ (f c).val < p₂)) := by
    intro b c hb1 hbc hsum
    let a : Fin (n + 1) := ⟨b.val + c.val - (n + 1), by omega⟩
    have hab : Fin.castSucc a < Fin.castSucc b := Fin.lt_def.mpr (by change a.val < b.val; simp [a]; omega)
    have hbc' : Fin.castSucc b < Fin.castSucc c := Fin.castSucc_lt_castSucc_iff.mpr hbc
    have hcd : Fin.castSucc c < Fin.last (n + 1) := Fin.castSucc_lt_last c
    have hsum' : (Fin.castSucc a).val + (Fin.last (n + 1)).val =
        (Fin.castSucc b).val + (Fin.castSucc c).val := by simp [a]; omega
    have hnc1 : NonCrossing (e₁ (Fin.castSucc a)).val (e₁ (Fin.castSucc b)).val
        (e₁ (Fin.castSucc c)).val p₁ := (isBeautiful_iff_nonCrossing e₁).mp he₁.1 hab hbc' hcd hsum'
    have hnc2 : NonCrossing (e₂ (Fin.castSucc a)).val (e₂ (Fin.castSucc b)).val
        (e₂ (Fin.castSucc c)).val p₂ := (isBeautiful_iff_nonCrossing e₂).mp he₂.1 hab hbc' hcd hsum'
    have h1a := he1_val a; have h1b := he1_val b; have h1c := he1_val c
    have h2a := he2_val a; have h2b := he2_val b; have h2c := he2_val c
    have hcontra : ∀ (x y : Fin (n + 1)),
        NonCrossing (e₁ (Fin.castSucc a)).val (e₁ (Fin.castSucc x)).val (e₁ (Fin.castSucc y)).val p₁ →
        NonCrossing (e₂ (Fin.castSucc a)).val (e₂ (Fin.castSucc x)).val (e₂ (Fin.castSucc y)).val p₂ →
        (p₁ ≤ (f x).val ∧ (f x).val < p₂) → ¬ (p₁ ≤ (f y).val ∧ (f y).val < p₂) → False := by
      intro x y hnx1 hnx2 ⟨hx1, hx2⟩ hy
      have h1x := he1_val x; have h1y := he1_val y
      have h2x := he2_val x; have h2y := he2_val y
      rw [if_neg (by omega)] at h1x
      rw [if_pos hx2] at h2x
      rcases lt_or_ge (f y).val p₁ with hylt | hyge
      · rw [if_pos hylt] at h1y
        rw [if_pos (by omega)] at h2y
        have ⟨hca, hab'⟩ := nonCrossing_between_of_lt hnx1 (by omega) (by omega)
        have hfa : (f y).val < (f a).val ∧ (f a).val < (f x).val := by
          split_ifs at h1a <;> omega
        rw [if_pos (by omega)] at h2a
        exact not_nonCrossing_interleave1 (by omega) (by omega) (by omega) hnx2
      · have hyp2 : p₂ ≤ (f y).val := by omega
        rw [if_neg (by omega)] at h1y
        rw [if_neg (by omega)] at h2y
        have ⟨hba, hac⟩ := nonCrossing_between_of_lt' hnx2 (by omega) (by omega)
        have hfa : (f x).val < (f a).val ∧ (f a).val < (f y).val := by
          split_ifs at h2a <;> omega
        rw [if_neg (by omega)] at h1a
        exact not_nonCrossing_interleave2 (by omega) (by omega) (by omega) hnx1
    have hnc_symm : ∀ {u v w z : ℕ}, NonCrossing u v w z → NonCrossing u w v z := by
      intro u v w z h; simp only [NonCrossing] at h ⊢
      rcases h with h | h | h | h | h | h
      · exact Or.inl ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
      · exact Or.inr (Or.inl ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩))))
    constructor
    · intro hb; by_contra hc; exact hcontra b c hnc1 hnc2 hb hc
    · intro hc; by_contra hb; exact hcontra c b (hnc_symm hnc1) (hnc_symm hnc2) hc hb
  -- Apply hsame to c = ⟨n, _⟩ and all b ∈ {1..n-1}
  let cn : Fin (n + 1) := ⟨n, by omega⟩
  have hall : ∀ b : Fin (n + 1), 1 ≤ b.val →
      ((p₁ ≤ (f b).val ∧ (f b).val < p₂) ↔ (p₁ ≤ (f cn).val ∧ (f cn).val < p₂)) := by
    intro b hb1
    by_cases hbn : b = cn
    · rw [hbn]
    · have hlt_cn : b < cn := by
        have := b.isLt
        have : b.val ≠ n := fun hv => hbn (Fin.ext hv)
        exact Fin.lt_def.mpr (by change b.val < n; omega)
      exact hsame b cn hb1 hlt_cn (by change n + 1 ≤ b.val + n; omega)
  -- Since p₁ ∈ {1..n}, f⁻¹(p₁) has value ≥ 1 and lies in [p₁, p₂)
  have hp1_lt : p₁ < n + 1 := by omega
  let x1 : Fin (n + 1) := f.symm ⟨p₁, hp1_lt⟩
  have hx1_pos : 1 ≤ x1.val := by
    by_contra h
    have hx0 : x1 = 0 := Fin.ext (by change x1.val = 0; omega)
    have := congr_arg f hx0
    simp only [x1, Equiv.apply_symm_apply, hf_mem.2] at this
    have := congr_arg Fin.val this
    simp at this
    omega
  have hcn_in : p₁ ≤ (f cn).val ∧ (f cn).val < p₂ := by
    rw [← hall x1 hx1_pos]
    simp [x1, hp12]
  -- Every y ∈ {1..n} is f(b) for some b ≥ 1, so y ∈ [p₁, p₂)!
  have hevery : ∀ y : Fin (n + 1), 1 ≤ y.val → p₁ ≤ y.val ∧ y.val < p₂ := by
    intro y hy1
    let b := f.symm y
    have hb1 : 1 ≤ b.val := by
      by_contra h
      have hb0 : b = 0 := Fin.ext (by change b.val = 0; omega)
      have := congr_arg f hb0
      simp only [b, Equiv.apply_symm_apply, hf_mem.2] at this
      have := congr_arg Fin.val this
      simp at this
      omega
    have := (hall b hb1).mpr hcn_in
    simpa [b] using this
  have h1 := hevery ⟨1, by omega⟩ (by simp)
  have hn' := hevery ⟨n, by omega⟩ (by simp; omega)
  dsimp only at h1 hn'
  refine ⟨by omega, Fin.ext (by change p₂ = n + 1; omega)⟩

private lemma top_lift_linear {n : ℕ} (hn : 3 ≤ n) {e : Perm (Fin (n + 2))}
    (he : e ∈ B (n + 1)) (hlast : e (Fin.last (n + 1)) = Fin.last (n + 1)) :
    let v := (delPerm e).symm
    (∀ j : Fin (n + 1), (v j).val = (j.val * (v ⟨1, by omega⟩).val) % (n + 1)) ∧
    Nat.Coprime (n + 1) (v ⟨1, by omega⟩).val := by
  let f := delPerm e
  let v := f.symm
  have hf_mem : f ∈ B n := delPerm_mem_B he
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he hf_mem
  have he_cast : ∀ x : Fin (n + 1), (e (Fin.castSucc x)).val = (f x).val := by
    intro x
    have hv := delPerm_val e x
    change (f x).val = _ at hv
    have hlt : e (Fin.castSucc x) < e (Fin.last (n + 1)) := by
      rw [hlast]
      have hne : e (Fin.castSucc x) ≠ Fin.last (n + 1) := by
        rw [← hlast]; exact fun h => (Fin.castSucc_lt_last x).ne (e.injective h)
      have := (e (Fin.castSucc x)).isLt
      have : (e (Fin.castSucc x)).val ≠ n + 1 := fun h => hne (Fin.ext h)
      exact Fin.lt_def.mpr (by change (e (Fin.castSucc x)).val < n + 1; omega)
    rw [if_pos hlt] at hv
    exact hv.symm
  have hv0 : v 0 = 0 := by
    apply f.injective; simp [v, hf_mem.2]
  have hv0_val : (v 0).val = 0 := by rw [hv0]; rfl
  let w : Fin (n + 1) := v ⟨1, by omega⟩
  have hw_pos : 0 < w.val := by
    by_contra h
    have hw0 : w = 0 := Fin.ext (by change w.val = 0; omega)
    have := congr_arg f hw0
    simp only [w, v, Equiv.apply_symm_apply, hf_mem.2] at this
    have := congr_arg Fin.val this
    simp at this
  let p : Fin (n + 1) → Fin (n + 1) := fun j =>
    f ⟨(w.val + (v j).val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  have hp_inj : Function.Injective p := by
    intro j₁ j₂ h
    have h1 := f.injective h
    have h2 : (w.val + (v j₁).val) % (n + 1) = (w.val + (v j₂).val) % (n + 1) :=
      congr_arg Fin.val h1
    have hv_eq : (v j₁).val = (v j₂).val := by
      have := (v j₁).isLt; have := (v j₂).isLt; have := w.isLt
      by_cases c1 : w.val + (v j₁).val < n + 1 <;> by_cases c2 : w.val + (v j₂).val < n + 1
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h2; omega
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
    exact v.injective (Fin.ext hv_eq)
  have hp0 : p 0 = ⟨1, by omega⟩ := by
    have harg : (⟨(w.val + (v 0).val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = w := by
      ext
      simp only [hv0_val, add_zero, Nat.mod_eq_of_lt w.isLt]
    change f ⟨(w.val + (v 0).val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ = ⟨1, by omega⟩
    rw [harg]
    exact Equiv.apply_symm_apply f ⟨1, by omega⟩
  have hp_ne : ∀ j : Fin (n + 1), p j ≠ j := by
    intro j h
    have h1 := congr_arg v h
    have h2 : (w.val + (v j).val) % (n + 1) = (v j).val := by
      have h1' : (⟨(w.val + (v j).val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = v j := by
        simpa [p, v] using h1
      exact congr_arg Fin.val h1'
    have := w.isLt; have := (v j).isLt
    by_cases c : w.val + (v j).val < n + 1
    · rw [Nat.mod_eq_of_lt c] at h2; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
  have hp_not_between : ∀ j : Fin (n + 1), 1 < j.val → ¬ (2 ≤ (p j).val ∧ (p j).val < j.val) := by
    intro j hj ⟨hk2, hkj⟩
    let k := p j
    have hvk : (v k).val = (w.val + (v j).val) % (n + 1) := by
      have : v k = ⟨(w.val + (v j).val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ :=
        Equiv.symm_apply_apply f _
      exact congr_arg Fin.val this
    have hvj_pos : 0 < (v j).val := by
      by_contra h
      have hvj0 : v j = 0 := Fin.ext (by change (v j).val = 0; omega)
      have := congr_arg f hvj0
      simp only [v, Equiv.apply_symm_apply, hf_mem.2] at this
      have := congr_arg Fin.val this
      simp at this; omega
    have hw_ne_vj : w.val ≠ (v j).val := by
      intro h
      have := congr_arg f (Fin.ext h : w = v j)
      simp only [w, v, Equiv.apply_symm_apply] at this
      have := congr_arg Fin.val this
      simp at this; omega
    have hw_lt := w.isLt; have hvj_lt := (v j).isLt
    have hfw : (f w).val = 1 := congr_arg Fin.val (Equiv.apply_symm_apply f ⟨1, by omega⟩)
    have hfj : (f (v j)).val = j.val := congr_arg Fin.val (Equiv.apply_symm_apply f j)
    have hfk : (f (v k)).val = k.val := congr_arg Fin.val (Equiv.apply_symm_apply f k)
    have hf0 : (f 0).val = 0 := by rw [hf_mem.2]; rfl
    have helast : (e (Fin.last (n + 1))).val = n + 1 := by rw [hlast]; rfl
    rcases lt_trichotomy (w.val + (v j).val) (n + 1) with hlt | heq | hgt
    · -- w + v j < n + 1: 0 + v k = w + v j, contradicts IsBeautiful f
      rw [Nat.mod_eq_of_lt hlt] at hvk
      rcases lt_or_gt_of_ne hw_ne_vj with hwj | hjw
      · have hnc : NonCrossing (f 0).val (f w).val (f (v j)).val (f (v k)).val :=
          (isBeautiful_iff_nonCrossing f).mp hf_mem.1
            (Fin.lt_def.mpr (by change 0 < w.val; omega))
            (Fin.lt_def.mpr hwj)
            (Fin.lt_def.mpr (by omega))
            (by change 0 + (v k).val = w.val + (v j).val; omega)
        rw [hf0, hfw, hfj, hfk] at hnc
        simp only [NonCrossing] at hnc
        rcases hnc with h | h | h | h | h | h <;> omega
      · have hnc : NonCrossing (f 0).val (f (v j)).val (f w).val (f (v k)).val :=
          (isBeautiful_iff_nonCrossing f).mp hf_mem.1
            (Fin.lt_def.mpr (by change 0 < (v j).val; omega))
            (Fin.lt_def.mpr hjw)
            (Fin.lt_def.mpr (by omega))
            (by change 0 + (v k).val = (v j).val + w.val; omega)
        rw [hf0, hfw, hfj, hfk] at hnc
        simp only [NonCrossing] at hnc
        rcases hnc with h | h | h | h | h | h <;> omega
    · -- w + v j = n + 1: v k = 0, so k = 0, contradicting 2 ≤ k
      rw [heq, Nat.mod_self] at hvk
      have hvk0 : v k = 0 := Fin.ext hvk
      have := congr_arg f hvk0
      simp only [v, Equiv.apply_symm_apply, hf_mem.2] at this
      have := congr_arg Fin.val this
      simp at this; omega
    · -- w + v j > n + 1: v k + (n + 1) = w + v j, contradicts IsBeautiful e
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hvk
      rcases lt_or_gt_of_ne hw_ne_vj with hwj | hjw
      · have hnc : NonCrossing (e (Fin.castSucc (v k))).val (e (Fin.castSucc w)).val
            (e (Fin.castSucc (v j))).val (e (Fin.last (n + 1))).val :=
          (isBeautiful_iff_nonCrossing e).mp he.1
            (Fin.lt_def.mpr (by change (v k).val < w.val; omega))
            (Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr hwj))
            (Fin.castSucc_lt_last (v j))
            (by change (v k).val + (n + 1) = w.val + (v j).val; omega)
        rw [he_cast, he_cast, he_cast, hfk, hfw, hfj, helast] at hnc
        simp only [NonCrossing] at hnc
        rcases hnc with h | h | h | h | h | h <;> omega
      · have hnc : NonCrossing (e (Fin.castSucc (v k))).val (e (Fin.castSucc (v j))).val
            (e (Fin.castSucc w)).val (e (Fin.last (n + 1))).val :=
          (isBeautiful_iff_nonCrossing e).mp he.1
            (Fin.lt_def.mpr (by change (v k).val < (v j).val; omega))
            (Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr hjw))
            (Fin.castSucc_lt_last w)
            (by change (v k).val + (n + 1) = (v j).val + w.val; omega)
        rw [he_cast, he_cast, he_cast, hfk, hfw, hfj, helast] at hnc
        simp only [NonCrossing] at hnc
        rcases hnc with h | h | h | h | h | h <;> omega
  -- Downward induction: p(j) = (j + 1) % (n + 1) for all j
  have hp_eq : ∀ d ≤ n, ∀ j : Fin (n + 1), n - d ≤ j.val →
      (p j).val = (j.val + 1) % (n + 1) := by
    intro d
    induction d with
    | zero =>
      intro _ j hj
      have hjn : j.val = n := by have := j.isLt; omega
      have h1 := hp_not_between j (by omega)
      have hne_j : (p j).val ≠ n := fun h => hp_ne j (Fin.ext (by omega))
      have hne_1 : (p j).val ≠ 1 := by
        intro h
        have h0 := hp_inj (show p j = p 0 by rw [hp0]; exact Fin.ext h)
        have h0' : j.val = 0 := congr_arg Fin.val h0
        omega
      have hlt := (p j).isLt
      have h0 : (p j).val = 0 := by omega
      rw [h0, hjn, Nat.mod_self]
    | succ d ih =>
      intro hd j hj
      by_cases hgt : n - d ≤ j.val
      · exact ih (by omega) j hgt
      · have hj_val : j.val = n - (d + 1) := by omega
        by_cases hj0 : j.val = 0
        · have hjz : j = 0 := Fin.ext hj0
          rw [hjz, hp0]
          change 1 = (0 + 1) % (n + 1)
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        · have hne_gt : ∀ m : Fin (n + 1), j.val + 2 ≤ m.val → (p j).val ≠ m.val := by
            intro m hm hpm
            let m' : Fin (n + 1) := ⟨m.val - 1, by have := m.isLt; omega⟩
            have hm'_eq : (p m').val = m.val := by
              have hih := ih (by omega) m' (by simp [m']; omega)
              have hm_lt := m.isLt
              rw [show m'.val + 1 = m.val by simp [m']; omega, Nat.mod_eq_of_lt hm_lt] at hih
              exact hih
            have hjm' := hp_inj (Fin.ext (hpm.trans hm'_eq.symm))
            have := congr_arg Fin.val hjm'
            simp [m'] at this; omega
          have hne_0 : (p j).val ≠ 0 := by
            intro h
            have hn_eq : (p ⟨n, by omega⟩).val = 0 := by
              have hih := ih (by omega) ⟨n, by omega⟩ (by simp)
              simpa [Nat.mod_self] using hih
            have := hp_inj (Fin.ext (h.trans hn_eq.symm))
            have := congr_arg Fin.val this
            simp at this; omega
          have hne_1 : (p j).val ≠ 1 := by
            intro h
            have := hp_inj (show p j = p 0 by rw [hp0]; exact Fin.ext h)
            have h0' : j.val = 0 := congr_arg Fin.val this
            omega
          have hne_j : (p j).val ≠ j.val := fun h => hp_ne j (Fin.ext h)
          have hnb : ¬ (2 ≤ (p j).val ∧ (p j).val < j.val) := by
            by_cases hj1 : j.val = 1
            · omega
            · exact hp_not_between j (by omega)
          have hlt_pj : (p j).val < n + 1 := (p j).isLt
          have hle_j1 : (p j).val ≤ j.val + 1 := by
            by_contra hbig
            exact hne_gt (p j) (by omega) rfl
          have hpj_eq : (p j).val = j.val + 1 := by omega
          rw [hpj_eq, Nat.mod_eq_of_lt (by omega)]
  have hv_lin : ∀ k : ℕ, (hk : k < n + 1) → (v ⟨k, hk⟩).val = (k * w.val) % (n + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [hv0]
    | succ k ih =>
      intro hk
      have hstep := hp_eq n le_rfl ⟨k, by omega⟩ (by simp)
      have hpk : p ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
        ext
        rw [hstep, Nat.mod_eq_of_lt hk]
      have hv_step := congr_arg v hpk
      simp only [p, v, Equiv.symm_apply_apply] at hv_step
      have hval := congr_arg Fin.val hv_step
      dsimp only at hval
      rw [← hval, ih (by omega), Nat.add_mod_mod, show (k + 1) * w.val = w.val + k * w.val by ring]
  refine ⟨fun j => hv_lin j.val j.isLt, ?_⟩
  let u := f ⟨1, by omega⟩
  have hu : (v u).val = 1 := by
    have : v u = ⟨1, by omega⟩ := Equiv.symm_apply_apply f _
    exact congr_arg Fin.val this
  rw [hv_lin u.val u.isLt] at hu
  have hdvd : Nat.gcd (n + 1) w.val ∣ 1 := by
    have h1 : Nat.gcd (n + 1) w.val ∣ u.val * w.val :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    have h2 : Nat.gcd (n + 1) w.val ∣ n + 1 := Nat.gcd_dvd_left _ _
    have h3 : Nat.gcd (n + 1) w.val ∣ u.val * w.val % (n + 1) := (Nat.dvd_mod_iff h2).mpr h1
    rwa [hu] at h3
  exact Nat.eq_one_of_dvd_one hdvd

private lemma card_B_succ_le (n : ℕ) (hn : 3 ≤ n) :
    (B (n + 1)).card ≤ (B n).card + Nat.totient (n + 1) := by
  let Btop := (B (n + 1)).filter (fun e => e (Fin.last (n + 1)) = Fin.last (n + 1))
  let Brest := (B (n + 1)).filter (fun e => ¬ e (Fin.last (n + 1)) = Fin.last (n + 1))
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := B (n + 1))
    (p := fun e : Perm (Fin (n + 2)) => e (Fin.last (n + 1)) = Fin.last (n + 1))
  have hrest_le : Brest.card ≤ (B n).card := by
    refine Finset.card_le_card_of_injOn delPerm (fun e he => delPerm_mem_B (Finset.mem_filter.mp he).1) ?_
    intro e₁ he₁ e₂ he₂ hdel
    simp only [Brest, Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    rcases lt_trichotomy (e₁ (Fin.last (n + 1))) (e₂ (Fin.last (n + 1))) with hlt | heq | hgt
    · exfalso
      exact he₂.2 (lift_slots_extreme hn he₁.1 he₂.1 hdel hlt).2
    · exact perm_eq_of_delPerm_and_last hdel heq
    · exfalso
      exact he₁.2 (lift_slots_extreme hn he₂.1 he₁.1 hdel.symm hgt).2
  have htop_le : Btop.card ≤ Nat.totient (n + 1) := by
    rw [Nat.totient]
    refine Finset.card_le_card_of_injOn
      (fun e => ((delPerm e).symm ⟨1, by omega⟩).val) ?_ ?_
    · intro e he
      simp only [Btop, Finset.mem_coe, Finset.mem_filter] at he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨((delPerm e).symm ⟨1, by omega⟩).isLt, (top_lift_linear hn he.1 he.2).2⟩
    · intro e₁ he₁ e₂ he₂ hw
      dsimp only at hw
      simp only [Btop, Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      have hlin1 := (top_lift_linear hn he₁.1 he₁.2).1
      have hlin2 := (top_lift_linear hn he₂.1 he₂.2).1
      have hsymm : (delPerm e₁).symm = (delPerm e₂).symm := by
        ext j
        rw [hlin1 j, hlin2 j, hw]
      have hdel : delPerm e₁ = delPerm e₂ := by
        simpa using congr_arg Equiv.symm hsymm
      exact perm_eq_of_delPerm_and_last hdel (he₁.2.trans he₂.2.symm)
  change Btop.card + Brest.card = (B (n + 1)).card at hsplit
  omega

private lemma card_B_three : (B 3).card = 4 := by decide

private lemma card_B_eq_N_add_one (n : ℕ) (hn : 3 ≤ n) : (B n).card = N n + 1 := by
  have hle : ∀ m ≥ 3, (B m).card ≤ N m + 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [card_B_three, N_three]
    | succ k hk ih =>
      have h1 := card_B_succ_le k hk
      have h2 := N_succ k (by omega)
      omega
  exact le_antisymm (hle n hn) (card_B_ge_N_add_one n (by omega))

end Helpers

/--
Let $n \ge 3$ be an integer, and consider a circle with $n + 1$ equally spaced points marked on it. Consider all labellings of these points with the numbers $0, 1, ... , n$ such that each label is used exactly once; two such labellings are considered to be the same if one can be obtained from the other by a rotation of the circle. A labelling is called beautiful if, for any four labels $a < b < c < d$ with $a + d = b + c$, the chord joining the points labelled $a$ and $d$ does not intersect the chord joining the points labelled $b$ and $c$. Let $M$ be the number of beautiful labelings, and let N be the number of ordered pairs $(x, y)$ of positive integers such that $x + y \le n$ and $\gcd(x, y) = 1$. Prove that\[ M = N + 1.\]
-/
theorem imo_2013_p6 (n : ℕ) (hn : n ≥ 3) : M n = N n + 1 := by
  rw [M_eq_card_B, card_B_eq_N_add_one n hn]
