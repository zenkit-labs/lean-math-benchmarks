import Mathlib

def switch_lamp (n : ℕ+) (switch_label : Fin (2 * n)) (lamps_state : List Bool) : List Bool :=
  List.mapIdx (fun j (x : Bool) => if j = switch_label then ¬x else x) lamps_state

def lamps_final_state (n : ℕ+) (switch_list : List (Fin (2 * n))) : List Bool :=
  match switch_list with
  | [] => (List.ofFn (fun _ : Fin (2 * n) => false))
  | h :: t => switch_lamp n h (lamps_final_state n t)

def final_goal (n : ℕ+) := List.ofFn (fun (i : Fin (2 * n)) => if i.val < n then true else false)

def N (n k : ℕ+) := @Finset.univ (Fin k → Fin (2 * n)) _ |>.filter
  (fun f => lamps_final_state n (List.ofFn f) = final_goal n) |>.card

def M (n k : ℕ+) := @Finset.univ (Fin k → Fin (2 * n)) _ |>.filter
  (fun f => ∀ (i : Fin k), f i < ⟨n.1, lt_two_mul_self n.2⟩) |>.filter
  (fun f => lamps_final_state n (List.ofFn f) = final_goal n) |>.card

abbrev imo_2008_p5_solution : ℕ+ → ℕ+ → ℝ := fun n k => (2 : ℝ) ^ ((k : ℕ) - (n : ℕ))

private lemma switch_lamp_length (n : ℕ+) (h : Fin (2 * n)) (L : List Bool) :
    (switch_lamp n h L).length = L.length := by
  simp [switch_lamp]

private lemma lamps_final_state_length (n : ℕ+) (L : List (Fin (2 * n))) :
    (lamps_final_state n L).length = 2 * (n : ℕ) := by
  induction L with
  | nil => simp [lamps_final_state]
  | cons h t ih => rw [lamps_final_state, switch_lamp_length, ih]

private lemma lamps_final_state_getElem (n : ℕ+) (L : List (Fin (2 * n))) (j : Fin (2 * n)) :
    (lamps_final_state n L)[j.val]'(by rw [lamps_final_state_length]; exact j.isLt) =
      decide (Odd (L.count j)) := by
  induction L with
  | nil =>
    simp [lamps_final_state]
  | cons h t ih =>
    simp only [lamps_final_state, switch_lamp, List.getElem_mapIdx]
    rw [ih, List.count_cons]
    by_cases hjh : j = h
    · subst hjh
      simp only [↓reduceIte, beq_self_eq_true]
      by_cases hodd : Odd (t.count j)
      · have hnot : ¬ Odd (t.count j + 1) := by
          obtain ⟨r, hr⟩ := hodd
          intro ⟨s, hs⟩
          omega
        simp [hodd, hnot]
      · have hodd1 : Odd (t.count j + 1) := by
          rw [Nat.not_odd_iff_even] at hodd
          obtain ⟨r, hr⟩ := hodd
          exact ⟨r, by omega⟩
        simp [hodd, hodd1]
    · have hval : j.val ≠ h.val := fun hv => hjh (Fin.ext hv)
      have hbeq : (h == j) = false := beq_false_of_ne (Ne.symm hjh)
      simp [hval, hbeq]

private lemma count_ofFn_eq_card {α : Type*} [DecidableEq α] {m : ℕ} (f : Fin m → α) (x : α) :
    (List.ofFn f).count x = (Finset.univ.filter (fun i : Fin m => f i = x)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i : Fin m => f i.succ)]
    have hcard : (Finset.univ.filter (fun i : Fin (m + 1) => f i = x)).card =
        (Finset.univ.filter (fun i : Fin m => f i.succ = x)).card + (if f 0 = x then 1 else 0) := by
      simp only [Finset.card_filter, Fin.sum_univ_succ]
      omega
    rw [hcard]
    by_cases h0 : f 0 = x
    · simp [h0]
    · have hbeq : (f 0 == x) = false := beq_false_of_ne h0
      simp [h0, hbeq]

private lemma lamps_final_state_eq_iff (n k : ℕ+) (f : Fin k → Fin (2 * n)) :
    lamps_final_state n (List.ofFn f) = final_goal n ↔
      ∀ j : Fin (2 * n), Odd ((Finset.univ.filter (fun i : Fin k => f i = j)).card) ↔ j.val < n := by
  constructor
  · intro h j
    have hj := congrArg (fun L => L[j.val]?) h
    have hlen1 : j.val < (lamps_final_state n (List.ofFn f)).length := by
      rw [lamps_final_state_length]; exact j.isLt
    have hlen2 : j.val < (final_goal n).length := by
      simp [final_goal]
    dsimp only at hj
    rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2] at hj
    have hget := Option.some.inj hj
    rw [lamps_final_state_getElem, count_ofFn_eq_card] at hget
    simp only [final_goal, List.getElem_ofFn] at hget
    by_cases hlt : j.val < n
    · simp only [hlt, ↓reduceIte, decide_eq_true_iff] at hget
      exact ⟨fun _ => hlt, fun _ => hget⟩
    · simp only [hlt, ↓reduceIte, decide_eq_false_iff_not] at hget
      exact ⟨fun ho => absurd ho hget, fun h' => absurd h' hlt⟩
  · intro h
    apply List.ext_getElem
    · rw [lamps_final_state_length]; simp [final_goal]
    · intro idx h1 h2
      have hidx : idx < 2 * (n : ℕ) := by rw [lamps_final_state_length] at h1; exact h1
      let j : Fin (2 * n) := ⟨idx, hidx⟩
      have hget := lamps_final_state_getElem n (List.ofFn f) j
      rw [count_ofFn_eq_card] at hget
      change (lamps_final_state n (List.ofFn f))[j.val]'(by rw [lamps_final_state_length]; exact j.isLt) =
        (final_goal n)[idx]'h2
      rw [hget]
      simp only [final_goal, List.getElem_ofFn]
      by_cases hlt : idx < n
      · simp [hlt, (h j).mpr hlt]
      · simp [hlt, mt (h j).mp hlt]

private def sgn : Bool → ℤ
  | false => 1
  | true => -1

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> rfl

private lemma sum_sgn_pow (m : ℕ) :
    (∑ b : Bool, (sgn b) ^ m) = if Even m then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [sgn, one_pow]
  by_cases hm : Even m
  · rw [hm.neg_one_pow, if_pos hm]; norm_num
  · rw [Nat.not_even_iff_odd] at hm
    rw [hm.neg_one_pow, if_neg (Nat.not_even_iff_odd.mpr hm)]; norm_num

private lemma prod_sgn_fiberwise {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (f : Fin m → α) (g : α → ℤ) :
    (∏ i : Fin m, g (f i)) = ∏ x : α, g x ^ (Finset.univ.filter (fun i : Fin m => f i = x)).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := f) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl (fun x _ => ?_)
  calc ∏ i ∈ Finset.univ.filter (fun i : Fin m => f i = x), g (f i)
      = ∏ _i ∈ Finset.univ.filter (fun i : Fin m => f i = x), g x :=
        Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
    _ = g x ^ (Finset.univ.filter (fun i : Fin m => f i = x)).card := Finset.prod_const _

private lemma N_fourier (n k : ℕ+) :
    (N n k : ℤ) * (2 : ℤ) ^ (2 * (n : ℕ)) =
      ∑ a : Fin (2 * n) → Bool,
        (∏ j : Fin n, sgn (a ⟨j.val, by omega⟩)) * (∑ l : Fin (2 * n), sgn (a l)) ^ (k : ℕ) := by
  let goalP : (Fin k → Fin (2 * n)) → Prop :=
    fun f => lamps_final_state n (List.ofFn f) = final_goal n
  let target : Fin (2 * n) → ℕ := fun l => if l.val < n then 1 else 0
  have hprod_left : ∀ a : Fin (2 * n) → Bool,
      (∏ j : Fin n, sgn (a ⟨j.val, by omega⟩)) = ∏ l : Fin (2 * n), sgn (a l) ^ target l := by
    intro a
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin (2 * n) => l.val < n)]
    have h2 : (∏ l ∈ Finset.univ.filter (fun l : Fin (2 * n) => ¬ l.val < n),
        sgn (a l) ^ target l) = 1 := by
      apply Finset.prod_eq_one
      intro l hl
      have hnl : ¬ l.val < n := (Finset.mem_filter.mp hl).2
      simp [target, hnl]
    rw [h2, mul_one]
    symm
    apply Finset.prod_bij (fun l hl => (⟨l.val, (Finset.mem_filter.mp hl).2⟩ : Fin n))
    · intro _ _; exact Finset.mem_univ _
    · intro l1 _ l2 _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j _
      refine ⟨⟨j.val, by omega⟩, ?_, by ext; rfl⟩
      simp [j.isLt]
    · intro l hl
      have hlt : l.val < n := (Finset.mem_filter.mp hl).2
      simp [target, hlt]
  have hinner : ∀ f : Fin k → Fin (2 * n),
      (∑ a : Fin (2 * n) → Bool,
        (∏ j : Fin n, sgn (a ⟨j.val, by omega⟩)) * (∏ i : Fin k, sgn (a (f i)))) =
      if goalP f then (2 : ℤ) ^ (2 * (n : ℕ)) else 0 := by
    intro f
    have hrew : ∀ a : Fin (2 * n) → Bool,
        (∏ j : Fin n, sgn (a ⟨j.val, by omega⟩)) * (∏ i : Fin k, sgn (a (f i))) =
        ∏ l : Fin (2 * n), sgn (a l) ^ (target l + (Finset.univ.filter (fun i : Fin k => f i = l)).card) := by
      intro a
      rw [hprod_left a, prod_sgn_fiberwise f (fun l => sgn (a l)), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun l _ => by rw [pow_add])
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun l b => sgn b ^ (target l + (Finset.univ.filter (fun i : Fin k => f i = l)).card))]
    simp_rw [sum_sgn_pow]
    by_cases hf : goalP f
    · rw [if_pos hf]
      have hall : ∀ l : Fin (2 * n), Even (target l + (Finset.univ.filter (fun i : Fin k => f i = l)).card) := by
        intro l
        have hiff := (lamps_final_state_eq_iff n k f).mp hf l
        by_cases hlt : l.val < n
        · have hodd : Odd (Finset.univ.filter (fun i : Fin k => f i = l)).card := hiff.mpr hlt
          obtain ⟨r, hr⟩ := hodd
          exact ⟨r + 1, by simp [target, hlt]; omega⟩
        · have hev : Even (Finset.univ.filter (fun i : Fin k => f i = l)).card :=
            Nat.not_odd_iff_even.mp (mt hiff.mp hlt)
          obtain ⟨r, hr⟩ := hev
          exact ⟨r, by simp [target, hlt]; omega⟩
      calc ∏ l : Fin (2 * n), (if Even (target l + (Finset.univ.filter (fun i : Fin k => f i = l)).card) then (2 : ℤ) else 0)
          = ∏ _l : Fin (2 * n), (2 : ℤ) := Finset.prod_congr rfl (fun l _ => if_pos (hall l))
        _ = (2 : ℤ) ^ (2 * (n : ℕ)) := by simp
    · rw [if_neg hf]
      have hex : ∃ l : Fin (2 * n), ¬ Even (target l + (Finset.univ.filter (fun i : Fin k => f i = l)).card) := by
        by_contra hall
        push_neg at hall
        apply hf
        dsimp only [goalP]
        rw [lamps_final_state_eq_iff]
        intro l
        have hev := hall l
        by_cases hlt : l.val < n
        · simp only [target, hlt, ↓reduceIte] at hev
          obtain ⟨r, hr⟩ := hev
          exact ⟨fun _ => hlt, fun _ => ⟨r - 1, by omega⟩⟩
        · simp only [target, hlt, ↓reduceIte, zero_add] at hev
          exact ⟨fun ho => absurd ho (Nat.not_odd_iff_even.mpr hev), fun h' => absurd h' hlt⟩
      obtain ⟨l0, hl0⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ l0) (if_neg hl0)
  have hlhs : (N n k : ℤ) * (2 : ℤ) ^ (2 * (n : ℕ)) =
      ∑ f : Fin k → Fin (2 * n),
        ∑ a : Fin (2 * n) → Bool,
          (∏ j : Fin n, sgn (a ⟨j.val, by omega⟩)) * (∏ i : Fin k, sgn (a (f i))) := by
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    simp [N, goalP]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun (_ : Fin k) (l : Fin (2 * n)) => sgn (a l))]
  simp

private lemma M_fourier (n k : ℕ+) :
    (M n k : ℤ) * (2 : ℤ) ^ (n : ℕ) =
      ∑ b : Fin n → Bool,
        (∏ j : Fin n, sgn (b j)) * (∑ j : Fin n, sgn (b j)) ^ (k : ℕ) := by
  let emb : Fin n → Fin (2 * n) := fun j => ⟨j.val, by omega⟩
  have hM_card : M n k =
      (Finset.univ.filter (fun g : Fin k → Fin n =>
        ∀ j : Fin n, Odd (Finset.univ.filter (fun i : Fin k => g i = j)).card)).card := by
    unfold M
    apply Finset.card_bij (fun f hf i => ⟨(f i).val, by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 i
      exact h1⟩)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hiff := (lamps_final_state_eq_iff n k f).mp hf.2
      intro j
      have hj := (hiff (emb j)).mpr j.isLt
      convert hj using 2
      ext i
      simp [emb, Fin.ext_iff]
    · intro f1 _ f2 _ h
      ext i
      exact congrArg (fun g => (g i).val) h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun i => emb (g i), ?_, by ext i; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => (g i).isLt, ?_⟩
      rw [lamps_final_state_eq_iff]
      intro j
      by_cases hlt : j.val < n
      · refine ⟨fun _ => hlt, fun _ => ?_⟩
        have hj := hg ⟨j.val, hlt⟩
        convert hj using 2
        ext i
        simp [emb, Fin.ext_iff]
      · refine ⟨fun ho => ?_, fun h' => absurd h' hlt⟩
        have hempty : Finset.univ.filter (fun i : Fin k => emb (g i) = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _ heq
          have : (g i).val = j.val := congrArg Fin.val heq
          have := (g i).isLt
          omega
        rw [hempty, Finset.card_empty] at ho
        exact absurd ho (by decide)
  let goalM : (Fin k → Fin n) → Prop :=
    fun g => ∀ j : Fin n, Odd (Finset.univ.filter (fun i : Fin k => g i = j)).card
  have hinner : ∀ g : Fin k → Fin n,
      (∑ b : Fin n → Bool, (∏ j : Fin n, sgn (b j)) * (∏ i : Fin k, sgn (b (g i)))) =
      if goalM g then (2 : ℤ) ^ (n : ℕ) else 0 := by
    intro g
    have hrew : ∀ b : Fin n → Bool,
        (∏ j : Fin n, sgn (b j)) * (∏ i : Fin k, sgn (b (g i))) =
        ∏ j : Fin n, sgn (b j) ^ (1 + (Finset.univ.filter (fun i : Fin k => g i = j)).card) := by
      intro b
      rw [prod_sgn_fiberwise g (fun j => sgn (b j)), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => by rw [pow_add, pow_one])
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun j b => sgn b ^ (1 + (Finset.univ.filter (fun i : Fin k => g i = j)).card))]
    simp_rw [sum_sgn_pow]
    by_cases hg : goalM g
    · rw [if_pos hg]
      have hall : ∀ j : Fin n, Even (1 + (Finset.univ.filter (fun i : Fin k => g i = j)).card) := by
        intro j
        obtain ⟨r, hr⟩ := hg j
        exact ⟨r + 1, by omega⟩
      calc ∏ j : Fin n, (if Even (1 + (Finset.univ.filter (fun i : Fin k => g i = j)).card) then (2 : ℤ) else 0)
          = ∏ _j : Fin n, (2 : ℤ) := Finset.prod_congr rfl (fun j _ => if_pos (hall j))
        _ = (2 : ℤ) ^ (n : ℕ) := by simp
    · rw [if_neg hg]
      have hex : ∃ j : Fin n, ¬ Even (1 + (Finset.univ.filter (fun i : Fin k => g i = j)).card) := by
        by_contra hall
        push_neg at hall
        apply hg
        intro j
        obtain ⟨r, hr⟩ := hall j
        exact ⟨r - 1, by omega⟩
      obtain ⟨j0, hj0⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0)
  have hlhs : (M n k : ℤ) * (2 : ℤ) ^ (n : ℕ) =
      ∑ g : Fin k → Fin n,
        ∑ b : Fin n → Bool, (∏ j : Fin n, sgn (b j)) * (∏ i : Fin k, sgn (b (g i))) := by
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    simp [hM_card, goalM]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun (_ : Fin k) (j : Fin n) => sgn (b j))]
  simp

private lemma N_eq_pow_mul_M (n k : ℕ+) (hnk : k ≥ n) :
    N n k = 2 ^ ((k : ℕ) - (n : ℕ)) * M n k := by
  let e : (Fin (2 * n) → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
    { toFun := fun a => (fun j => a ⟨j.val, by omega⟩, fun j => a ⟨j.val + n, by omega⟩)
      invFun := fun p l =>
        if h : l.val < n then p.1 ⟨l.val, h⟩ else p.2 ⟨l.val - n, by omega⟩
      left_inv := fun a => by
        ext l
        by_cases h : l.val < n
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun p => by
        apply Prod.ext
        · funext j
          simp [j.isLt]
        · funext j
          dsimp only
          rw [dif_neg (by omega)]
          exact congrArg p.2 (Fin.ext (by dsimp; omega)) }
  have hsum_split : ∀ a : Fin (2 * n) → Bool,
      (∑ l : Fin (2 * n), sgn (a l)) =
        ∑ j : Fin n, (sgn ((e a).1 j) + sgn ((e a).2 j)) := by
    intro a
    rw [Finset.sum_add_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin (2 * n) => l.val < n)]
    congr 1
    · apply Finset.sum_bij (fun l hl => (⟨l.val, (Finset.mem_filter.mp hl).2⟩ : Fin n))
      · intro _ _; exact Finset.mem_univ _
      · intro l1 _ l2 _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.val, by omega⟩, by simp [j.isLt], by ext; rfl⟩
      · intro l hl; simp [e]
    · apply Finset.sum_bij (fun l hl => (⟨l.val - n, by
        have hnl : ¬ l.val < n := (Finset.mem_filter.mp hl).2; omega⟩ : Fin n))
      · intro _ _; exact Finset.mem_univ _
      · intro l1 hl1 l2 hl2 h
        have h1 : ¬ l1.val < n := (Finset.mem_filter.mp hl1).2
        have h2 : ¬ l2.val < n := (Finset.mem_filter.mp hl2).2
        have hv : l1.val - n = l2.val - n := congrArg Fin.val h
        ext; omega
      · intro j _
        refine ⟨⟨j.val + n, by omega⟩, ?_, by ext; dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro l hl
        have hnl : ¬ l.val < n := (Finset.mem_filter.mp hl).2
        simp only [e, Equiv.coe_fn_mk]
        congr 2; ext; dsimp; omega
  let term : (Fin n → Bool) × (Fin n → Bool) → ℤ :=
    fun p => (∏ j : Fin n, sgn (p.1 j)) * (∑ j : Fin n, (sgn (p.1 j) + sgn (p.2 j))) ^ (k : ℕ)
  have hN_pair : (N n k : ℤ) * (2 : ℤ) ^ (2 * (n : ℕ)) = ∑ p : (Fin n → Bool) × (Fin n → Bool), term p := by
    rw [N_fourier]
    refine Fintype.sum_equiv e _ term (fun a => ?_)
    simp only [term, hsum_split a]
    rfl
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : (Fin n → Bool) × (Fin n → Bool) => p.1 = p.2)] at hN_pair
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) => p.1 = p.2), term p) =
      (2 : ℤ) ^ (k : ℕ) * ((M n k : ℤ) * (2 : ℤ) ^ (n : ℕ)) := by
    rw [M_fourier, Finset.mul_sum]
    apply Finset.sum_bij (fun p _ => p.1)
    · intro _ _; exact Finset.mem_univ _
    · intro p1 hp1 p2 hp2 h
      have h1 : p1.1 = p1.2 := (Finset.mem_filter.mp hp1).2
      have h2 : p2.1 = p2.2 := (Finset.mem_filter.mp hp2).2
      ext j
      · exact congrFun h j
      · rw [← h1, ← h2]; exact congrFun h j
    · intro b _
      exact ⟨(b, b), by simp, rfl⟩
    · intro p hp
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      simp only [term, ← heq]
      have h2s : (∑ j : Fin n, (sgn (p.1 j) + sgn (p.1 j))) = 2 * ∑ j : Fin n, sgn (p.1 j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [h2s, mul_pow]
      ring
  have hoff : (∑ p ∈ Finset.univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) => ¬ p.1 = p.2), term p) = 0 := by
    let diffSet : (Fin n → Bool) × (Fin n → Bool) → Finset (Fin n) :=
      fun p => Finset.univ.filter (fun j : Fin n => p.1 j ≠ p.2 j)
    have hne_nonempty : ∀ p : (Fin n → Bool) × (Fin n → Bool), p.1 ≠ p.2 → (diffSet p).Nonempty := by
      intro p hne
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      ext j
      by_contra hj
      have : j ∈ diffSet p := by simp [diffSet, hj]
      rw [hempty] at this
      exact Finset.notMem_empty j this
    let firstDiff : ∀ p ∈ Finset.univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) => ¬ p.1 = p.2), Fin n :=
      fun p hp => (diffSet p).min' (hne_nonempty p (Finset.mem_filter.mp hp).2)
    let g : ∀ p ∈ Finset.univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) => ¬ p.1 = p.2),
        (Fin n → Bool) × (Fin n → Bool) :=
      fun p hp =>
        let j0 := firstDiff p hp
        (Function.update p.1 j0 (!(p.1 j0)), Function.update p.2 j0 (!(p.2 j0)))
    have hdiff_eq : ∀ p hp, diffSet (g p hp) = diffSet p := by
      intro p hp
      ext j
      simp only [diffSet, g, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j = firstDiff p hp
      · subst hj
        simp only [Function.update_self, ne_eq, Bool.not_inj_iff]
      · simp [Function.update_of_ne hj]
    have hg_mem : ∀ p hp, g p hp ∈ Finset.univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) => ¬ p.1 = p.2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro heq
      have hempty : diffSet (g p hp) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        rw [heq]
        exact not_not.mpr rfl
      rw [hdiff_eq p hp] at hempty
      have hne := hne_nonempty p (Finset.mem_filter.mp hp).2
      rw [hempty] at hne
      exact Finset.not_nonempty_empty hne
    refine Finset.sum_involution g ?_ ?_ ?_ ?_
    · intro p hp
      have hj0_mem : firstDiff p hp ∈ diffSet p := Finset.min'_mem _ _
      have hj0_ne : p.1 (firstDiff p hp) ≠ p.2 (firstDiff p hp) := (Finset.mem_filter.mp hj0_mem).2
      have hsum_eq : (∑ j : Fin n, (sgn ((g p hp).1 j) + sgn ((g p hp).2 j))) =
          ∑ j : Fin n, (sgn (p.1 j) + sgn (p.2 j)) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hj : j = firstDiff p hp
        · subst hj
          dsimp only [g]
          rw [Function.update_self, Function.update_self, sgn_not, sgn_not]
          cases h1 : p.1 (firstDiff p hp) <;> cases h2 : p.2 (firstDiff p hp) <;> simp_all [sgn]
        · dsimp only [g]
          rw [Function.update_of_ne hj, Function.update_of_ne hj]
      have hprod_eq : (∏ j : Fin n, sgn ((g p hp).1 j)) = -(∏ j : Fin n, sgn (p.1 j)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (firstDiff p hp))]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => sgn (p.1 j)) (Finset.mem_univ (firstDiff p hp))]
        have hrest : (∏ j ∈ Finset.univ.erase (firstDiff p hp), sgn ((g p hp).1 j)) =
            ∏ j ∈ Finset.univ.erase (firstDiff p hp), sgn (p.1 j) := by
          refine Finset.prod_congr rfl (fun j hj => ?_)
          dsimp only [g]
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest]
        dsimp only [g]
        rw [Function.update_self, sgn_not]
        ring
      simp only [term, hsum_eq, hprod_eq]
      ring
    · intro p hp _ heq
      have h1 := congrFun (congrArg Prod.fst heq) (firstDiff p hp)
      dsimp only [g] at h1
      rw [Function.update_self] at h1
      cases h : p.1 (firstDiff p hp) <;> simp [h] at h1
    · intro p hp
      exact hg_mem p hp
    · intro p hp
      have hmin : firstDiff (g p hp) (hg_mem p hp) = firstDiff p hp := by
        simp only [firstDiff]
        congr 1
        exact hdiff_eq p hp
      apply Prod.ext
      · funext j
        dsimp only [g]
        rw [hmin]
        by_cases hj : j = firstDiff p hp
        · subst hj; simp
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      · funext j
        dsimp only [g]
        rw [hmin]
        by_cases hj : j = firstDiff p hp
        · subst hj; simp
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  rw [hdiag, hoff, add_zero] at hN_pair
  have hle : (n : ℕ) ≤ (k : ℕ) := hnk
  have hpow : (2 : ℤ) ^ (k : ℕ) * ((M n k : ℤ) * (2 : ℤ) ^ (n : ℕ)) =
      ((2 : ℤ) ^ ((k : ℕ) - (n : ℕ)) * (M n k : ℤ)) * (2 : ℤ) ^ (2 * (n : ℕ)) := by
    have hsplit : (2 : ℤ) ^ (k : ℕ) * (2 : ℤ) ^ (n : ℕ) =
        (2 : ℤ) ^ ((k : ℕ) - (n : ℕ)) * (2 : ℤ) ^ (2 * (n : ℕ)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    calc (2 : ℤ) ^ (k : ℕ) * ((M n k : ℤ) * (2 : ℤ) ^ (n : ℕ))
        = (M n k : ℤ) * ((2 : ℤ) ^ (k : ℕ) * (2 : ℤ) ^ (n : ℕ)) := by ring
      _ = (M n k : ℤ) * ((2 : ℤ) ^ ((k : ℕ) - (n : ℕ)) * (2 : ℤ) ^ (2 * (n : ℕ))) := by rw [hsplit]
      _ = ((2 : ℤ) ^ ((k : ℕ) - (n : ℕ)) * (M n k : ℤ)) * (2 : ℤ) ^ (2 * (n : ℕ)) := by ring
  rw [hpow] at hN_pair
  have h2ne : (2 : ℤ) ^ (2 * (n : ℕ)) ≠ 0 := by positivity
  have hZ : (N n k : ℤ) = (2 : ℤ) ^ ((k : ℕ) - (n : ℕ)) * (M n k : ℤ) :=
    mul_right_cancel₀ h2ne hN_pair
  exact_mod_cast hZ

private lemma M_pos (n k : ℕ+) (hnk' : Even (k - n)) : 0 < M n k := by
  obtain ⟨r, hr⟩ := hnk'
  have hr_val : ((k - n : ℕ+) : ℕ) = r.val + r.val := congrArg PNat.val hr
  have hr_pos : 1 ≤ r.val := r.2
  have hlt_nk : (n : ℕ) < (k : ℕ) := by
    by_contra hle
    have h1 : k - n = 1 := by
      apply PNat.eq
      simp only [PNat.sub_coe]
      split_ifs with h
      · exact absurd h hle
      · rfl
    rw [h1] at hr_val
    simp at hr_val
    omega
  have hn_pos : 0 < (n : ℕ) := n.2
  have hkn_even : (k : ℕ) - (n : ℕ) = r.val + r.val := by
    have hlt_pnat : n < k := hlt_nk
    have hsub : ((k - n : ℕ+) : ℕ) = (k : ℕ) - (n : ℕ) := by
      rw [PNat.sub_coe, if_pos hlt_pnat]
    omega
  let f0 : Fin k → Fin (2 * n) :=
    fun i => if h : i.val < n then ⟨i.val, by omega⟩ else ⟨0, by omega⟩
  unfold M
  rw [Finset.card_pos]
  refine ⟨f0, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · intro i
    show (f0 i).val < n.1
    dsimp [f0]
    split_ifs with hi
    · exact hi
    · exact n.2
  · rw [lamps_final_state_eq_iff]
    intro j
    by_cases hlt : j.val < n
    · refine ⟨fun _ => hlt, fun _ => ?_⟩
      by_cases hj0 : j.val = 0
      · have hfilt : Finset.univ.filter (fun i : Fin k => f0 i = j) =
            Finset.univ.filter (fun i : Fin k => i.val = 0 ∨ (n : ℕ) ≤ i.val) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f0]
          split_ifs with hi
          · constructor
            · intro heq
              left
              have hv : i.val = j.val := congrArg Fin.val heq
              omega
            · rintro (h0 | hge)
              · exact Fin.ext (by dsimp; omega)
              · exact absurd hge (by omega)
          · constructor
            · intro _; right; omega
            · intro _; exact Fin.ext (by dsimp; omega)
        rw [hfilt]
        have hcard : (Finset.univ.filter (fun i : Fin k => i.val = 0 ∨ (n : ℕ) ≤ i.val)).card =
            1 + ((k : ℕ) - (n : ℕ)) := by
          have hdisj : Disjoint
              (Finset.univ.filter (fun i : Fin k => i.val = 0))
              (Finset.univ.filter (fun i : Fin k => (n : ℕ) ≤ i.val)) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
            omega
          have hunion : Finset.univ.filter (fun i : Fin k => i.val = 0 ∨ (n : ℕ) ≤ i.val) =
              Finset.univ.filter (fun i : Fin k => i.val = 0) ∪
              Finset.univ.filter (fun i : Fin k => (n : ℕ) ≤ i.val) := by
            ext i; simp [Finset.mem_union, Finset.mem_filter]
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          have hc1 : (Finset.univ.filter (fun i : Fin k => i.val = 0)).card = 1 := by
            rw [Finset.card_eq_one]
            refine ⟨⟨0, k.2⟩, ?_⟩
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          have hc2 : (Finset.univ.filter (fun i : Fin k => (n : ℕ) ≤ i.val)).card = (k : ℕ) - (n : ℕ) := by
            have hbij : (Finset.univ.filter (fun i : Fin k => (n : ℕ) ≤ i.val)).card =
                (Finset.Ico (n : ℕ) (k : ℕ)).card := by
              apply Finset.card_bij (fun i _ => i.val)
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                simp only [Finset.mem_Ico]
                exact ⟨hi, i.isLt⟩
              · intro i1 _ i2 _ h; exact Fin.ext h
              · intro t ht
                simp only [Finset.mem_Ico] at ht
                exact ⟨⟨t, ht.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ht.1, rfl⟩
            rw [hbij, Nat.card_Ico]
          rw [hc1, hc2]
        rw [hcard]
        exact ⟨r.val, by omega⟩
      · have hfilt : Finset.univ.filter (fun i : Fin k => f0 i = j) = {⟨j.val, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, f0]
          split_ifs with hi
          · rfl
          · constructor
            · intro heq; dsimp at heq; omega
            · intro heq; omega
        rw [hfilt, Finset.card_singleton]
        exact ⟨0, by omega⟩
    · refine ⟨fun ho => ?_, fun h' => absurd h' hlt⟩
      have hempty : Finset.univ.filter (fun i : Fin k => f0 i = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ heq
        have hval := congrArg Fin.val heq
        dsimp [f0] at hval
        split_ifs at hval with hi
        · change i.val = j.val at hval; omega
        · change 0 = j.val at hval; omega
      rw [hempty, Finset.card_empty] at ho
      exact absurd ho (by decide)

/--
Let $n$ and $k$ be positive integers with $k \geq n$ and $k - n$ an even number. Let $2n$ lamps labelled $1$, $2$, ..., $2n$ be given, each of which can be either on or off. Initially all the lamps are off. We consider sequences of steps: at each step one of the lamps is switched (from on to off or from off to on). Let $N$ be the number of such sequences consisting of $k$ steps and resulting in the state where lamps $1$ through $n$ are all on, and lamps $n + 1$ through $2n$ are all off. Let $M$ be number of such sequences consisting of $k$ steps, resulting in the state where lamps $1$ through $n$ are all on, and lamps $n + 1$ through $2n$ are all off, but where none of the lamps $n + 1$ through $2n$ is ever switched on. Determine $\frac{N}{M}$.
-/
theorem imo_2008_p5 (n k : ℕ+) (hnk : k ≥ n) (hnk' : Even (k - n)) :
    N n k / M n k = imo_2008_p5_solution n k := by
  have hNM := N_eq_pow_mul_M n k hnk
  have hMpos := M_pos n k hnk'
  have hMne : (M n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
  rw [hNM]
  simp only [imo_2008_p5_solution, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel_right₀ _ hMne]
