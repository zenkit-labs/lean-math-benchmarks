import Mathlib

structure Boxes where
  (B1 B2 B3 B4 B5 B6 : ℕ)

def op11 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1 - 1, b2 + 2, b3, b4, b5, b6⟩

def op12 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2 - 1, b3 + 2, b4, b5, b6⟩

def op13 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2, b3 - 1, b4 + 2, b5, b6⟩

def op14 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2, b3, b4 - 1, b5 + 2, b6⟩

def op15 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2, b3, b4, b5 - 1, b6 + 2⟩

def op21 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1 - 1, b3, b2, b4, b5, b6⟩

def op22 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2 - 1, b4, b3, b5, b6⟩

def op23 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2, b3 - 1, b5, b4, b6⟩

def op24 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2, b3, b4 - 1, b6, b5⟩

inductive OP
  | op11 | op12 | op13 | op14 | op15 | op21 | op22 | op23 | op24

def apply_op : OP → (Boxes → Boxes)
  | OP.op11 => op11
  | OP.op12 => op12
  | OP.op13 => op13
  | OP.op14 => op14
  | OP.op15 => op15
  | OP.op21 => op21
  | OP.op22 => op22
  | OP.op23 => op23
  | OP.op24 => op24

def init : Boxes := ⟨1, 1, 1, 1, 1, 1⟩

abbrev imo_2010_p5_solution : Bool := true

private lemma foldl_comp_apply {α : Type*} (l : List (α → α)) (f : α → α) (x : α) :
    l.foldl (· ∘ ·) f x = f (l.foldl (· ∘ ·) id x) := by
  induction l generalizing f with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (f ∘ g), ih (id ∘ g)]
    rfl

private lemma foldl_comp_append {α : Type*} (l1 l2 : List (α → α)) (x : α) :
    (l1 ++ l2).foldl (· ∘ ·) id x = l1.foldl (· ∘ ·) id (l2.foldl (· ∘ ·) id x) := by
  rw [List.foldl_append, foldl_comp_apply]

private lemma replicate_op15 (m b : ℕ) :
    ((List.replicate m OP.op15).map apply_op).foldl (· ∘ ·) id ⟨0, 0, 0, 0, 0, b⟩ =
      ⟨0, 0, 0, 0, 0, b + 2 * m⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.map_cons, List.foldl_cons, foldl_comp_apply, ih]
    simp [apply_op, op15]
    omega

private lemma reach_any_even (N : ℕ) (hge : 6 ≤ N) (heven : 2 ∣ N) :
    ∃ seq : List OP, (seq.map apply_op).foldl (· ∘ ·) id init = ⟨0, 0, 0, 0, 0, N⟩ := by
  let prep : List OP := [OP.op15, OP.op15, OP.op15, OP.op24, OP.op15, OP.op23, OP.op22, OP.op21]
  refine ⟨List.replicate ((N - 6) / 2) OP.op15 ++ prep, ?_⟩
  rw [List.map_append, foldl_comp_append]
  have hprep : (prep.map apply_op).foldl (· ∘ ·) id init = ⟨0, 0, 0, 0, 0, 6⟩ := rfl
  rw [hprep, replicate_op15]
  obtain ⟨k, hk⟩ := heven
  have hN : 6 + 2 * ((N - 6) / 2) = N := by omega
  rw [hN]

/--
Each of the six boxes $B_1$, $B_2$, $B_3$, $B_4$, $B_5$, $B_6$ initially contains one coin. The following operations are allowed: Type 1) Choose a non-empty box $B_j$, $1\leq j \leq 5$, remove one coin from $B_j$ and add two coins to $B_{j+1}$; Type 2) Choose a non-empty box $B_k$, $1\leq k \leq 4$, remove one coin from $B_k$ and swap the contents (maybe empty) of the boxes $B_{k+1}$ and $B_{k+2}$. Determine if there exists a finite sequence of operations of the allowed types, such that the five boxes $B_1$, $B_2$, $B_3$, $B_4$, $B_5$ become empty, while box $B_6$ contains exactly $2010^{2010^{2010}}$ coins.
-/
theorem imo_2010_p5 : imo_2010_p5_solution = (∃ seq : List OP,
    (seq.map apply_op).foldl (· ∘ ·) id init = ⟨0, 0, 0, 0, 0, 2010 ^ (2010 ^ 2010)⟩) := by
  rw [eq_iff_iff]
  constructor
  · intro _
    have hpos : 1 ≤ 2010 ^ 2010 := Nat.one_le_pow 2010 2010 (by decide)
    have hge : 6 ≤ 2010 ^ (2010 ^ 2010) :=
      le_trans (by decide : 6 ≤ 2010 ^ 1) (Nat.pow_le_pow_right (by decide) hpos)
    have hne : 2010 ^ 2010 ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 1) hpos)
    have heven : 2 ∣ 2010 ^ (2010 ^ 2010) := dvd_pow (by decide : 2 ∣ 2010) hne
    exact reach_any_even (2010 ^ (2010 ^ 2010)) hge heven
  · intro _; rfl

private lemma nat_or_mod_two (a b : ℕ) : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
  have h := Nat.testBit_or a b 0
  simp only [Nat.testBit_zero] at h
  have h1 : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by omega)
  have h2 : a % 2 < 2 := Nat.mod_lt _ (by omega)
  have h3 : b % 2 < 2 := Nat.mod_lt _ (by omega)
  generalize (a ||| b) % 2 = x at h h1 ⊢
  generalize a % 2 = y at h h2 ⊢
  generalize b % 2 = z at h h3 ⊢
  interval_cases x <;> interval_cases y <;> interval_cases z <;> simp_all

private lemma nat_and_mod_two (a b : ℕ) : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
  have h := Nat.testBit_and a b 0
  simp only [Nat.testBit_zero] at h
  have h1 : (a &&& b) % 2 < 2 := Nat.mod_lt _ (by omega)
  have h2 : a % 2 < 2 := Nat.mod_lt _ (by omega)
  have h3 : b % 2 < 2 := Nat.mod_lt _ (by omega)
  generalize (a &&& b) % 2 = x at h h1 ⊢
  generalize a % 2 = y at h h2 ⊢
  generalize b % 2 = z at h h3 ⊢
  interval_cases x <;> interval_cases y <;> interval_cases z <;> simp_all

private lemma nat_add_eq_or_add_and : ∀ a b : ℕ, a + b = (a ||| b) + (a &&& b) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b
    by_cases ha : a = 0
    · subst ha; simp
    · have ha2 : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      have hrec := ih (a / 2) ha2 (b / 2)
      have hor : (a ||| b) = 2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2)) := by
        rw [← Nat.div_add_mod (a ||| b) 2, Nat.or_div_two, nat_or_mod_two]
      have hand : (a &&& b) = 2 * ((a / 2) &&& (b / 2)) + ((a % 2) &&& (b % 2)) := by
        rw [← Nat.div_add_mod (a &&& b) 2, Nat.and_div_two, nat_and_mod_two]
      have hbit : a % 2 + b % 2 = ((a % 2) ||| (b % 2)) + ((a % 2) &&& (b % 2)) := by
        have : a % 2 < 2 := Nat.mod_lt _ (by omega)
        have : b % 2 < 2 := Nat.mod_lt _ (by omega)
        interval_cases (a % 2) <;> interval_cases (b % 2) <;> decide
      omega

private lemma bv_add_eq_or_add_and (u v : BitVec 32) : u + v = (u ||| v) + (u &&& v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_and]
  rw [nat_add_eq_or_add_and u.toNat v.toNat]

private lemma bv_or_eq (u v : BitVec 32) : u ||| v = u + v - (u &&& v) := by
  have h := bv_add_eq_or_add_and u v
  exact eq_sub_of_add_eq h.symm

private lemma bv_not_eq (u : BitVec 32) : ~~~ u = (-1 : BitVec 32) - u := by
  have hor : u ||| ~~~ u = (-1 : BitVec 32) := by ext i; simp
  have hand : u &&& ~~~ u = (0 : BitVec 32) := by ext i; simp
  have h := bv_add_eq_or_add_and u (~~~ u)
  rw [hor, hand, add_zero] at h
  calc ~~~ u = u + ~~~ u - u := by ring
    _ = (-1 : BitVec 32) - u := by rw [h]

private lemma bv_xor_eq (u v : BitVec 32) : u ^^^ v = u + v - (2 : BitVec 32) * (u &&& v) := by
  have hor : (u ^^^ v) ||| (u &&& v) = u ||| v := by
    ext i; simp; cases u[i] <;> cases v[i] <;> decide
  have hand : (u ^^^ v) &&& (u &&& v) = (0 : BitVec 32) := by
    ext i; simp; cases u[i] <;> cases v[i] <;> decide
  have h := bv_add_eq_or_add_and (u ^^^ v) (u &&& v)
  rw [hor, hand, add_zero, bv_or_eq] at h
  calc u ^^^ v = (u ^^^ v) + (u &&& v) - (u &&& v) := by ring
    _ = u + v - (u &&& v) - (u &&& v) := by rw [h]
    _ = u + v - (2 : BitVec 32) * (u &&& v) := by ring

private lemma bv_and_not_eq (u v : BitVec 32) : u &&& ~~~ v = u - (u &&& v) := by
  have hor : (u &&& ~~~ v) ||| (u &&& v) = u := by
    ext i; simp; cases u[i] <;> cases v[i] <;> decide
  have hand : (u &&& ~~~ v) &&& (u &&& v) = (0 : BitVec 32) := by
    ext i; simp; cases u[i] <;> cases v[i] <;> decide
  have h := bv_add_eq_or_add_and (u &&& ~~~ v) (u &&& v)
  rw [hor, hand, add_zero] at h
  calc u &&& ~~~ v = (u &&& ~~~ v) + (u &&& v) - (u &&& v) := by ring
    _ = u - (u &&& v) := by rw [h]

/--
Let x,y be 32-bit bit-vectors. Prove the equivalence of the following two expressions: $7\cdot x-5\cdot y-2\cdot (x\oplus y)-6\cdot \lnot (x\land \lnot x)-5\cdot (x\lor y)-2\cdot \lnot (x\land y)-1\cdot (x\lor \lnot y)+4\cdot \lnot y-7\cdot \lnot (x\oplus y)+13\cdot \lnot (x\lor y)+21\cdot \lnot (x\lor \lnot y)+17\cdot (x\land y)$, $-5\cdot (x\land \lnot y)+1\cdot \lnot x$
-/
theorem mba_challenge_6f99807f (x y : BitVec 32) :  7#32 * x - 5#32 * y - 2#32 * (x ^^^ y) - 6#32 * ~~~(x &&& ~~~x) - 5#32 * (x ||| y) - 2#32 * ~~~(x &&& y) - 1#32 * (x ||| ~~~y) + 4#32 * ~~~y - 7#32 * ~~~(x ^^^ y) + 13#32 * ~~~(x ||| y) + 21#32 * ~~~(x ||| ~~~y) + 17#32 * (x &&& y) = -5#32 * (x &&& ~~~y) + 1#32 * ~~~x := by
  simp only [BitVec.and_not_self]
  rw [bv_not_eq (0 : BitVec 32), bv_not_eq (x &&& y), bv_not_eq (x ^^^ y), bv_not_eq (x ||| y),
      bv_not_eq (x ||| ~~~ y), bv_or_eq x (~~~ y), bv_or_eq x y, bv_xor_eq x y,
      bv_and_not_eq x y, bv_not_eq y, bv_not_eq x]
  change (7 : BitVec 32) * x - (5 : BitVec 32) * y - (2 : BitVec 32) * (x + y - 2 * (x &&& y)) -
    (6 : BitVec 32) * (-1 - 0) - (5 : BitVec 32) * (x + y - (x &&& y)) -
    (2 : BitVec 32) * (-1 - (x &&& y)) - (1 : BitVec 32) * (x + (-1 - y) - (x - (x &&& y))) +
    (4 : BitVec 32) * (-1 - y) - (7 : BitVec 32) * (-1 - (x + y - 2 * (x &&& y))) +
    (13 : BitVec 32) * (-1 - (x + y - (x &&& y))) +
    (21 : BitVec 32) * (-1 - (x + (-1 - y) - (x - (x &&& y)))) +
    (17 : BitVec 32) * (x &&& y) =
    -(5 : BitVec 32) * (x - (x &&& y)) + (1 : BitVec 32) * (-1 - x)
  ring
