import Mathlib

-- The set of valid coloring: each of the $k$ colors must be used to color exactly $q$ or $q+1$ cells
def validColorings (n k : ℕ) : Set (Matrix (Fin n) (Fin n) (Fin k)) :=
  let q : ℕ := ⌊ n^2 / k ⌋₊
  { M |
    ∀ c : Fin k, let cn := Finset.card {coor : Fin n × Fin n | M.uncurry coor = c}
    cn = q ∨ cn = q+1
  }

-- Definition of a snake on a fixed grid
structure Snake {n k : ℕ} (M : Matrix (Fin n) (Fin n) (Fin k)) where
  c : List (Fin n × Fin n)
  c_nodup : c.Nodup -- the cells must be different
  c_len : c.length = n
  c_adj : c.Chain' (fun (y₁,x₁) (y₂,x₂) ↦
    abs (x₁ - x₂ : ℤ) + abs (y₁ - y₂ : ℤ) = 1 ∧ -- the cells are adjacent
    M y₁ x₁ ≠ M y₂ x₂ -- and they have a different color
  )

-- Let $a(n)$ be the minimum $k$ such that a snake exists regardless of the method of coloring.
-- We are given k ≥ 1 among the main assumptions, so we will force k ≥ 1 here.
noncomputable
def a (n : ℕ) := sInf { k : ℕ | k ≥ 1 ∧ ∀ M ∈ validColorings n k, Nonempty (Snake M) }

namespace PB018

/-! ### Part 1: Upper bound (3k > n^2 → every valid coloring has a snake) -/

private def GAdj {n k : ℕ} (M : Matrix (Fin n) (Fin n) (Fin k))
    (u v : Fin n × Fin n) : Prop :=
  abs ((u.2 : ℤ) - (v.2 : ℤ)) + abs ((u.1 : ℤ) - (v.1 : ℤ)) = 1 ∧
  M u.1 u.2 ≠ M v.1 v.2

private lemma gAdj_symm {n k : ℕ} {M : Matrix (Fin n) (Fin n) (Fin k)}
    {u v : Fin n × Fin n} (h : GAdj M u v) : GAdj M v u := by
  refine ⟨?_, h.2.symm⟩
  have h1 : abs ((v.2 : ℤ) - (u.2 : ℤ)) = abs ((u.2 : ℤ) - (v.2 : ℤ)) := abs_sub_comm _ _
  have h2 : abs ((v.1 : ℤ) - (u.1 : ℤ)) = abs ((u.1 : ℤ) - (v.1 : ℤ)) := abs_sub_comm _ _
  linarith [h.1]

private def Reach {n k : ℕ} (M : Matrix (Fin n) (Fin n) (Fin k)) :
    Fin n × Fin n → Fin n × Fin n → Prop :=
  Relation.ReflTransGen (GAdj M)

private lemma reach_symm {n k : ℕ} {M : Matrix (Fin n) (Fin n) (Fin k)}
    {u v : Fin n × Fin n} (h : Reach M u v) : Reach M v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (gAdj_symm hab) ih

private lemma chain'_take {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α) (m : ℕ), l.IsChain R → (l.take m).IsChain R := by
  intro l
  induction l with
  | nil => intro m _; simp only [List.take_nil]; exact List.IsChain.nil
  | cons a tl ih =>
    intro m hc
    cases m with
    | zero => exact List.IsChain.nil
    | succ m =>
      cases tl with
      | nil => simp only [List.take_succ_cons, List.take_nil]; exact List.IsChain.singleton a
      | cons b tl' =>
        cases m with
        | zero => simp only [List.take_succ_cons, List.take_zero]; exact List.IsChain.singleton a
        | succ m' =>
          rw [List.isChain_cons_cons] at hc
          rw [List.take_succ_cons, List.take_succ_cons, List.isChain_cons_cons]
          exact ⟨hc.1, by rw [← List.take_succ_cons]; exact ih (m' + 1) hc.2⟩

private lemma exists_nodup_chain_of_reach {n k : ℕ} {M : Matrix (Fin n) (Fin n) (Fin k)}
    {u v : Fin n × Fin n} (h : Reach M u v) :
    ∃ L : List (Fin n × Fin n), L.Nodup ∧ L.IsChain (GAdj M) ∧
      L.head? = some u ∧ L.getLast? = some v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[v], by simp, List.IsChain.singleton v, rfl, rfl⟩
  | @head a b hab _ ih =>
    obtain ⟨L, hnd, hch, hhead, hlast⟩ := ih
    classical
    by_cases ha : a ∈ L
    · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem ha
      have hnd2 : (a :: L₂).Nodup := (List.nodup_append.mp hnd).2.1
      have hch2 : (a :: L₂).IsChain (GAdj M) := (List.isChain_append.mp hch).2.1
      have hlast2 : (a :: L₂).getLast? = some v := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a L₂)] at hlast
        exact hlast
      exact ⟨a :: L₂, hnd2, hch2, rfl, hlast2⟩
    · cases L with
      | nil => simp at hhead
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        rcases hhead with rfl
        refine ⟨a :: x :: xs, List.nodup_cons.mpr ⟨ha, hnd⟩,
          List.isChain_cons_cons.mpr ⟨hab, hch⟩, rfl, ?_⟩
        simpa [List.getLast?_cons_cons] using hlast

private lemma chain'_coord_bound {n k : ℕ} {M : Matrix (Fin n) (Fin n) (Fin k)} :
    ∀ (L : List (Fin n × Fin n)) (u v : Fin n × Fin n),
      L.IsChain (GAdj M) → L.head? = some u → L.getLast? = some v →
      abs ((v.1 : ℤ) - (u.1 : ℤ)) ≤ (L.length - 1 : ℕ) ∧
      abs ((v.2 : ℤ) - (u.2 : ℤ)) ≤ (L.length - 1 : ℕ) := by
  intro L
  induction L with
  | nil => intro _ _ _ hh; simp at hh
  | cons a tl ih =>
    intro u v hch hh hl
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl; simp
    | cons b xs =>
      rw [List.isChain_cons_cons] at hch
      have hl' : (b :: xs).getLast? = some v := by
        simpa [List.getLast?_cons_cons] using hl
      obtain ⟨h1, h2⟩ := ih b v hch.2 rfl hl'
      have hstep := hch.1.1
      have hs1 : abs ((b.1 : ℤ) - (a.1 : ℤ)) ≤ 1 := by
        have := abs_nonneg ((a.2 : ℤ) - (b.2 : ℤ))
        have := abs_sub_comm (a.1 : ℤ) (b.1 : ℤ)
        linarith
      have hs2 : abs ((b.2 : ℤ) - (a.2 : ℤ)) ≤ 1 := by
        have := abs_nonneg ((a.1 : ℤ) - (b.1 : ℤ))
        have := abs_sub_comm (a.2 : ℤ) (b.2 : ℤ)
        linarith
      have hlen : ((a :: b :: xs).length - 1 : ℕ) = ((b :: xs).length - 1 : ℕ) + 1 := by simp
      rw [hlen]; push_cast
      constructor
      · calc abs ((v.1 : ℤ) - (a.1 : ℤ))
            = abs (((v.1 : ℤ) - (b.1 : ℤ)) + ((b.1 : ℤ) - (a.1 : ℤ))) := by ring_nf
          _ ≤ abs ((v.1 : ℤ) - (b.1 : ℤ)) + abs ((b.1 : ℤ) - (a.1 : ℤ)) := abs_add_le _ _
          _ ≤ ((b :: xs).length - 1 : ℕ) + 1 := by linarith
      · calc abs ((v.2 : ℤ) - (a.2 : ℤ))
            = abs (((v.2 : ℤ) - (b.2 : ℤ)) + ((b.2 : ℤ) - (a.2 : ℤ))) := by ring_nf
          _ ≤ abs ((v.2 : ℤ) - (b.2 : ℤ)) + abs ((b.2 : ℤ) - (a.2 : ℤ)) := abs_add_le _ _
          _ ≤ ((b :: xs).length - 1 : ℕ) + 1 := by linarith

private lemma no_reach_opposite_rows {n k : ℕ} {M : Matrix (Fin n) (Fin n) (Fin k)}
    (hno : IsEmpty (Snake M)) {u v : Fin n × Fin n}
    (hu : u.1.1 = 0) (hv : v.1.1 = n - 1) : ¬ Reach M u v := by
  intro hr
  obtain ⟨L, hnd, hch, hh, hl⟩ := exists_nodup_chain_of_reach hr
  have h1 := (chain'_coord_bound L u v hch hh hl).1
  have hdiff : abs ((v.1 : ℤ) - (u.1 : ℤ)) = (n - 1 : ℕ) := by
    rw [hu, hv]; simp
  have hlen : n ≤ L.length := by
    have hLne : L.length ≥ 1 := by cases L <;> simp at hh ⊢
    have : ((n - 1 : ℕ) : ℤ) ≤ ((L.length - 1 : ℕ) : ℤ) := by linarith
    have hnat : n - 1 ≤ L.length - 1 := by exact_mod_cast this
    omega
  refine hno.false ⟨L.take n, hnd.take, by rw [List.length_take, Nat.min_eq_left hlen], ?_⟩
  exact chain'_take L n hch

private lemma no_reach_opposite_cols {n k : ℕ} {M : Matrix (Fin n) (Fin n) (Fin k)}
    (hno : IsEmpty (Snake M)) {u v : Fin n × Fin n}
    (hu : u.2.1 = 0) (hv : v.2.1 = n - 1) : ¬ Reach M u v := by
  intro hr
  obtain ⟨L, hnd, hch, hh, hl⟩ := exists_nodup_chain_of_reach hr
  have h2 := (chain'_coord_bound L u v hch hh hl).2
  have hdiff : abs ((v.2 : ℤ) - (u.2 : ℤ)) = (n - 1 : ℕ) := by
    rw [hu, hv]; simp
  have hlen : n ≤ L.length := by
    have hLne : L.length ≥ 1 := by cases L <;> simp at hh ⊢
    have : ((n - 1 : ℕ) : ℤ) ≤ ((L.length - 1 : ℕ) : ℤ) := by linarith
    have hnat : n - 1 ≤ L.length - 1 := by exact_mod_cast this
    omega
  refine hno.false ⟨L.take n, hnd.take, by rw [List.length_take, Nat.min_eq_left hlen], ?_⟩
  exact chain'_take L n hch

private def e01b (a b : Fin 3) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 0)

private def e01 (a b : Fin 3) : ZMod 2 :=
  if e01b a b then 1 else 0

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_telescope (m : ℕ) (g : ℕ → ZMod 2) :
    ∑ i ∈ Finset.range m, (g i + g (i + 1)) = g 0 + g m := by
  induction m with
  | zero => simp [zmod2_add_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h : g 0 + g m + (g m + g (m + 1)) = g 0 + (g m + g m) + g (m + 1) := by ring
    rw [h, zmod2_add_self, add_zero]

private lemma e01_on_01 {a b : Fin 3} (ha : a ≠ 2) (hb : b ≠ 2) :
    e01 a b = (if a = 1 then (1 : ZMod 2) else 0) + (if b = 1 then (1 : ZMod 2) else 0) := by
  fin_cases a <;> fin_cases b <;> (simp_all [e01, e01b]; try decide)

private lemma zmod2_sum4_ne_zero (x1 x2 x3 x4 : Bool) :
    (if x1 then (1 : ZMod 2) else 0) + (if x2 then 1 else 0) +
    (if x3 then 1 else 0) + (if x4 then 1 else 0) ≠ 0 →
    xor (xor x1 x2) (xor x3 x4) = true := by
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> decide

private def sqConnOk (la lb lc ld : Fin 3) : Bool :=
  !(xor (xor (e01b la lb) (e01b lc ld)) (xor (e01b la lc) (e01b lb ld))) ||
  ((la != lb && lb != ld && ld != lc) ||
   (lb != ld && ld != lc && lc != la) ||
   (ld != lc && lc != la && la != lb) ||
   (lc != la && la != lb && lb != ld))

private lemma sqConnOk_all :
    (List.finRange 3).all (fun la => (List.finRange 3).all (fun lb =>
    (List.finRange 3).all (fun lc => (List.finRange 3).all (fun ld =>
      sqConnOk la lb lc ld)))) = true := rfl

private lemma sperner_square_conn_bool (la lb lc ld : Fin 3)
    (h : xor (xor (e01b la lb) (e01b lc ld)) (xor (e01b la lc) (e01b lb ld)) = true) :
    (la ≠ lb ∧ lb ≠ ld ∧ ld ≠ lc) ∨
    (lb ≠ ld ∧ ld ≠ lc ∧ lc ≠ la) ∨
    (ld ≠ lc ∧ lc ≠ la ∧ la ≠ lb) ∨
    (lc ≠ la ∧ la ≠ lb ∧ lb ≠ ld) := by
  have h1 := List.all_eq_true.mp sqConnOk_all la (List.mem_finRange la)
  have h2 := List.all_eq_true.mp h1 lb (List.mem_finRange lb)
  have h3 := List.all_eq_true.mp h2 lc (List.mem_finRange lc)
  have h4 := List.all_eq_true.mp h3 ld (List.mem_finRange ld)
  unfold sqConnOk at h4
  rw [h] at h4
  simpa [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, and_assoc, or_assoc] using h4

private lemma sperner_square_conn (la lb lc ld : Fin 3)
    (h : e01 la lb + e01 lc ld + e01 la lc + e01 lb ld ≠ 0) :
    (la ≠ lb ∧ lb ≠ ld ∧ ld ≠ lc) ∨
    (lb ≠ ld ∧ ld ≠ lc ∧ lc ≠ la) ∨
    (ld ≠ lc ∧ lc ≠ la ∧ la ≠ lb) ∨
    (lc ≠ la ∧ la ≠ lb ∧ lb ≠ ld) :=
  sperner_square_conn_bool la lb lc ld (zmod2_sum4_ne_zero _ _ _ _ h)

private lemma discrete_sperner_2d {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Fin n → Fin 3)
    (htop : ∀ j : Fin n, f ⟨0, by omega⟩ j ≠ 2)
    (hbot : ∀ j : Fin n, f ⟨n - 1, by omega⟩ j = 2)
    (hleft : ∀ i : Fin n, f i ⟨0, by omega⟩ ≠ 1)
    (hright : ∀ i : Fin n, f i ⟨n - 1, by omega⟩ ≠ 0)
    (htl : f ⟨0, by omega⟩ ⟨0, by omega⟩ = 0)
    (htr : f ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 1) :
    ∃ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n),
      let a := f ⟨i, by omega⟩ ⟨j, by omega⟩
      let b := f ⟨i, by omega⟩ ⟨j + 1, hj⟩
      let c := f ⟨i + 1, hi⟩ ⟨j, by omega⟩
      let d := f ⟨i + 1, hi⟩ ⟨j + 1, hj⟩
      e01 a b + e01 c d + e01 a c + e01 b d ≠ 0 := by
  let H : ℕ → ZMod 2 := fun i =>
    if hi : i < n then
      ∑ j ∈ Finset.range (n - 1),
        if hj : j + 1 < n then e01 (f ⟨i, hi⟩ ⟨j, by omega⟩) (f ⟨i, hi⟩ ⟨j + 1, hj⟩) else 0
    else 0
  let V : ℕ → ZMod 2 := fun j =>
    if hj : j < n then
      ∑ i ∈ Finset.range (n - 1),
        if hi : i + 1 < n then e01 (f ⟨i, by omega⟩ ⟨j, hj⟩) (f ⟨i + 1, hi⟩ ⟨j, hj⟩) else 0
    else 0
  let Q : ℕ → ℕ → ZMod 2 := fun i j =>
    if hi : i + 1 < n then
      if hj : j + 1 < n then
        e01 (f ⟨i, by omega⟩ ⟨j, by omega⟩) (f ⟨i, by omega⟩ ⟨j + 1, hj⟩) +
        e01 (f ⟨i + 1, hi⟩ ⟨j, by omega⟩) (f ⟨i + 1, hi⟩ ⟨j + 1, hj⟩) +
        e01 (f ⟨i, by omega⟩ ⟨j, by omega⟩) (f ⟨i + 1, hi⟩ ⟨j, by omega⟩) +
        e01 (f ⟨i, by omega⟩ ⟨j + 1, hj⟩) (f ⟨i + 1, hi⟩ ⟨j + 1, hj⟩)
      else 0
    else 0
  have hsumQ : ∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - 1), Q i j =
      (H 0 + H (n - 1)) + (V 0 + V (n - 1)) := by
    let vertPair : ℕ → ℕ → ZMod 2 := fun i j =>
      if hi : i + 1 < n then
        if hj : j + 1 < n then
          e01 (f ⟨i, by omega⟩ ⟨j, by omega⟩) (f ⟨i + 1, hi⟩ ⟨j, by omega⟩) +
          e01 (f ⟨i, by omega⟩ ⟨j + 1, hj⟩) (f ⟨i + 1, hi⟩ ⟨j + 1, hj⟩)
        else 0
      else 0
    have hsplit : ∀ i ∈ Finset.range (n - 1),
        ∑ j ∈ Finset.range (n - 1), Q i j =
        (H i + H (i + 1)) + ∑ j ∈ Finset.range (n - 1), vertPair i j := by
      intro i hi
      have hi' : i + 1 < n := by have := Finset.mem_range.mp hi; omega
      have h1 : H i + H (i + 1) = ∑ j ∈ Finset.range (n - 1),
          if hj : j + 1 < n then
            e01 (f ⟨i, by omega⟩ ⟨j, by omega⟩) (f ⟨i, by omega⟩ ⟨j + 1, hj⟩) +
            e01 (f ⟨i + 1, hi'⟩ ⟨j, by omega⟩) (f ⟨i + 1, hi'⟩ ⟨j + 1, hj⟩)
          else 0 := by
        dsimp only [H]
        rw [dif_pos (by omega : i < n), dif_pos hi', ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> simp
      rw [h1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j + 1 < n := by have := Finset.mem_range.mp hj; omega
      dsimp only [Q, vertPair]
      rw [dif_pos hi', dif_pos hj', dif_pos hj', dif_pos hi', dif_pos hj']
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, zmod2_telescope (n - 1) H]
    congr 1
    rw [Finset.sum_comm]
    have hV : ∑ j ∈ Finset.range (n - 1), (V j + V (j + 1)) = V 0 + V (n - 1) :=
      zmod2_telescope (n - 1) V
    rw [← hV]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j + 1 < n := by have := Finset.mem_range.mp hj; omega
    dsimp only [V]
    rw [dif_pos (by omega : j < n), dif_pos hj', ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    have hi' : i + 1 < n := by have := Finset.mem_range.mp hi; omega
    dsimp only [vertPair]
    rw [dif_pos hi', dif_pos hj', dif_pos hi', dif_pos hi']
  have hH0 : H 0 = 1 := by
    dsimp only [H]
    rw [dif_pos (by omega)]
    let g : ℕ → ZMod 2 := fun j =>
      if hj : j < n then (if f ⟨0, by omega⟩ ⟨j, hj⟩ = 1 then 1 else 0) else 0
    have hterm : ∀ j ∈ Finset.range (n - 1),
        (if hj : j + 1 < n then e01 (f ⟨0, by omega⟩ ⟨j, by omega⟩) (f ⟨0, by omega⟩ ⟨j + 1, hj⟩) else 0) =
        g j + g (j + 1) := by
      intro j hj
      have hj' : j + 1 < n := by have := Finset.mem_range.mp hj; omega
      rw [dif_pos hj']
      dsimp only [g]
      rw [dif_pos (by omega : j < n), dif_pos hj']
      exact e01_on_01 (htop ⟨j, by omega⟩) (htop ⟨j + 1, hj'⟩)
    rw [Finset.sum_congr rfl hterm, zmod2_telescope (n - 1) g]
    dsimp only [g]
    rw [dif_pos (by omega), dif_pos (by omega), htl, htr]
    decide
  have hHbot : H (n - 1) = 0 := by
    dsimp only [H]
    rw [dif_pos (by omega)]
    apply Finset.sum_eq_zero; intro j hj
    have hj' : j + 1 < n := by have := Finset.mem_range.mp hj; omega
    rw [dif_pos hj', hbot, hbot]; decide
  have hV0 : V 0 = 0 := by
    dsimp only [V]
    rw [dif_pos (by omega)]
    apply Finset.sum_eq_zero; intro i hi
    have hi' : i + 1 < n := by have := Finset.mem_range.mp hi; omega
    rw [dif_pos hi']
    have h1 := hleft ⟨i, by omega⟩
    have h2 := hleft ⟨i + 1, hi'⟩
    simp [e01, e01b, h1, h2]
  have hVright : V (n - 1) = 0 := by
    dsimp only [V]
    rw [dif_pos (by omega)]
    apply Finset.sum_eq_zero; intro i hi
    have hi' : i + 1 < n := by have := Finset.mem_range.mp hi; omega
    rw [dif_pos hi']
    have h1 := hright ⟨i, by omega⟩
    have h2 := hright ⟨i + 1, hi'⟩
    simp [e01, e01b, h1, h2]
  have hne : ∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - 1), Q i j ≠ 0 := by
    rw [hsumQ, hH0, hHbot, hV0, hVright]
    decide
  by_contra hall
  push_neg at hall
  apply hne
  apply Finset.sum_eq_zero; intro i hi
  apply Finset.sum_eq_zero; intro j hj
  have hi' : i + 1 < n := by have := Finset.mem_range.mp hi; omega
  have hj' : j + 1 < n := by have := Finset.mem_range.mp hj; omega
  dsimp only [Q]
  rw [dif_pos hi', dif_pos hj']
  exact not_ne_iff.mp (hall i j hi' hj')

private lemma upper_bound (n : ℕ) (hn : n ≥ 5) (k : ℕ) (hk : n^2 < 3 * k) :
    ∀ M ∈ validColorings n k, Nonempty (Snake M) := by
  intro M hM
  classical
  by_contra hno_ne
  have hno : IsEmpty (Snake M) := not_nonempty_iff.mp hno_ne
  -- Color counts are at most 3
  have hk_pos : 0 < k := by omega
  have hq_le : ⌊n ^ 2 / k⌋₊ ≤ 2 := by
    simp only [Nat.floor_nat, id_eq]
    have : n ^ 2 / k < 3 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have hcol_le : ∀ c : Fin k, (Finset.univ.filter (fun p : Fin n × Fin n => M.uncurry p = c)).card ≤ 3 := by
    intro c
    have hc := hM c
    change ({coor : Fin n × Fin n | M.uncurry coor = c} : Finset _).card = ⌊n ^ 2 / k⌋₊ ∨
           ({coor : Fin n × Fin n | M.uncurry coor = c} : Finset _).card = ⌊n ^ 2 / k⌋₊ + 1 at hc
    rcases hc with h1 | h2 <;> omega
  -- Define 3-coloring label from reachability to row 0 and col 0
  let A : Fin n × Fin n → Prop := fun x => ∃ u : Fin n × Fin n, u.1.1 = 0 ∧ Reach M u x
  let C : Fin n × Fin n → Prop := fun x => ∃ u : Fin n × Fin n, u.2.1 = 0 ∧ Reach M u x
  let f : Fin n → Fin n → Fin 3 := fun r c =>
    if A (r, c) then (if C (r, c) then 0 else 1) else 2
  have htop : ∀ j : Fin n, f ⟨0, by omega⟩ j ≠ 2 := by
    intro j
    have hA : A (⟨0, by omega⟩, j) := ⟨(⟨0, by omega⟩, j), rfl, Relation.ReflTransGen.refl⟩
    dsimp only [f]; rw [if_pos hA]; split_ifs <;> decide
  have hbot : ∀ j : Fin n, f ⟨n - 1, by omega⟩ j = 2 := by
    intro j
    have hnotA : ¬ A (⟨n - 1, by omega⟩, j) := by
      rintro ⟨u, hu, hr⟩
      exact no_reach_opposite_rows hno hu rfl hr
    dsimp only [f]; rw [if_neg hnotA]
  have hleft : ∀ i : Fin n, f i ⟨0, by omega⟩ ≠ 1 := by
    intro i
    have hC : C (i, ⟨0, by omega⟩) := ⟨(i, ⟨0, by omega⟩), rfl, Relation.ReflTransGen.refl⟩
    dsimp only [f]; rw [if_pos hC]; split_ifs <;> decide
  have hright : ∀ i : Fin n, f i ⟨n - 1, by omega⟩ ≠ 0 := by
    intro i
    have hnotC : ¬ C (i, ⟨n - 1, by omega⟩) := by
      rintro ⟨u, hu, hr⟩
      exact no_reach_opposite_cols hno hu rfl hr
    dsimp only [f]; rw [if_neg hnotC]; split_ifs <;> decide
  have htl : f ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
    have hA : A (⟨0, by omega⟩, ⟨0, by omega⟩) := ⟨_, rfl, Relation.ReflTransGen.refl⟩
    have hC : C (⟨0, by omega⟩, ⟨0, by omega⟩) := ⟨_, rfl, Relation.ReflTransGen.refl⟩
    dsimp only [f]; rw [if_pos hA, if_pos hC]
  have htr : f ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 1 := by
    have hA : A (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := ⟨_, rfl, Relation.ReflTransGen.refl⟩
    have hnotC : ¬ C (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
      rintro ⟨u, hu, hr⟩; exact no_reach_opposite_cols hno hu rfl hr
    dsimp only [f]; rw [if_pos hA, if_neg hnotC]
  -- Adjacent cells with distinct f-labels must have the same M-color
  have hadj_same : ∀ u v : Fin n × Fin n,
      abs ((u.2 : ℤ) - (v.2 : ℤ)) + abs ((u.1 : ℤ) - (v.1 : ℤ)) = 1 →
      f u.1 u.2 ≠ f v.1 v.2 → M u.1 u.2 = M v.1 v.2 := by
    intro u v hdist hne
    by_contra hMne
    have hG : GAdj M u v := ⟨hdist, hMne⟩
    have hAiff : A u ↔ A v := by
      constructor
      · rintro ⟨w, hw, hr⟩; exact ⟨w, hw, Relation.ReflTransGen.tail hr hG⟩
      · rintro ⟨w, hw, hr⟩; exact ⟨w, hw, Relation.ReflTransGen.tail hr (gAdj_symm hG)⟩
    have hCiff : C u ↔ C v := by
      constructor
      · rintro ⟨w, hw, hr⟩; exact ⟨w, hw, Relation.ReflTransGen.tail hr hG⟩
      · rintro ⟨w, hw, hr⟩; exact ⟨w, hw, Relation.ReflTransGen.tail hr (gAdj_symm hG)⟩
    apply hne
    dsimp only [f]
    simp only [hAiff, hCiff]
  -- Apply 2D discrete Sperner
  obtain ⟨i, j, hi, hj, hsq⟩ := discrete_sperner_2d (by omega) f htop hbot hleft hright htl htr
  let pa : Fin n × Fin n := (⟨i, by omega⟩, ⟨j, by omega⟩)
  let pb : Fin n × Fin n := (⟨i, by omega⟩, ⟨j + 1, hj⟩)
  let pc : Fin n × Fin n := (⟨i + 1, hi⟩, ⟨j, by omega⟩)
  let pd : Fin n × Fin n := (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)
  have hab : abs ((pa.2 : ℤ) - (pb.2 : ℤ)) + abs ((pa.1 : ℤ) - (pb.1 : ℤ)) = 1 := by
    dsimp [pa, pb]; simp [abs_of_neg]
  have hbd : abs ((pb.2 : ℤ) - (pd.2 : ℤ)) + abs ((pb.1 : ℤ) - (pd.1 : ℤ)) = 1 := by
    dsimp [pb, pd]; simp [abs_of_neg]
  have hdc : abs ((pd.2 : ℤ) - (pc.2 : ℤ)) + abs ((pd.1 : ℤ) - (pc.1 : ℤ)) = 1 := by
    dsimp [pd, pc]; simp
  have hca : abs ((pc.2 : ℤ) - (pa.2 : ℤ)) + abs ((pc.1 : ℤ) - (pa.1 : ℤ)) = 1 := by
    dsimp [pc, pa]; simp
  have hconn := sperner_square_conn (f pa.1 pa.2) (f pb.1 pb.2) (f pc.1 pc.2) (f pd.1 pd.2) hsq
  have hsame : M pb.1 pb.2 = M pa.1 pa.2 ∧ M pc.1 pc.2 = M pa.1 pa.2 ∧ M pd.1 pd.2 = M pa.1 pa.2 := by
    rcases hconn with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have e1 := hadj_same pa pb hab h1
      have e2 := hadj_same pb pd hbd h2
      have e3 := hadj_same pd pc hdc h3
      exact ⟨e1.symm, (e1.trans e2 |>.trans e3).symm, (e1.trans e2).symm⟩
    · have e1 := hadj_same pb pd hbd h1
      have e2 := hadj_same pd pc hdc h2
      have e3 := hadj_same pc pa hca h3
      exact ⟨e1.trans e2 |>.trans e3, e3, e2.trans e3⟩
    · have e1 := hadj_same pd pc hdc h1
      have e2 := hadj_same pc pa hca h2
      have e3 := hadj_same pa pb hab h3
      exact ⟨e3.symm, e2, e1.trans e2⟩
    · have e1 := hadj_same pc pa hca h1
      have e2 := hadj_same pa pb hab h2
      have e3 := hadj_same pb pd hbd h3
      exact ⟨e2.symm, e1, (e2.trans e3).symm⟩
  let S4 : Finset (Fin n × Fin n) := {pa, pb, pc, pd}
  have hcard4 : S4.card = 4 := by
    have h1 : pa ≠ pb := fun h => by have := congrArg (fun p => p.2.1) h; dsimp [pa, pb] at this; omega
    have h2 : pa ≠ pc := fun h => by have := congrArg (fun p => p.1.1) h; dsimp [pa, pc] at this; omega
    have h3 : pa ≠ pd := fun h => by have := congrArg (fun p => p.1.1) h; dsimp [pa, pd] at this; omega
    have h4 : pb ≠ pc := fun h => by have := congrArg (fun p => p.1.1) h; dsimp [pb, pc] at this; omega
    have h5 : pb ≠ pd := fun h => by have := congrArg (fun p => p.1.1) h; dsimp [pb, pd] at this; omega
    have h6 : pc ≠ pd := fun h => by have := congrArg (fun p => p.2.1) h; dsimp [pc, pd] at this; omega
    simp [S4, h1, h2, h3, h4, h5, h6]
  have hsub : S4 ⊆ Finset.univ.filter (fun p : Fin n × Fin n => M.uncurry p = M pa.1 pa.2) := by
    intro p hp
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.uncurry]
    rcases hp with rfl | rfl | rfl | rfl
    · rfl
    · exact hsame.1
    · exact hsame.2.1
    · exact hsame.2.2
  have hle := Finset.card_le_card hsub
  have hle3 := hcol_le (M pa.1 pa.2)
  omega

/-! ### Part 2: Master region certificate lemma -/

private lemma no_snake_of_region_partition {n k : ℕ} {α : Type*} [DecidableEq α]
    (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) (Fin k))
    (reg : Fin n × Fin n → α)
    (hwall : ∀ u v : Fin n × Fin n,
      abs ((u.2 : ℤ) - (v.2 : ℤ)) + abs ((u.1 : ℤ) - (v.1 : ℤ)) = 1 →
      reg u ≠ reg v → M u.1 u.2 = M v.1 v.2)
    (hsz : ∀ r : α, (Finset.univ.filter (fun u : Fin n × Fin n => reg u = r)).card < n) :
    IsEmpty (Snake M) := by
  refine ⟨fun s => ?_⟩
  have hne : s.c ≠ [] := by intro h; have := s.c_len; simp [h] at this; omega
  obtain ⟨u₀, tl, hc_eq⟩ := List.exists_cons_of_ne_nil hne
  have hsame_reg : ∀ L : List (Fin n × Fin n), ∀ a : Fin n × Fin n,
      (a :: L).IsChain (fun (y₁, x₁) (y₂, x₂) ↦
        abs ((x₁ : ℤ) - (x₂ : ℤ)) + abs ((y₁ : ℤ) - (y₂ : ℤ)) = 1 ∧ M y₁ x₁ ≠ M y₂ x₂) →
      ∀ u ∈ a :: L, reg u = reg a := by
    intro L
    induction L with
    | nil => intro a _ u hu; simp at hu; subst hu; rfl
    | cons b xs ih =>
      intro a hch u hu
      rw [List.isChain_cons_cons] at hch
      have hba : reg b = reg a := by
        by_contra hne_reg
        exact hch.1.2 (hwall a b hch.1.1 (Ne.symm hne_reg))
      rw [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · rfl
      · exact (ih b hch.2 u hu').trans hba
  have hsub : s.c.toFinset ⊆ Finset.univ.filter (fun u : Fin n × Fin n => reg u = reg u₀) := by
    intro u hu
    rw [List.mem_toFinset] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hch := s.c_adj
    rw [hc_eq] at hch hu
    exact hsame_reg tl u₀ hch u hu
  have hcard1 : s.c.toFinset.card = n := by
    rw [List.toFinset_card_of_nodup s.c_nodup, s.c_len]
  have hcard2 := Finset.card_le_card hsub
  have hlt := hsz (reg u₀)
  omega

/-! ### Part 3: General rectangular cut construction & 4-2-1 bin packing -/

private lemma exists_le_sum_eq {k : ℕ} (B : Fin k → ℕ) (S : ℕ) (hS : S ≤ ∑ c : Fin k, B c) :
    ∃ f : Fin k → ℕ, (∀ c, f c ≤ B c) ∧ ∑ c : Fin k, f c = S := by
  induction k generalizing S with
  | zero =>
    simp at hS; subst hS; exact ⟨Fin.elim0, fun c => Fin.elim0 c, by simp⟩
  | succ k ih =>
    let B' : Fin k → ℕ := fun i => B i.castSucc
    have hsum : ∑ c : Fin (k + 1), B c = (∑ i : Fin k, B' i) + B (Fin.last k) :=
      Fin.sum_univ_castSucc B
    let x := min S (B (Fin.last k))
    have hS' : S - x ≤ ∑ i : Fin k, B' i := by omega
    obtain ⟨f', hf'le, hf'sum⟩ := ih B' (S - x) hS'
    let f : Fin (k + 1) → ℕ := Fin.snoc f' x
    refine ⟨f, ?_, ?_⟩
    · intro c
      refine Fin.lastCases ?_ ?_ c
      · simp [f, x]
      · intro i; simpa [f, B'] using hf'le i
    · rw [Fin.sum_univ_castSucc]
      simp only [f, Fin.snoc_castSucc, Fin.snoc_last, hf'sum]
      omega

private lemma exists_fun_fiber_card {A k : ℕ} (cnt : Fin k → ℕ) (hsum : ∑ c : Fin k, cnt c = A) :
    ∃ col : Fin A → Fin k,
      ∀ c : Fin k, (Finset.univ.filter (fun x : Fin A => col x = c)).card = cnt c := by
  have hcard : Fintype.card (Σ c : Fin k, Fin (cnt c)) = A := by
    rw [Fintype.card_sigma]
    simpa using hsum
  let e : Fin A ≃ (Σ c : Fin k, Fin (cnt c)) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun x => (e x).1, ?_⟩
  intro c
  have hbij : (Finset.univ : Finset (Fin (cnt c))).card =
      (Finset.univ.filter (fun x : Fin A => (e x).1 = c)).card := by
    apply Finset.card_bij (fun (y : Fin (cnt c)) _ => e.symm ⟨c, y⟩)
    · intro y _; simp
    · intro y₁ _ y₂ _ h
      have h' := e.symm.injective h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
    · intro x hx
      have h1 : (e x).1 = c := (Finset.mem_filter.mp hx).2
      refine ⟨h1 ▸ (e x).2, Finset.mem_univ _, ?_⟩
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact Sigma.ext h1.symm (by cases h1; rfl)
  rw [← hbij]; simp

private lemma pack_4_2_1 {A D F k q r : ℕ} (_hk : 1 ≤ k) (hr : r < k)
    (htot : 4 * A + 2 * D + F = k * q + r)
    (hcap4 : A ≤ r * ((q + 1) / 4) + (k - r) * (q / 4))
    (hodd : (if (q + 1) % 2 = 1 then r else 0) + (if q % 2 = 1 then k - r else 0) ≤ F) :
    ∃ (col4 : Fin A → Fin k) (col2 : Fin D → Fin k) (col1 : Fin F → Fin k),
      ∀ c : Fin k,
        4 * (Finset.univ.filter (fun x => col4 x = c)).card +
        2 * (Finset.univ.filter (fun x => col2 x = c)).card +
        (Finset.univ.filter (fun x => col1 x = c)).card =
        if c.1 < r then q + 1 else q := by
  let cap : Fin k → ℕ := fun c => if c.1 < r then q + 1 else q
  have hcard_lt : (Finset.univ.filter (fun c : Fin k => c.1 < r)).card = r := by
    have heq : Finset.univ.filter (fun c : Fin k => c.1 < r) =
        (Finset.range r).attach.image (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin k)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      exact ⟨fun h => ⟨c.1, h, rfl⟩, fun ⟨x, hx, h⟩ => by cases h; exact hx⟩
    rw [heq, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa using congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
  have hcard_ge : (Finset.univ.filter (fun c : Fin k => ¬ c.1 < r)).card = k - r := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (p := fun c => c.1 < r)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hsum_ite : ∀ (a b : ℕ), ∑ c : Fin k, (if c.1 < r then a else b) = r * a + (k - r) * b := by
    intro a b
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt, hcard_ge]
    simp
  have hsum_cap : ∑ c : Fin k, cap c = 4 * A + 2 * D + F := by
    dsimp only [cap]
    rw [hsum_ite (q + 1) q]
    have : r * (q + 1) + (k - r) * q = k * q + r := by
      have : r + (k - r) = k := by omega
      calc r * (q + 1) + (k - r) * q = (r + (k - r)) * q + r := by ring
        _ = k * q + r := by rw [this]
    omega
  have hsum_div4 : ∑ c : Fin k, (cap c / 4) = r * ((q + 1) / 4) + (k - r) * (q / 4) := by
    have : ∀ c : Fin k, cap c / 4 = if c.1 < r then (q + 1) / 4 else q / 4 := by
      intro c; dsimp only [cap]; split_ifs <;> rfl
    simp_rw [this]
    exact hsum_ite _ _
  obtain ⟨n4, hn4_le, hn4_sum⟩ := exists_le_sum_eq (fun c => cap c / 4) A (by rw [hsum_div4]; exact hcap4)
  let n1_odd : Fin k → ℕ := fun c => cap c % 2
  have hsum_odd : ∑ c : Fin k, n1_odd c =
      (if (q + 1) % 2 = 1 then r else 0) + (if q % 2 = 1 then k - r else 0) := by
    have : ∀ c : Fin k, n1_odd c = if c.1 < r then (q + 1) % 2 else q % 2 := by
      intro c; dsimp only [n1_odd, cap]; split_ifs <;> rfl
    simp_rw [this]
    rw [hsum_ite]
    have h1 : (q + 1) % 2 = 0 ∨ (q + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have h2 : q % 2 = 0 ∨ q % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  let rem2 : Fin k → ℕ := fun c => (cap c - 4 * n4 c) / 2
  have hrem2_eq : ∀ c : Fin k, 4 * n4 c + 2 * rem2 c + n1_odd c = cap c := by
    intro c
    have h1 : 4 * n4 c ≤ cap c := by have := hn4_le c; omega
    dsimp only [rem2, n1_odd]
    omega
  have hsum_rem2 : 2 * ∑ c : Fin k, rem2 c = 2 * D + (F - ∑ c : Fin k, n1_odd c) := by
    have htot' : ∑ c : Fin k, (4 * n4 c + 2 * rem2 c + n1_odd c) = ∑ c : Fin k, cap c :=
      Finset.sum_congr rfl (fun c _ => hrem2_eq c)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hn4_sum, hsum_cap] at htot'
    omega
  have hD_le : D ≤ ∑ c : Fin k, rem2 c := by omega
  obtain ⟨n2, hn2_le, hn2_sum⟩ := exists_le_sum_eq rem2 D hD_le
  let n1 : Fin k → ℕ := fun c => cap c - 4 * n4 c - 2 * n2 c
  have hcap_split : ∀ c : Fin k, 4 * n4 c + 2 * n2 c + n1 c = cap c := by
    intro c
    have h1 := hrem2_eq c
    have h2 := hn2_le c
    dsimp only [n1]; omega
  have hn1_sum : ∑ c : Fin k, n1 c = F := by
    have htot' : ∑ c : Fin k, (4 * n4 c + 2 * n2 c + n1 c) = ∑ c : Fin k, cap c :=
      Finset.sum_congr rfl (fun c _ => hcap_split c)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hn4_sum, hn2_sum, hsum_cap] at htot'
    omega
  obtain ⟨col4, hcol4⟩ := exists_fun_fiber_card n4 hn4_sum
  obtain ⟨col2, hcol2⟩ := exists_fun_fiber_card n2 hn2_sum
  obtain ⟨col1, hcol1⟩ := exists_fun_fiber_card n1 hn1_sum
  refine ⟨col4, col2, col1, ?_⟩
  intro c
  rw [hcol4 c, hcol2 c, hcol1 c]
  exact hcap_split c

-- 1D disjoint cut partition of Fin n into t + 1 intervals with t disjoint cut pairs {cut j, cut j + 1}
private def cutEnd (n t j : ℕ) : ℕ :=
  if 2 * (t + 1) ≤ n then
    j * (n / (t + 1)) + min j (n % (t + 1))
  else
    if j = 0 then 0 else if j ≤ t then 2 * j - 1 else n

private lemma cutEnd_zero (n t : ℕ) : cutEnd n t 0 = 0 := by
  unfold cutEnd; by_cases h : 2 * (t + 1) ≤ n <;> simp [h]

private lemma cutEnd_last {n t : ℕ} (_h2t : 2 * t ≤ n) : cutEnd n t (t + 1) = n := by
  unfold cutEnd
  by_cases h : 2 * (t + 1) ≤ n
  · rw [if_pos h]
    have hmod : n % (t + 1) ≤ t + 1 := le_of_lt (Nat.mod_lt n (by omega))
    rw [min_eq_right hmod, Nat.mul_comm, Nat.div_add_mod']
  · rw [if_neg h, if_neg (by omega), if_neg (by omega)]

private lemma cutEnd_step_ge {n t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ n) (j : ℕ) (hj : j ≤ t) :
    (if j = 0 ∨ j = t then 1 else 2) ≤ cutEnd n t (j + 1) - cutEnd n t j := by
  unfold cutEnd
  by_cases h1 : 2 * (t + 1) ≤ n
  · rw [if_pos h1, if_pos h1]
    have hdiv : 2 ≤ n / (t + 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hmul : (j + 1) * (n / (t + 1)) = j * (n / (t + 1)) + n / (t + 1) := by ring
    have hmin : min j (n % (t + 1)) ≤ min (j + 1) (n % (t + 1)) := by omega
    split_ifs <;> omega
  · rw [if_neg h1, if_neg h1]
    by_cases hj0 : j = 0
    · subst hj0; simp only [true_or, ↓reduceIte, zero_add, Nat.one_ne_zero, ht]; omega
    · by_cases hjt : j = t
      · subst hjt; simp only [or_true, ↓reduceIte, hj0, le_refl]
        rw [if_neg (by omega), if_neg (by omega)]; omega
      · have hnot : ¬ (j = 0 ∨ j = t) := fun h => h.elim hj0 hjt
        rw [if_neg hnot, if_neg (by omega), if_pos (by omega), if_neg hj0, if_pos (by omega)]
        omega

private lemma cutEnd_step_le {n t : ℕ} (h2t : 2 * t ≤ n) (j : ℕ) (hj : j ≤ t) :
    cutEnd n t (j + 1) - cutEnd n t j ≤ max 2 ((n + t) / (t + 1)) := by
  unfold cutEnd
  by_cases h1 : 2 * (t + 1) ≤ n
  · rw [if_pos h1, if_pos h1]
    have hmul : (j + 1) * (n / (t + 1)) = j * (n / (t + 1)) + n / (t + 1) := by ring
    have hmin_step : min (j + 1) (n % (t + 1)) =
        min j (n % (t + 1)) + if j < n % (t + 1) then 1 else 0 := by
      split_ifs <;> omega
    have hstep : (j + 1) * (n / (t + 1)) + min (j + 1) (n % (t + 1)) -
        (j * (n / (t + 1)) + min j (n % (t + 1))) =
        n / (t + 1) + if j < n % (t + 1) then 1 else 0 := by
      rw [hmul, hmin_step]
      have hsub_add : ∀ a b c d : ℕ, (a + b) + (c + d) - (a + c) = b + d := fun a b c d => by omega
      exact hsub_add _ _ _ _
    rw [hstep]
    have hdiv := Nat.div_add_mod n (t + 1)
    have hmod := Nat.mod_lt n (by omega : 0 < t + 1)
    have hceil : n / (t + 1) + (if j < n % (t + 1) then 1 else 0) ≤ (n + t) / (t + 1) := by
      split_ifs with hj'
      · have hpos : 1 ≤ n % (t + 1) := by omega
        have : (n / (t + 1) + 1) * (t + 1) ≤ n + t := by
          calc (n / (t + 1) + 1) * (t + 1) = (t + 1) * (n / (t + 1)) + (t + 1) := by ring
            _ ≤ (t + 1) * (n / (t + 1)) + n % (t + 1) + t := by omega
            _ = n + t := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr this
      · exact Nat.div_le_div_right (by omega)
    omega
  · rw [if_neg h1, if_neg h1]
    by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte, zero_add, Nat.one_ne_zero]
      by_cases h1t : 1 ≤ t
      · rw [if_pos h1t]; omega
      · rw [if_neg h1t]; omega
    · by_cases hjt : j = t
      · subst hjt; rw [if_neg (by omega), if_neg (by omega), if_neg hj0, if_pos le_rfl]; omega
      · rw [if_neg (by omega), if_pos (by omega), if_neg hj0, if_pos (by omega)]; omega

private lemma cutEnd_mono {n t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ n) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ t + 1) : cutEnd n t a ≤ cutEnd n t b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Nat.succ_eq_add_one] at hb ⊢
    have h1 := ih (by omega)
    have h2 := cutEnd_step_ge ht h2t m (by omega)
    split_ifs at h2 <;> omega

private lemma cutEnd_strict {n t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ n) {a b : ℕ}
    (hab : a < b) (hb : b ≤ t + 1) : cutEnd n t a < cutEnd n t b := by
  have h1 := cutEnd_step_ge ht h2t a (by omega)
  have h2 := cutEnd_mono ht h2t (show a + 1 ≤ b by omega) hb
  split_ifs at h1 <;> omega

-- 1D classification of Fin n into cut slots (t pairs) and free slots (n - 2t elements)
private inductive Slot1D (t f : ℕ)
  | cutLo (j : Fin t)
  | cutHi (j : Fin t)
  | free (i : Fin f)
  deriving DecidableEq

private lemma cut1D_structure {n t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ n) :
    ∃ (blk : Fin n → Fin (t + 1)) (slot : Fin n → Slot1D t (n - 2 * t)),
      Function.Bijective slot ∧
      (∀ b : Fin (t + 1), (Finset.univ.filter (fun x : Fin n => blk x = b)).card ≤ max 2 ((n + t) / (t + 1))) ∧
      (∀ (x y : Fin n), x.1 + 1 = y.1 → blk x ≠ blk y →
        ∃ j : Fin t, slot x = Slot1D.cutLo j ∧ slot y = Slot1D.cutHi j) := by
  classical
  let cutPos : Fin t → ℕ := fun j => cutEnd n t (j.1 + 1) - 1
  have hcut_lo : ∀ j : Fin t, cutPos j + 1 = cutEnd n t (j.1 + 1) := by
    intro j
    have h1 := cutEnd_step_ge ht h2t 0 (by omega)
    simp only [true_or, ↓reduceIte, zero_add] at h1
    have h2 := cutEnd_mono ht h2t (show 1 ≤ j.1 + 1 by omega) (by omega)
    have h0 := cutEnd_zero n t
    dsimp only [cutPos]; omega
  have hcut_lt : ∀ j : Fin t, cutPos j + 1 < n := by
    intro j
    rw [hcut_lo j]
    calc cutEnd n t (j.1 + 1) < cutEnd n t (t + 1) := cutEnd_strict ht h2t (by omega) le_rfl
      _ = n := cutEnd_last h2t
  have hcut_sep : ∀ j₁ j₂ : Fin t, j₁.1 < j₂.1 → cutPos j₁ + 2 ≤ cutPos j₂ := by
    intro j₁ j₂ hlt
    have h1 := cutEnd_step_ge ht h2t (j₁.1 + 1) (by omega)
    have h2 := cutEnd_mono ht h2t (show j₁.1 + 2 ≤ j₂.1 + 1 by omega) (by omega)
    have hlo1 := hcut_lo j₁
    have hlo2 := hcut_lo j₂
    have hmid : ¬ (j₁.1 + 1 = 0 ∨ j₁.1 + 1 = t) := by omega
    rw [if_neg hmid, show j₁.1 + 1 + 1 = j₁.1 + 2 by omega] at h1
    omega
  -- Define blk x = unique b with cutEnd n t b ≤ x < cutEnd n t (b + 1)
  have hex_blk : ∀ x : Fin n, ∃ b : Fin (t + 1), cutEnd n t b.1 ≤ x.1 ∧ x.1 < cutEnd n t (b.1 + 1) := by
    intro x
    have hex : ∃ b, x.1 < cutEnd n t (b + 1) := ⟨t, by rw [cutEnd_last h2t]; exact x.2⟩
    let b := Nat.find hex
    have hb_spec : x.1 < cutEnd n t (b + 1) := Nat.find_spec hex
    have hb_le : b ≤ t := Nat.find_min' hex (by rw [cutEnd_last h2t]; exact x.2)
    have hb_ge : cutEnd n t b ≤ x.1 := by
      by_cases hb0 : b = 0
      · rw [hb0, cutEnd_zero]; exact Nat.zero_le _
      · have hmin := Nat.find_min hex (m := b - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hmin
        omega
    exact ⟨⟨b, by omega⟩, hb_ge, hb_spec⟩
  let blk : Fin n → Fin (t + 1) := fun x => Classical.choose (hex_blk x)
  have hblk_spec : ∀ x : Fin n, cutEnd n t (blk x).1 ≤ x.1 ∧ x.1 < cutEnd n t ((blk x).1 + 1) :=
    fun x => Classical.choose_spec (hex_blk x)
  have hblk_uniq : ∀ (x : Fin n) (b : Fin (t + 1)),
      cutEnd n t b.1 ≤ x.1 → x.1 < cutEnd n t (b.1 + 1) → blk x = b := by
    intro x b h1 h2
    have h3 := hblk_spec x
    ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := cutEnd_mono ht h2t (show (blk x).1 + 1 ≤ b.1 by omega) (by omega)
      omega
    · have := cutEnd_mono ht h2t (show b.1 + 1 ≤ (blk x).1 by omega) (by omega)
      omega
  -- Define the set of cut-pair cells and the bijection to Slot1D
  let isCutLo : Fin n → Prop := fun x => ∃ j : Fin t, x.1 = cutPos j
  let isCutHi : Fin n → Prop := fun x => ∃ j : Fin t, x.1 = cutPos j + 1
  let cutSet : Finset (Fin n) := Finset.univ.filter (fun x => isCutLo x ∨ isCutHi x)
  let freeSet : Finset (Fin n) := Finset.univ \ cutSet
  have hcutSet_card : cutSet.card = 2 * t := by
    let loImg : Finset (Fin n) := Finset.univ.image (fun j : Fin t => (⟨cutPos j, by have := hcut_lt j; omega⟩ : Fin n))
    let hiImg : Finset (Fin n) := Finset.univ.image (fun j : Fin t => (⟨cutPos j + 1, hcut_lt j⟩ : Fin n))
    have hdisj : Disjoint loImg hiImg := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j₂, _, h2⟩ := Finset.mem_image.mp hx2
      have hv : cutPos j₂ + 1 = cutPos j₁ := congrArg Fin.val h2
      by_cases hlt : j₁.1 < j₂.1
      · have := hcut_sep j₁ j₂ hlt; omega
      · by_cases hgt : j₂.1 < j₁.1
        · have := hcut_sep j₂ j₁ hgt; omega
        · have : j₁ = j₂ := Fin.ext (by omega); subst this; omega
    have hunion : cutSet = loImg ∪ hiImg := by
      ext x
      simp only [cutSet, loImg, hiImg, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, isCutLo, isCutHi]
      constructor
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · left; exact ⟨j, Fin.ext hj.symm⟩
        · right; exact ⟨j, Fin.ext hj.symm⟩
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · left; exact ⟨j, rfl⟩
        · right; exact ⟨j, rfl⟩
    have hlo_inj : Function.Injective (fun j : Fin t => (⟨cutPos j, by have := hcut_lt j; omega⟩ : Fin n)) := by
      intro j₁ j₂ h
      have hv : cutPos j₁ = cutPos j₂ := congrArg Fin.val h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := hcut_sep j₁ j₂ hlt; omega
      · have := hcut_sep j₂ j₁ hgt; omega
    have hhi_inj : Function.Injective (fun j : Fin t => (⟨cutPos j + 1, hcut_lt j⟩ : Fin n)) := by
      intro j₁ j₂ h
      have hv : cutPos j₁ + 1 = cutPos j₂ + 1 := congrArg Fin.val h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := hcut_sep j₁ j₂ hlt; omega
      · have := hcut_sep j₂ j₁ hgt; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hlo_inj,
        Finset.card_image_of_injective _ hhi_inj, Finset.card_univ, Fintype.card_fin]
    omega
  have hfree_card : freeSet.card = n - 2 * t := by
    dsimp only [freeSet]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcutSet_card]
  let eFree : {x : Fin n // x ∈ freeSet} ≃ Fin (n - 2 * t) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfree_card])
  let slot : Fin n → Slot1D t (n - 2 * t) := fun x =>
    if hlo : isCutLo x then Slot1D.cutLo (Classical.choose hlo)
    else if hhi : isCutHi x then Slot1D.cutHi (Classical.choose hhi)
    else Slot1D.free (eFree ⟨x, by
      simp only [freeSet, cutSet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
      exact fun h => h.elim hlo hhi⟩)
  have hcutPos_inj : Function.Injective cutPos := by
    intro j₁ j₂ hv
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hcut_sep j₁ j₂ hlt; omega
    · have := hcut_sep j₂ j₁ hgt; omega
  have hnot_both : ∀ x : Fin n, ¬ (isCutLo x ∧ isCutHi x) := by
    rintro x ⟨⟨j₁, h1⟩, ⟨j₂, h2⟩⟩
    by_cases hlt : j₁.1 < j₂.1
    · have := hcut_sep j₁ j₂ hlt; omega
    · by_cases hgt : j₂.1 < j₁.1
      · have := hcut_sep j₂ j₁ hgt; omega
      · have : j₁ = j₂ := Fin.ext (by omega); subst this; omega
  refine ⟨blk, slot, ?_, ?_, ?_⟩
  · -- Bijectivity of slot
    constructor
    · intro x y hxy
      dsimp only [slot] at hxy
      by_cases hx1 : isCutLo x <;> by_cases hy1 : isCutLo y
      · rw [dif_pos hx1, dif_pos hy1] at hxy
        have hj := Slot1D.cutLo.inj hxy
        have h1 := Classical.choose_spec hx1
        have h2 := Classical.choose_spec hy1
        exact Fin.ext (by rw [h1, h2, hj])
      · rw [dif_pos hx1, dif_neg hy1] at hxy
        by_cases hy2 : isCutHi y
        · rw [dif_pos hy2] at hxy; cases hxy
        · rw [dif_neg hy2] at hxy; cases hxy
      · rw [dif_neg hx1, dif_pos hy1] at hxy
        by_cases hx2 : isCutHi x
        · rw [dif_pos hx2] at hxy; cases hxy
        · rw [dif_neg hx2] at hxy; cases hxy
      · rw [dif_neg hx1, dif_neg hy1] at hxy
        by_cases hx2 : isCutHi x <;> by_cases hy2 : isCutHi y
        · rw [dif_pos hx2, dif_pos hy2] at hxy
          have hj := Slot1D.cutHi.inj hxy
          have h1 := Classical.choose_spec hx2
          have h2 := Classical.choose_spec hy2
          exact Fin.ext (by rw [h1, h2, hj])
        · rw [dif_pos hx2, dif_neg hy2] at hxy; cases hxy
        · rw [dif_neg hx2, dif_pos hy2] at hxy; cases hxy
        · rw [dif_neg hx2, dif_neg hy2] at hxy
          have hf := Slot1D.free.inj hxy
          have := congrArg Subtype.val (eFree.injective hf)
          simpa using this
    · intro s
      cases s with
      | cutLo j =>
        let x : Fin n := ⟨cutPos j, by have := hcut_lt j; omega⟩
        have hx : isCutLo x := ⟨j, rfl⟩
        refine ⟨x, ?_⟩
        dsimp only [slot]; rw [dif_pos hx]
        congr 1; exact hcutPos_inj (Classical.choose_spec hx).symm
      | cutHi j =>
        let x : Fin n := ⟨cutPos j + 1, hcut_lt j⟩
        have hxhi : isCutHi x := ⟨j, rfl⟩
        have hxlo : ¬ isCutLo x := fun h => hnot_both x ⟨h, hxhi⟩
        refine ⟨x, ?_⟩
        dsimp only [slot]; rw [dif_neg hxlo, dif_pos hxhi]
        congr 1
        have := Classical.choose_spec hxhi
        exact hcutPos_inj (by dsimp [x] at this; omega)
      | free i =>
        let p := eFree.symm i
        have hp : p.1 ∈ freeSet := p.2
        have hnotlo : ¬ isCutLo p.1 := fun h =>
          (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
        have hnothi : ¬ isCutHi p.1 := fun h =>
          (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
        refine ⟨p.1, ?_⟩
        dsimp only [slot]; rw [dif_neg hnotlo, dif_neg hnothi]
        simp [p]
  · -- Block size bound
    intro b
    have hsub : Finset.univ.filter (fun x : Fin n => blk x = b) ⊆
        (Finset.Ico (cutEnd n t b.1) (cutEnd n t (b.1 + 1))).attach.image
          (fun m => (⟨m.1, by
            have := (Finset.mem_Ico.mp m.2).2
            have := cutEnd_mono ht h2t (show b.1 + 1 ≤ t + 1 by omega) le_rfl
            have := cutEnd_last h2t
            omega⟩ : Fin n)) := by
      intro x hx
      have hxb : blk x = b := (Finset.mem_filter.mp hx).2
      have hsp := hblk_spec x
      rw [hxb] at hsp
      simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Ico, true_and]
      exact ⟨x.1, hsp, rfl⟩
    calc (Finset.univ.filter (fun x : Fin n => blk x = b)).card
        ≤ ((Finset.Ico (cutEnd n t b.1) (cutEnd n t (b.1 + 1))).attach.image _).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Ico (cutEnd n t b.1) (cutEnd n t (b.1 + 1))).attach.card := Finset.card_image_le
      _ = cutEnd n t (b.1 + 1) - cutEnd n t b.1 := by simp [Nat.card_Ico]
      _ ≤ max 2 ((n + t) / (t + 1)) := cutEnd_step_le h2t b.1 (by omega)
  · -- Boundary transition hits cutLo j / cutHi j
    intro x y hxy hne
    have hx := hblk_spec x
    have hy := hblk_spec y
    have hlt : (blk x).1 < (blk y).1 := by
      by_contra hge; push_neg at hge
      have hgt : (blk y).1 < (blk x).1 := lt_of_le_of_ne hge (fun h => hne (Fin.ext h.symm))
      have := cutEnd_mono ht h2t (show (blk y).1 + 1 ≤ (blk x).1 by omega) (by omega)
      omega
    have hle_y : cutEnd n t ((blk x).1 + 1) ≤ y.1 :=
      le_trans (cutEnd_mono ht h2t (show (blk x).1 + 1 ≤ (blk y).1 by omega) (by omega)) hy.1
    have hxeq : x.1 = cutEnd n t ((blk x).1 + 1) - 1 := by omega
    have hyeq : y.1 = cutEnd n t ((blk x).1 + 1) := by omega
    have hbx_lt : (blk x).1 < t := by omega
    let j : Fin t := ⟨(blk x).1, hbx_lt⟩
    have hxlo : isCutLo x := ⟨j, hxeq⟩
    have hyhi : isCutHi y := ⟨j, by dsimp [cutPos, j]; have := hcut_lo j; omega⟩
    have hylo : ¬ isCutLo y := fun h => hnot_both y ⟨h, hyhi⟩
    refine ⟨j, ?_, ?_⟩
    · dsimp only [slot]; rw [dif_pos hxlo]
      congr 1; exact hcutPos_inj (by rw [← Classical.choose_spec hxlo, hxeq])
    · dsimp only [slot]; rw [dif_neg hylo, dif_pos hyhi]
      congr 1
      have hspec : y.1 = cutPos (Classical.choose hyhi) + 1 := Classical.choose_spec hyhi
      have hlo : cutPos j + 1 = cutEnd n t ((blk x).1 + 1) := hcut_lo j
      exact hcutPos_inj (by omega)

-- Combine 1D cut structures in rows and columns + 4-2-1 packing into a snake-free valid coloring
private lemma lower_bound_rect {n k t₁ t₂ : ℕ} (hn : 5 ≤ n) (hk : 1 ≤ k)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (h2t₁ : 2 * t₁ ≤ n) (h2t₂ : 2 * t₂ ≤ n)
    (harea : max 2 ((n + t₁) / (t₁ + 1)) * max 2 ((n + t₂) / (t₂ + 1)) < n)
    (hcap4 : t₁ * t₂ ≤ (n^2 % k) * ((n^2 / k + 1) / 4) + (k - n^2 % k) * ((n^2 / k) / 4))
    (hodd : (if (n^2 / k + 1) % 2 = 1 then n^2 % k else 0) +
            (if (n^2 / k) % 2 = 1 then k - n^2 % k else 0) ≤ (n - 2 * t₁) * (n - 2 * t₂)) :
    ∃ M ∈ validColorings n k, IsEmpty (Snake M) := by
  classical
  obtain ⟨blk₁, slot₁, hbij₁, hsz₁, htr₁⟩ := cut1D_structure ht₁ h2t₁
  obtain ⟨blk₂, slot₂, hbij₂, hsz₂, htr₂⟩ := cut1D_structure ht₂ h2t₂
  let f₁ := n - 2 * t₁
  let f₂ := n - 2 * t₂
  let A := t₁ * t₂
  let D := t₁ * f₂ + f₁ * t₂
  let F := f₁ * f₂
  let q := n^2 / k
  let r := n^2 % k
  have hr : r < k := Nat.mod_lt _ (by omega)
  have htot_n : 4 * A + 2 * D + F = n ^ 2 := by
    have h1 : 2 * t₁ + f₁ = n := by omega
    have h2 : 2 * t₂ + f₂ = n := by omega
    calc 4 * A + 2 * D + F
        = (2 * t₁ + f₁) * (2 * t₂ + f₂) := by dsimp [A, D, F]; ring
      _ = n * n := by rw [h1, h2]
      _ = n ^ 2 := by ring
  have htot : 4 * A + 2 * D + F = k * q + r := by
    rw [htot_n]; exact (Nat.div_add_mod (n ^ 2) k).symm
  obtain ⟨col4, col2, col1, hpack⟩ := pack_4_2_1 hk hr htot hcap4 hodd
  let e4 : Fin t₁ × Fin t₂ ≃ Fin A := finProdFinEquiv
  let e2 : (Fin t₁ × Fin f₂) ⊕ (Fin f₁ × Fin t₂) ≃ Fin D :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let e1 : Fin f₁ × Fin f₂ ≃ Fin F := finProdFinEquiv
  let colOfSlot : Slot1D t₁ f₁ → Slot1D t₂ f₂ → Fin k := fun s₁ s₂ =>
    match s₁, s₂ with
    | .cutLo i, .cutLo j => col4 (e4 (i, j))
    | .cutLo i, .cutHi j => col4 (e4 (i, j))
    | .cutHi i, .cutLo j => col4 (e4 (i, j))
    | .cutHi i, .cutHi j => col4 (e4 (i, j))
    | .cutLo i, .free j  => col2 (e2 (Sum.inl (i, j)))
    | .cutHi i, .free j  => col2 (e2 (Sum.inl (i, j)))
    | .free i,  .cutLo j => col2 (e2 (Sum.inr (i, j)))
    | .free i,  .cutHi j => col2 (e2 (Sum.inr (i, j)))
    | .free i,  .free j  => col1 (e1 (i, j))
  let M : Matrix (Fin n) (Fin n) (Fin k) := fun r c => colOfSlot (slot₁ r) (slot₂ c)
  refine ⟨M, ?_, ?_⟩
  · -- Prove M ∈ validColorings n k
    intro c
    -- Biject Fin n × Fin n with (Fin A × Fin 4) ⊕ (Fin D × Fin 2) ⊕ Fin F preserving color!
    let eSlot : Fin n × Fin n ≃ Slot1D t₁ f₁ × Slot1D t₂ f₂ :=
      Equiv.prodCongr (Equiv.ofBijective slot₁ hbij₁) (Equiv.ofBijective slot₂ hbij₂)
    let toParts : Slot1D t₁ f₁ × Slot1D t₂ f₂ → (Fin A × Fin 4) ⊕ (Fin D × Fin 2) ⊕ Fin F := fun p =>
      match p.1, p.2 with
      | .cutLo i, .cutLo j => Sum.inl (e4 (i, j), 0)
      | .cutLo i, .cutHi j => Sum.inl (e4 (i, j), 1)
      | .cutHi i, .cutLo j => Sum.inl (e4 (i, j), 2)
      | .cutHi i, .cutHi j => Sum.inl (e4 (i, j), 3)
      | .cutLo i, .free j  => Sum.inr (Sum.inl (e2 (Sum.inl (i, j)), 0))
      | .cutHi i, .free j  => Sum.inr (Sum.inl (e2 (Sum.inl (i, j)), 1))
      | .free i,  .cutLo j => Sum.inr (Sum.inl (e2 (Sum.inr (i, j)), 0))
      | .free i,  .cutHi j => Sum.inr (Sum.inl (e2 (Sum.inr (i, j)), 1))
      | .free i,  .free j  => Sum.inr (Sum.inr (e1 (i, j)))
    let fromParts : (Fin A × Fin 4) ⊕ (Fin D × Fin 2) ⊕ Fin F → Slot1D t₁ f₁ × Slot1D t₂ f₂ := fun z =>
      match z with
      | Sum.inl (idx, b) =>
        let (i, j) := e4.symm idx
        match b.1 with
        | 0 => (.cutLo i, .cutLo j)
        | 1 => (.cutLo i, .cutHi j)
        | 2 => (.cutHi i, .cutLo j)
        | _ => (.cutHi i, .cutHi j)
      | Sum.inr (Sum.inl (idx, b)) =>
        match e2.symm idx with
        | Sum.inl (i, j) => if b.1 = 0 then (.cutLo i, .free j) else (.cutHi i, .free j)
        | Sum.inr (i, j) => if b.1 = 0 then (.free i, .cutLo j) else (.free i, .cutHi j)
      | Sum.inr (Sum.inr idx) =>
        let (i, j) := e1.symm idx
        (.free i, .free j)
    let eParts : Slot1D t₁ f₁ × Slot1D t₂ f₂ ≃ (Fin A × Fin 4) ⊕ (Fin D × Fin 2) ⊕ Fin F :=
      { toFun := toParts
        invFun := fromParts
        left_inv := by
          rintro ⟨s₁, s₂⟩
          cases s₁ <;> cases s₂ <;> simp [toParts, fromParts]
        right_inv := by
          rintro (⟨idx, b⟩ | ⟨idx, b⟩ | idx)
          · fin_cases b <;> simp [toParts, fromParts]
          · rcases h : e2.symm idx with ⟨i, j⟩ | ⟨i, j⟩
            · have he2 : e2 (Sum.inl (i, j)) = idx := by rw [← h, Equiv.apply_symm_apply]
              fin_cases b <;> simp [toParts, fromParts, h, he2]
            · have he2 : e2 (Sum.inr (i, j)) = idx := by rw [← h, Equiv.apply_symm_apply]
              fin_cases b <;> simp [toParts, fromParts, h, he2]
          · simp [toParts, fromParts] }
    let colParts : (Fin A × Fin 4) ⊕ (Fin D × Fin 2) ⊕ Fin F → Fin k := fun z =>
      match z with
      | Sum.inl (idx, _) => col4 idx
      | Sum.inr (Sum.inl (idx, _)) => col2 idx
      | Sum.inr (Sum.inr idx) => col1 idx
    have hcol_compat : ∀ p : Fin n × Fin n, M.uncurry p = colParts (eParts (eSlot p)) := by
      rintro ⟨r₀, c₀⟩
      change colOfSlot (slot₁ r₀) (slot₂ c₀) = colParts (toParts (slot₁ r₀, slot₂ c₀))
      cases slot₁ r₀ <;> cases slot₂ c₀ <;> rfl
    let eAll := eSlot.trans eParts
    have hcard_eq : (Finset.univ.filter (fun p : Fin n × Fin n => M.uncurry p = c)).card =
        (Finset.univ.filter (fun z => colParts z = c)).card := by
      apply Finset.card_bij (fun p _ => eAll p)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        dsimp only [eAll, Equiv.trans_apply]
        rw [← hcol_compat p]; exact hp
      · intro p₁ _ p₂ _ h; exact eAll.injective h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨eAll.symm z, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hcol_compat]
        change colParts (eAll (eAll.symm z)) = c
        rw [Equiv.apply_symm_apply]; exact hz
    have hcard_parts : (Finset.univ.filter (fun z => colParts z = c)).card =
        4 * (Finset.univ.filter (fun x => col4 x = c)).card +
        2 * (Finset.univ.filter (fun x => col2 x = c)).card +
        (Finset.univ.filter (fun x => col1 x = c)).card := by
      simp only [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, colParts]
      have h4 : (∑ a : Fin A, ∑ _b : Fin 4, if col4 a = c then 1 else 0) =
          4 * ∑ a : Fin A, if col4 a = c then 1 else 0 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ← Finset.mul_sum]
      have h2 : (∑ a : Fin D, ∑ _b : Fin 2, if col2 a = c then 1 else 0) =
          2 * ∑ a : Fin D, if col2 a = c then 1 else 0 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ← Finset.mul_sum]
      rw [h4, h2]; ring
    have hcn : (Finset.univ.filter (fun p : Fin n × Fin n => M.uncurry p = c)).card =
        if c.1 < r then q + 1 else q := by
      rw [hcard_eq, hcard_parts, hpack c]
    have hfloor : ⌊n ^ 2 / k⌋₊ = q := by simp [q]
    change (Finset.univ.filter (fun p : Fin n × Fin n => M.uncurry p = c)).card = ⌊n ^ 2 / k⌋₊ ∨
           (Finset.univ.filter (fun p : Fin n × Fin n => M.uncurry p = c)).card = ⌊n ^ 2 / k⌋₊ + 1
    rw [hcn, hfloor]
    split_ifs <;> simp
  · -- Prove IsEmpty (Snake M) via no_snake_of_region_partition
    apply no_snake_of_region_partition (by omega) M (fun p => (blk₁ p.1, blk₂ p.2))
    · intro u v hdist hne
      have hcases : (u.1 = v.1 ∧ abs ((u.2 : ℤ) - (v.2 : ℤ)) = 1) ∨
                    (u.2 = v.2 ∧ abs ((u.1 : ℤ) - (v.1 : ℤ)) = 1) := by
        have h1 := abs_nonneg ((u.2 : ℤ) - (v.2 : ℤ))
        have h2 := abs_nonneg ((u.1 : ℤ) - (v.1 : ℤ))
        by_cases h10 : abs ((u.1 : ℤ) - (v.1 : ℤ)) = 0
        · left
          have : (u.1 : ℤ) = (v.1 : ℤ) := sub_eq_zero.mp (abs_eq_zero.mp h10)
          exact ⟨Fin.ext (by exact_mod_cast this), by linarith⟩
        · right
          have h1ge : 1 ≤ abs ((u.1 : ℤ) - (v.1 : ℤ)) := by omega
          have h20 : abs ((u.2 : ℤ) - (v.2 : ℤ)) = 0 := by omega
          have : (u.2 : ℤ) = (v.2 : ℤ) := sub_eq_zero.mp (abs_eq_zero.mp h20)
          exact ⟨Fin.ext (by exact_mod_cast this), by linarith⟩
      rcases hcases with ⟨hrow, hcd⟩ | ⟨hcol, hrd⟩
      · have hne2 : blk₂ u.2 ≠ blk₂ v.2 := by
          intro h; apply hne; rw [hrow, h]
        have hstep : u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1 := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hcd with h | h <;> omega
        rcases hstep with h1 | h2
        · obtain ⟨j, hj1, hj2⟩ := htr₂ u.2 v.2 h1 hne2
          dsimp only [M]; rw [hrow, hj1, hj2]
          cases slot₁ v.1 <;> rfl
        · obtain ⟨j, hj1, hj2⟩ := htr₂ v.2 u.2 h2 hne2.symm
          dsimp only [M]; rw [hrow, hj1, hj2]
          cases slot₁ v.1 <;> rfl
      · have hne1 : blk₁ u.1 ≠ blk₁ v.1 := by
          intro h; apply hne; rw [hcol, h]
        have hstep : u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1 := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hrd with h | h <;> omega
        rcases hstep with h1 | h2
        · obtain ⟨i, hi1, hi2⟩ := htr₁ u.1 v.1 h1 hne1
          dsimp only [M]; rw [hcol, hi1, hi2]
          cases slot₂ v.2 <;> rfl
        · obtain ⟨i, hi1, hi2⟩ := htr₁ v.1 u.1 h2 hne1.symm
          dsimp only [M]; rw [hcol, hi1, hi2]
          cases slot₂ v.2 <;> rfl
    · rintro ⟨b₁, b₂⟩
      have hprod : Finset.univ.filter (fun u : Fin n × Fin n => (blk₁ u.1, blk₂ u.2) = (b₁, b₂)) =
          (Finset.univ.filter (fun r : Fin n => blk₁ r = b₁)) ×ˢ
          (Finset.univ.filter (fun c : Fin n => blk₂ c = b₂)) := by
        ext ⟨r₀, c₀⟩
        simp
      rw [hprod, Finset.card_product]
      exact lt_of_le_of_lt (Nat.mul_le_mul (hsz₁ b₁) (hsz₂ b₂)) harea

/-! ### Part 4: Fast structural 2D list checker for the 14 small exceptions (6 ≤ n ≤ 10) -/

private def checkHRow : List ℕ → List ℕ → Bool
  | m1 :: m2 :: ms, r1 :: r2 :: rs => (r1 == r2 || m1 == m2) && checkHRow (m2 :: ms) (r2 :: rs)
  | _, _ => true

private def checkVRow : List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | m1 :: ms1, m2 :: ms2, r1 :: rs1, r2 :: rs2 =>
    (r1 == r2 || m1 == m2) && checkVRow ms1 ms2 rs1 rs2
  | _, _, _, _ => true

private def checkHRows : List (List ℕ) → List (List ℕ) → Bool
  | m :: ms, r :: rs => checkHRow m r && checkHRows ms rs
  | _, _ => true

private def checkVRows : List (List ℕ) → List (List ℕ) → Bool
  | m1 :: m2 :: ms, r1 :: r2 :: rs =>
    checkVRow m1 m2 r1 r2 && checkVRows (m2 :: ms) (r2 :: rs)
  | _, _ => true

private def count2D (x : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | row :: rows => row.count x + count2D x rows

private def checkWitness2D (n k R : ℕ) (M reg : List (List ℕ)) : Bool :=
  (M.length == n) && (reg.length == n) &&
  M.all (fun row => row.length == n && row.all (· < k)) &&
  reg.all (fun row => row.length == n && row.all (· < R)) &&
  (List.range k).all (fun c =>
    let cnt := count2D c M
    cnt == n * n / k || cnt == n * n / k + 1) &&
  (List.range R).all (fun r => count2D r reg < n) &&
  checkHRows M reg && checkVRows M reg

private lemma checkHRow_spec : ∀ (m r : List ℕ),
    checkHRow m r = true → m.length = r.length →
    ∀ c, c + 1 < m.length → r.getD c 0 = r.getD (c + 1) 0 ∨ m.getD c 0 = m.getD (c + 1) 0 := by
  intro m
  induction m with
  | nil => intro r _ _ c hc; simp at hc
  | cons m1 ms ih =>
    intro r hchk hlen c hc
    cases ms with
    | nil => simp at hc
    | cons m2 ms' =>
      cases r with
      | nil => simp at hlen
      | cons r1 rs =>
        cases rs with
        | nil => simp at hlen
        | cons r2 rs' =>
          simp only [checkHRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
          cases c with
          | zero => simpa using hchk.1
          | succ c' =>
            have h := ih (r2 :: rs') hchk.2 (by simp at hlen ⊢; omega) c' (by simp at hc ⊢; omega)
            simpa using h

private lemma checkVRow_spec : ∀ (m1 m2 r1 r2 : List ℕ),
    checkVRow m1 m2 r1 r2 = true →
    m1.length = m2.length → m1.length = r1.length → m1.length = r2.length →
    ∀ c, c < m1.length → r1.getD c 0 = r2.getD c 0 ∨ m1.getD c 0 = m2.getD c 0 := by
  intro m1
  induction m1 with
  | nil => intro _ _ _ _ _ _ _ c hc; simp at hc
  | cons a1 as1 ih =>
    intro m2 r1 r2 hchk h1 h2 h3 c hc
    cases m2 with | nil => simp at h1 | cons a2 as2 =>
    cases r1 with | nil => simp at h2 | cons b1 bs1 =>
    cases r2 with | nil => simp at h3 | cons b2 bs2 =>
      simp only [checkVRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
      cases c with
      | zero => simpa using hchk.1
      | succ c' =>
        have h := ih as2 bs1 bs2 hchk.2 (by simp at h1; exact h1) (by simp at h2; exact h2)
          (by simp at h3; exact h3) c' (by simp at hc; omega)
        simpa using h

private lemma checkHRows_spec : ∀ (M reg : List (List ℕ)) (n : ℕ),
    checkHRows M reg = true → M.length = reg.length →
    (∀ row ∈ M, row.length = n) → (∀ row ∈ reg, row.length = n) →
    ∀ r c, r < M.length → c + 1 < n →
      (reg.getD r []).getD c 0 = (reg.getD r []).getD (c + 1) 0 ∨
      (M.getD r []).getD c 0 = (M.getD r []).getD (c + 1) 0 := by
  intro M
  induction M with
  | nil => intro _ _ _ _ _ _ r _ hr; simp at hr
  | cons m ms ih =>
    intro reg n hchk hlen hMl hRl r c hr hc
    cases reg with | nil => simp at hlen | cons rv rvs =>
      simp only [checkHRows, Bool.and_eq_true] at hchk
      cases r with
      | zero =>
        have hm : m.length = n := hMl m (by simp)
        have hrv : rv.length = n := hRl rv (by simp)
        simpa using checkHRow_spec m rv hchk.1 (by omega) c (by omega)
      | succ r' =>
        have h := ih rvs n hchk.2 (by simp at hlen; exact hlen)
          (fun row hrow => hMl row (by simp [hrow]))
          (fun row hrow => hRl row (by simp [hrow])) r' c (by simp at hr; omega) hc
        simpa using h

private lemma checkVRows_spec : ∀ (M reg : List (List ℕ)) (n : ℕ),
    checkVRows M reg = true → M.length = reg.length →
    (∀ row ∈ M, row.length = n) → (∀ row ∈ reg, row.length = n) →
    ∀ r c, r + 1 < M.length → c < n →
      (reg.getD r []).getD c 0 = (reg.getD (r + 1) []).getD c 0 ∨
      (M.getD r []).getD c 0 = (M.getD (r + 1) []).getD c 0 := by
  intro M
  induction M with
  | nil => intro _ _ _ _ _ _ r _ hr; simp at hr
  | cons m1 ms ih =>
    intro reg n hchk hlen hMl hRl r c hr hc
    cases ms with
    | nil => simp at hr
    | cons m2 ms' =>
      cases reg with | nil => simp at hlen | cons r1 rs =>
      cases rs with | nil => simp at hlen | cons r2 rs' =>
        simp only [checkVRows, Bool.and_eq_true] at hchk
        cases r with
        | zero =>
          have hm1 : m1.length = n := hMl m1 (by simp)
          have hm2 : m2.length = n := hMl m2 (by simp)
          have hr1 : r1.length = n := hRl r1 (by simp)
          have hr2 : r2.length = n := hRl r2 (by simp)
          simpa using checkVRow_spec m1 m2 r1 r2 hchk.1 (by omega) (by omega) (by omega) c (by omega)
        | succ r' =>
          have h := ih (r2 :: rs') n hchk.2 (by simp at hlen ⊢; omega)
            (fun row hrow => hMl row (by simp [hrow]))
            (fun row hrow => hRl row (by simp [hrow])) r' c (by simp at hr ⊢; omega) hc
          simpa using h

private lemma list_count_eq_card_fin (l : List ℕ) (x : ℕ) :
    (Finset.univ.filter (fun i : Fin l.length => l.getD i.1 0 = x)).card = l.count x := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [Finset.card_filter]
    have h := Fin.sum_univ_succ (fun i : Fin (tl.length + 1) => if (a :: tl).getD i.1 0 = x then 1 else 0)
    change (∑ i : Fin (tl.length + 1), if (a :: tl).getD i.1 0 = x then 1 else 0) = (a :: tl).count x
    rw [h]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, List.count_cons]
    rw [← Finset.card_filter, ih]
    by_cases hax : a = x <;> simp [hax, beq_iff_eq, Nat.add_comm]

private lemma count2D_eq_sum_fin : ∀ (L : List (List ℕ)) (x : ℕ),
    count2D x L = ∑ r : Fin L.length, (L.getD r.1 []).count x := by
  intro L
  induction L with
  | nil => intro x; simp [count2D]
  | cons row rows ih =>
    intro x
    change count2D x (row :: rows) = ∑ r : Fin (rows.length + 1), ((row :: rows).getD r.1 []).count x
    rw [Fin.sum_univ_succ]
    simp only [count2D, Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [ih x]

private lemma count2D_eq_card {n : ℕ} (L : List (List ℕ)) (hlen : L.length = n)
    (hrows : ∀ row ∈ L, row.length = n) (x : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => (L.getD p.1.1 []).getD p.2.1 0 = x)).card =
      count2D x L := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  subst hlen
  rw [count2D_eq_sum_fin L x]
  apply Finset.sum_congr rfl
  intro r _
  have hmem : L.getD r.1 [] ∈ L := by
    rw [List.getD_eq_getElem _ _ r.2]; exact List.getElem_mem r.2
  have hrl : (L.getD r.1 []).length = L.length := hrows _ hmem
  rw [← list_count_eq_card_fin (L.getD r.1 []) x, Finset.card_filter]
  refine Fintype.sum_equiv (Fin.castOrderIso hrl.symm).toEquiv _ _ ?_
  intro c; rfl

private lemma witness_of_checkWitness2D {n k R : ℕ} (hn : 1 ≤ n) (M reg : List (List ℕ))
    (hok : checkWitness2D n k R M reg = true) :
    ∃ mat ∈ validColorings n k, IsEmpty (Snake mat) := by
  unfold checkWitness2D at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hMlen, hRlen⟩, hMrows⟩, hRrows⟩, hcol_cnt⟩, hreg_cnt⟩, hH⟩, hV⟩ := hok
  have hMrow_len : ∀ row ∈ M, row.length = n := fun row hr => (hMrows row hr).1
  have hRrow_len : ∀ row ∈ reg, row.length = n := fun row hr => (hRrows row hr).1
  have hMlt : ∀ (r c : Fin n), (M.getD r.1 []).getD c.1 0 < k := by
    intro r c
    have hrmem : M.getD r.1 [] ∈ M := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    have hrl : (M.getD r.1 []).length = n := hMrow_len _ hrmem
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (hMrows _ hrmem).2 _ (List.getElem_mem (by omega))
  have hRlt : ∀ (r c : Fin n), (reg.getD r.1 []).getD c.1 0 < R := by
    intro r c
    have hrmem : reg.getD r.1 [] ∈ reg := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    have hrl : (reg.getD r.1 []).length = n := hRrow_len _ hrmem
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (hRrows _ hrmem).2 _ (List.getElem_mem (by omega))
  let mat : Matrix (Fin n) (Fin n) (Fin k) := fun r c => ⟨(M.getD r.1 []).getD c.1 0, hMlt r c⟩
  let regFn : Fin n × Fin n → Fin R := fun p => ⟨(reg.getD p.1.1 []).getD p.2.1 0, hRlt p.1 p.2⟩
  refine ⟨mat, ?_, ?_⟩
  · intro c
    have hcnt : (Finset.univ.filter (fun p : Fin n × Fin n => mat.uncurry p = c)).card = count2D c.1 M := by
      have heq : Finset.univ.filter (fun p : Fin n × Fin n => mat.uncurry p = c) =
          Finset.univ.filter (fun p : Fin n × Fin n => (M.getD p.1.1 []).getD p.2.1 0 = c.1) := by
        ext p; simp [mat, Function.uncurry, Fin.ext_iff]
      rw [heq, count2D_eq_card M hMlen hMrow_len c.1]
    have hspec := hcol_cnt c.1 c.2
    have hsq : n ^ 2 = n * n := by ring
    change (Finset.univ.filter (fun p : Fin n × Fin n => mat.uncurry p = c)).card = ⌊n ^ 2 / k⌋₊ ∨
           (Finset.univ.filter (fun p : Fin n × Fin n => mat.uncurry p = c)).card = ⌊n ^ 2 / k⌋₊ + 1
    simp only [Nat.floor_nat, hsq, hcnt]
    exact hspec
  · apply no_snake_of_region_partition hn mat regFn
    · intro u v hdist hne
      have hcases : (u.1 = v.1 ∧ abs ((u.2 : ℤ) - (v.2 : ℤ)) = 1) ∨
                    (u.2 = v.2 ∧ abs ((u.1 : ℤ) - (v.1 : ℤ)) = 1) := by
        have h1 := abs_nonneg ((u.2 : ℤ) - (v.2 : ℤ))
        have h2 := abs_nonneg ((u.1 : ℤ) - (v.1 : ℤ))
        by_cases h10 : abs ((u.1 : ℤ) - (v.1 : ℤ)) = 0
        · left
          have : (u.1 : ℤ) = (v.1 : ℤ) := sub_eq_zero.mp (abs_eq_zero.mp h10)
          exact ⟨Fin.ext (by exact_mod_cast this), by linarith⟩
        · right
          have h1ge : 1 ≤ abs ((u.1 : ℤ) - (v.1 : ℤ)) := by omega
          have h20 : abs ((u.2 : ℤ) - (v.2 : ℤ)) = 0 := by omega
          have : (u.2 : ℤ) = (v.2 : ℤ) := sub_eq_zero.mp (abs_eq_zero.mp h20)
          exact ⟨Fin.ext (by exact_mod_cast this), by linarith⟩
      rcases hcases with ⟨hrow, hcd⟩ | ⟨hcol, hrd⟩
      · have hstep : u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1 := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hcd with h | h <;> omega
        rcases hstep with h1 | h2
        · have hw := checkHRows_spec M reg n hH (by omega) hMrow_len hRrow_len u.1.1 u.2.1 (by omega) (by omega)
          have hrne : (reg.getD u.1.1 []).getD u.2.1 0 ≠ (reg.getD u.1.1 []).getD (u.2.1 + 1) 0 := by
            intro h; apply hne; ext; dsimp [regFn]; rw [← hrow, ← h1]; exact h
          rcases hw with h | h
          · exact absurd h hrne
          · ext; dsimp [mat]; rw [← hrow, ← h1]; exact h
        · have hw := checkHRows_spec M reg n hH (by omega) hMrow_len hRrow_len v.1.1 v.2.1 (by omega) (by omega)
          have hrne : (reg.getD v.1.1 []).getD v.2.1 0 ≠ (reg.getD v.1.1 []).getD (v.2.1 + 1) 0 := by
            intro h; apply hne; ext; dsimp [regFn]; rw [hrow, ← h2]; exact h.symm
          rcases hw with h | h
          · exact absurd h hrne
          · ext; dsimp [mat]; rw [hrow, ← h2]; exact h.symm
      · have hstep : u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1 := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hrd with h | h <;> omega
        rcases hstep with h1 | h2
        · have hw := checkVRows_spec M reg n hV (by omega) hMrow_len hRrow_len u.1.1 u.2.1 (by omega) u.2.2
          have hrne : (reg.getD u.1.1 []).getD u.2.1 0 ≠ (reg.getD (u.1.1 + 1) []).getD u.2.1 0 := by
            intro h; apply hne; ext; dsimp [regFn]; rw [← hcol, ← h1]; exact h
          rcases hw with h | h
          · exact absurd h hrne
          · ext; dsimp [mat]; rw [← hcol, ← h1]; exact h
        · have hw := checkVRows_spec M reg n hV (by omega) hMrow_len hRrow_len v.1.1 v.2.1 (by omega) v.2.2
          have hrne : (reg.getD v.1.1 []).getD v.2.1 0 ≠ (reg.getD (v.1.1 + 1) []).getD v.2.1 0 := by
            intro h; apply hne; ext; dsimp [regFn]; rw [hcol, ← h2]; exact h.symm
          rcases hw with h | h
          · exact absurd h hrne
          · ext; dsimp [mat]; rw [hcol, ← h2]; exact h.symm
    · intro r
      have heq : Finset.univ.filter (fun p : Fin n × Fin n => regFn p = r) =
          Finset.univ.filter (fun p : Fin n × Fin n => (reg.getD p.1.1 []).getD p.2.1 0 = r.1) := by
        ext p; simp [regFn, Fin.ext_iff]
      rw [heq, count2D_eq_card reg hRlen hRrow_len r.1]
      exact hreg_cnt r.1 r.2

private def witM_6_7 : List (List ℕ) := [[2, 4, 4, 5, 5, 3], [5, 2, 2, 3, 3, 6], [5, 2, 2, 3, 3, 6], [6, 0, 0, 1, 1, 4], [6, 0, 0, 1, 1, 4], [5, 6, 0, 0, 1, 4]]
private def witR_6_7 : List (List ℕ) := [[0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 2, 2], [3, 3, 4, 4, 5, 5], [3, 3, 4, 4, 5, 5], [6, 6, 7, 7, 8, 8], [6, 6, 6, 7, 7, 7]]
private lemma wit_ok_6_7 : checkWitness2D 6 7 9 witM_6_7 witR_6_7 = true := rfl

private def witM_7_7 : List (List ℕ) := [[0, 5, 5, 1, 5, 1, 3], [0, 5, 5, 1, 1, 1, 3], [0, 0, 0, 1, 1, 2, 4], [0, 6, 6, 2, 2, 2, 4], [0, 6, 6, 2, 2, 2, 6], [5, 3, 3, 4, 4, 4, 6], [5, 3, 3, 3, 4, 4, 6]]
private def witR_7_7 : List (List ℕ) := [[8, 8, 10, 10, 10, 10, 10], [0, 0, 2, 2, 10, 1, 1], [8, 0, 2, 2, 1, 1, 1], [0, 0, 2, 2, 1, 6, 6], [7, 7, 9, 9, 3, 6, 6], [7, 7, 9, 9, 3, 6, 6], [11, 11, 4, 9, 9, 5, 5]]
private lemma wit_ok_7_7 : checkWitness2D 7 7 12 witM_7_7 witR_7_7 = true := rfl

private def witM_7_9 : List (List ℕ) := [[2, 0, 0, 3, 3, 1, 1], [2, 0, 0, 2, 2, 1, 1], [5, 0, 0, 2, 2, 1, 1], [8, 3, 3, 5, 5, 6, 6], [8, 3, 3, 5, 5, 6, 6], [6, 8, 8, 4, 4, 7, 7], [7, 4, 4, 4, 7, 7, 8]]
private def witR_7_9 : List (List ℕ) := [[0, 0, 1, 1, 2, 2, 3], [4, 4, 1, 1, 2, 2, 2], [4, 4, 5, 5, 6, 6, 7], [4, 4, 5, 5, 6, 6, 7], [8, 8, 9, 9, 10, 10, 11], [8, 8, 9, 9, 10, 10, 11], [8, 8, 9, 10, 10, 11, 11]]
private lemma wit_ok_7_9 : checkWitness2D 7 9 12 witM_7_9 witR_7_9 = true := rfl

private def witM_7_10 : List (List ℕ) := [[3, 4, 7, 7, 5, 0, 8], [8, 9, 3, 3, 0, 0, 8], [8, 9, 3, 3, 0, 0, 6], [4, 4, 5, 5, 6, 6, 1], [4, 4, 5, 5, 6, 6, 1], [2, 2, 9, 9, 1, 1, 1], [8, 2, 2, 2, 7, 7, 7]]
private def witR_7_10 : List (List ℕ) := [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 4, 4], [2, 2, 2, 3, 3, 4, 4], [2, 2, 2, 3, 3, 4, 4], [5, 8, 8, 6, 6, 9, 9], [5, 8, 8, 6, 6, 9, 7], [5, 5, 8, 6, 6, 9, 7]]
private lemma wit_ok_7_10 : checkWitness2D 7 10 10 witM_7_10 witR_7_10 = true := rfl

private def witM_7_11 : List (List ℕ) := [[1, 6, 6, 6, 6, 2, 0], [7, 1, 1, 2, 2, 0, 0], [7, 1, 1, 2, 2, 0, 0], [7, 3, 3, 4, 4, 5, 5], [7, 3, 3, 4, 4, 5, 5], [3, 8, 8, 8, 8, 9, 9], [4, 9, 9, 10, 10, 10, 10]]
private def witR_7_11 : List (List ℕ) := [[0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [4, 4, 5, 5, 6, 6, 7], [4, 4, 5, 5, 6, 6, 7], [8, 8, 9, 9, 10, 10, 11], [8, 8, 9, 9, 10, 10, 11], [8, 8, 9, 9, 10, 10, 11]]
private lemma wit_ok_7_11 : checkWitness2D 7 11 12 witM_7_11 witR_7_11 = true := rfl

private def witM_8_13 : List (List ℕ) := [[2, 8, 8, 3, 0, 0, 0, 4], [5, 8, 8, 0, 0, 9, 9, 6], [9, 2, 2, 3, 3, 4, 4, 10], [9, 2, 2, 3, 3, 4, 4, 10], [10, 5, 5, 6, 6, 7, 7, 11], [10, 5, 5, 6, 6, 7, 7, 11], [7, 11, 11, 1, 1, 12, 12, 8], [9, 12, 12, 10, 1, 1, 1, 11]]
private def witR_8_13 : List (List ℕ) := [[0, 0, 1, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 2, 3, 3], [0, 0, 1, 1, 2, 2, 3, 3], [4, 4, 5, 5, 6, 6, 7, 7], [4, 4, 5, 5, 6, 6, 7, 7], [8, 8, 9, 9, 10, 10, 11, 11], [8, 8, 9, 9, 10, 10, 11, 11], [8, 8, 9, 9, 9, 10, 11, 11]]
private lemma wit_ok_8_13 : checkWitness2D 8 13 12 witM_8_13 witR_8_13 = true := rfl

private def witM_9_9 : List (List ℕ) := [[2, 2, 2, 7, 7, 7, 7, 3, 4], [2, 2, 2, 4, 4, 0, 0, 5, 0], [2, 2, 2, 4, 4, 0, 0, 0, 0], [7, 4, 4, 5, 5, 5, 5, 0, 7], [7, 4, 4, 5, 5, 5, 5, 0, 7], [3, 3, 3, 1, 1, 6, 6, 6, 6], [3, 3, 3, 1, 1, 6, 6, 6, 6], [7, 3, 3, 8, 1, 1, 1, 8, 6], [8, 8, 8, 1, 1, 8, 8, 8, 8]]
private def witR_9_9 : List (List ℕ) := [[1, 1, 1, 1, 2, 2, 3, 3, 3], [0, 4, 1, 1, 2, 2, 3, 3, 3], [4, 4, 5, 5, 6, 6, 7, 3, 7], [4, 4, 5, 5, 6, 6, 7, 7, 7], [8, 8, 9, 9, 10, 10, 11, 11, 11], [8, 8, 9, 9, 10, 10, 11, 11, 11], [12, 13, 13, 13, 14, 14, 15, 15, 11], [12, 12, 13, 13, 13, 14, 15, 15, 15], [12, 12, 13, 13, 14, 14, 15, 15, 15]]
private lemma wit_ok_9_9 : checkWitness2D 9 9 16 witM_9_9 witR_9_9 = true := rfl

private def witM_9_11 : List (List ℕ) := [[4, 4, 4, 5, 5, 6, 6, 5, 6], [6, 1, 1, 1, 1, 2, 2, 6, 7], [6, 1, 1, 1, 1, 2, 2, 6, 7], [7, 2, 2, 3, 3, 3, 3, 7, 8], [7, 2, 2, 3, 3, 3, 3, 7, 8], [8, 4, 4, 5, 5, 0, 0, 8, 9], [8, 4, 4, 5, 5, 0, 0, 8, 9], [7, 9, 9, 9, 9, 8, 0, 0, 9], [10, 10, 10, 10, 10, 0, 0, 10, 10]]
private def witR_9_11 : List (List ℕ) := [[0, 0, 1, 1, 2, 2, 3, 3, 3], [0, 0, 1, 1, 2, 2, 3, 3, 3], [4, 4, 5, 5, 6, 6, 7, 7, 7], [4, 4, 5, 5, 6, 6, 7, 7, 7], [8, 8, 9, 9, 10, 10, 11, 11, 11], [8, 8, 9, 9, 10, 10, 11, 11, 11], [12, 12, 13, 13, 14, 14, 15, 15, 15], [12, 12, 13, 13, 14, 14, 14, 15, 15], [12, 12, 13, 13, 14, 14, 15, 15, 15]]
private lemma wit_ok_9_11 : checkWitness2D 9 11 16 witM_9_11 witR_9_11 = true := rfl

private def witM_9_12 : List (List ℕ) := [[3, 4, 6, 3, 3, 5, 4, 4, 11], [0, 6, 6, 3, 3, 4, 4, 5, 11], [0, 6, 6, 3, 3, 4, 4, 5, 5], [0, 0, 0, 8, 8, 9, 9, 5, 5], [11, 0, 0, 8, 8, 9, 9, 5, 11], [6, 10, 10, 1, 1, 7, 7, 2, 7], [6, 10, 10, 1, 1, 7, 7, 2, 7], [11, 9, 9, 1, 1, 1, 7, 2, 2], [11, 10, 10, 8, 8, 8, 2, 2, 2]]
private def witR_9_12 : List (List ℕ) := [[0, 0, 0, 0, 2, 2, 2, 3, 3], [0, 0, 1, 1, 2, 2, 3, 3, 3], [4, 4, 5, 5, 6, 6, 7, 7, 3], [8, 4, 5, 5, 6, 6, 7, 7, 11], [8, 8, 9, 9, 10, 10, 11, 11, 11], [8, 8, 9, 9, 10, 10, 11, 11, 11], [12, 12, 13, 13, 14, 14, 15, 15, 15], [12, 12, 13, 13, 16, 14, 14, 14, 15], [12, 12, 13, 13, 16, 14, 14, 15, 17]]
private lemma wit_ok_9_12 : checkWitness2D 9 12 18 witM_9_12 witR_9_12 = true := rfl

private def witM_9_15 : List (List ℕ) := [[0, 0, 6, 1, 1, 2, 2, 7, 8], [3, 0, 0, 1, 1, 2, 2, 12, 9], [3, 0, 0, 1, 1, 2, 2, 12, 12], [4, 3, 3, 4, 4, 5, 5, 6, 6], [4, 3, 3, 4, 4, 5, 5, 6, 6], [5, 7, 7, 8, 8, 9, 9, 12, 13], [5, 7, 7, 8, 8, 9, 9, 12, 13], [10, 10, 10, 11, 11, 13, 13, 14, 14], [10, 10, 11, 14, 11, 11, 13, 14, 14]]
private def witR_9_15 : List (List ℕ) := [[0, 1, 1, 1, 2, 2, 3, 3, 3], [0, 0, 1, 1, 2, 2, 3, 3, 3], [4, 4, 5, 5, 6, 6, 7, 7, 3], [4, 4, 5, 5, 6, 6, 7, 7, 3], [8, 8, 9, 9, 10, 10, 11, 11, 11], [8, 8, 9, 9, 10, 10, 11, 11, 11], [12, 12, 13, 13, 14, 14, 15, 15, 15], [12, 12, 13, 13, 14, 14, 15, 15, 15], [12, 13, 13, 13, 13, 14, 14, 14, 14]]
private lemma wit_ok_9_15 : checkWitness2D 9 15 16 witM_9_15 witR_9_15 = true := rfl

private def witM_9_16 : List (List ℕ) := [[4, 5, 6, 13, 13, 14, 14, 7, 8], [14, 4, 4, 5, 5, 6, 6, 7, 7], [14, 4, 4, 5, 5, 6, 6, 7, 7], [15, 8, 8, 9, 9, 10, 10, 13, 13], [15, 8, 8, 9, 9, 10, 10, 13, 9], [10, 1, 1, 11, 11, 0, 0, 0, 15], [1, 1, 1, 11, 11, 0, 0, 0, 15], [2, 2, 2, 12, 12, 3, 3, 3, 11], [2, 12, 2, 12, 12, 3, 3, 14, 15]]
private def witR_9_16 : List (List ℕ) := [[0, 0, 0, 0, 1, 1, 2, 2, 2], [0, 0, 0, 0, 1, 1, 2, 2, 2], [3, 3, 4, 4, 5, 5, 6, 6, 10], [3, 3, 4, 4, 5, 5, 6, 6, 10], [7, 7, 8, 8, 9, 9, 10, 10, 10], [7, 7, 8, 8, 9, 9, 10, 10, 10], [7, 11, 12, 12, 13, 13, 13, 14, 14], [7, 11, 12, 12, 13, 13, 13, 14, 14], [11, 11, 11, 11, 11, 11, 14, 14, 14]]
private lemma wit_ok_9_16 : checkWitness2D 9 16 15 witM_9_16 witR_9_16 = true := rfl

private def witM_9_17 : List (List ℕ) := [[3, 12, 12, 13, 13, 13, 13, 4, 5], [14, 3, 3, 4, 4, 5, 5, 0, 0], [14, 3, 3, 4, 4, 5, 5, 0, 0], [14, 6, 6, 7, 7, 8, 8, 12, 0], [14, 6, 6, 7, 7, 8, 8, 12, 12], [15, 9, 9, 10, 10, 11, 11, 1, 1], [15, 9, 9, 10, 10, 11, 11, 1, 1], [6, 15, 15, 2, 2, 16, 16, 7, 1], [8, 2, 2, 2, 9, 16, 16, 10, 11]]
private def witR_9_17 : List (List ℕ) := [[0, 0, 1, 1, 2, 2, 3, 3, 3], [0, 0, 1, 1, 2, 2, 3, 3, 3], [4, 4, 5, 5, 6, 6, 7, 7, 16], [4, 4, 5, 5, 6, 6, 7, 7, 7], [8, 8, 9, 9, 10, 10, 11, 11, 7], [8, 8, 9, 9, 10, 10, 11, 11, 7], [12, 12, 13, 13, 14, 14, 15, 15, 17], [12, 12, 13, 13, 14, 14, 15, 15, 15], [12, 12, 13, 14, 14, 14, 15, 15, 15]]
private lemma wit_ok_9_17 : checkWitness2D 9 17 18 witM_9_17 witR_9_17 = true := rfl

private def witM_9_18 : List (List ℕ) := [[0, 10, 10, 10, 10, 11, 11, 1, 2], [11, 0, 0, 1, 1, 2, 2, 12, 12], [11, 0, 0, 1, 1, 2, 2, 12, 12], [13, 3, 3, 4, 4, 5, 5, 13, 14], [13, 3, 3, 4, 4, 5, 5, 13, 14], [14, 6, 6, 7, 7, 8, 8, 15, 15], [14, 6, 6, 7, 7, 8, 8, 15, 15], [3, 16, 16, 16, 16, 9, 9, 4, 5], [6, 17, 17, 17, 17, 7, 9, 9, 8]]
private def witR_9_18 : List (List ℕ) := [[0, 0, 1, 1, 2, 2, 3, 3, 3], [0, 0, 1, 1, 2, 2, 3, 3, 3], [4, 4, 5, 5, 6, 6, 7, 7, 7], [4, 4, 5, 5, 6, 6, 7, 7, 7], [8, 8, 9, 9, 10, 10, 11, 11, 11], [8, 8, 9, 9, 10, 10, 11, 11, 11], [12, 12, 13, 13, 14, 14, 15, 15, 15], [12, 12, 13, 13, 14, 14, 15, 15, 15], [12, 12, 13, 13, 14, 14, 14, 15, 15]]
private lemma wit_ok_9_18 : checkWitness2D 9 18 16 witM_9_18 witR_9_18 = true := rfl

private def witM_10_20 : List (List ℕ) := [[4, 15, 15, 5, 15, 15, 16, 16, 6, 7], [0, 4, 4, 16, 5, 5, 6, 6, 1, 8], [0, 4, 4, 16, 5, 5, 6, 6, 1, 1], [0, 0, 0, 9, 17, 17, 17, 17, 1, 1], [2, 2, 2, 18, 7, 7, 8, 8, 9, 9], [10, 2, 2, 18, 7, 7, 8, 8, 9, 9], [18, 10, 10, 19, 11, 11, 12, 12, 13, 11], [18, 10, 10, 19, 11, 11, 12, 12, 13, 13], [12, 14, 14, 13, 19, 19, 3, 3, 14, 13], [15, 16, 14, 14, 3, 3, 3, 17, 18, 19]]
private def witR_10_20 : List (List ℕ) := [[0, 0, 1, 1, 1, 2, 2, 3, 3, 3], [0, 0, 1, 1, 1, 2, 2, 3, 3, 3], [4, 4, 5, 5, 5, 6, 6, 7, 7, 3], [8, 4, 5, 5, 5, 6, 6, 7, 7, 16], [8, 4, 5, 5, 5, 6, 6, 7, 7, 16], [8, 8, 9, 9, 9, 10, 10, 11, 11, 11], [8, 8, 9, 9, 9, 10, 10, 11, 11, 11], [12, 12, 13, 13, 13, 14, 14, 15, 15, 11], [12, 12, 13, 13, 13, 14, 14, 15, 15, 15], [12, 12, 12, 13, 13, 14, 15, 15, 15, 15]]
private lemma wit_ok_10_20 : checkWitness2D 10 20 17 witM_10_20 witR_10_20 = true := rfl

/-! ### Part 5: Lower bound assembly for all n ≥ 5 -/

private lemma floor_sqrt_eq_isqrt (n : ℕ) : Nat.floor (Real.sqrt n) = Nat.sqrt n := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg n)]
  constructor
  · rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    have h := Nat.sqrt_le n
    exact_mod_cast h
  · rw [Real.sqrt_lt' (by positivity)]
    have h := Nat.lt_succ_sqrt n
    have h' : (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    nlinarith

private lemma lower_bound_ge11_aux (n f k : ℕ) (hn : 11 ≤ n) (hk1 : 1 ≤ k)
    (hf_le : f * f ≤ n) (hf_lt : n < (f + 1) * (f + 1))
    (hk : 3 * k + n + 2 * f + 3 ≤ n^2) :
    ∃ M ∈ validColorings n k, IsEmpty (Snake M) := by
  have hf3 : 3 ≤ f := by
    by_contra hlt
    have hle3 : f + 1 ≤ 3 := by omega
    have hsq : (f + 1) * (f + 1) ≤ 3 * 3 := Nat.mul_le_mul hle3 hle3
    omega
  -- Choose (t₁, t₂) in 3 regimes
  let t₁ : ℕ := if n = f * f then f - 1 else f
  let t₂ : ℕ := if n = f * f then f + 1 else if n ≤ f * f + f then f else f + 1
  have ht₁_ge : 1 ≤ t₁ := by dsimp only [t₁]; split_ifs <;> omega
  have ht₂_ge : 1 ≤ t₂ := by dsimp only [t₂]; split_ifs <;> omega
  have h3f : 3 * f ≤ f * f := Nat.mul_le_mul_right f hf3
  have h2t₁ : 2 * t₁ ≤ n := by
    dsimp only [t₁]; split_ifs <;> omega
  have h2t₂ : 2 * t₂ ≤ n := by
    dsimp only [t₂]; split_ifs with h1 h2
    · have hf4 : 4 ≤ f := by
        by_contra hlt
        have hle3 : f ≤ 3 := by omega
        have : f * f ≤ 3 * 3 := Nat.mul_le_mul hle3 hle3
        omega
      omega
    · omega
    · omega
  have hA_le : t₁ * t₂ ≤ n - 1 := by
    dsimp only [t₁, t₂]
    split_ifs with h1 h2
    · have hprod : (f - 1) * (f + 1) + 1 = f * f := by
        have haux : ∀ m : ℕ, 1 ≤ m → (m - 1) * (m + 1) + 1 = m * m := by
          intro m hm; cases m with | zero => omega | succ m' => simp; ring
        exact haux f (by omega)
      omega
    · have : f * f < n := lt_of_le_of_ne hf_le (Ne.symm h1)
      omega
    · have hprod : f * (f + 1) = f * f + f := by ring
      omega
  have harea : max 2 ((n + t₁) / (t₁ + 1)) * max 2 ((n + t₂) / (t₂ + 1)) < n := by
    dsimp only [t₁, t₂]
    split_ifs with h1 h2
    · have hf4 : 4 ≤ f := by
        by_contra hlt
        have hle3 : f ≤ 3 := by omega
        have : f * f ≤ 3 * 3 := Nat.mul_le_mul hle3 hle3
        omega
      have hsub : f - 1 + 1 = f := by omega
      rw [hsub]
      have hw1 : (n + (f - 1)) / f ≤ f :=
        Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by
          rw [Nat.succ_eq_add_one]
          have : f * (f + 1) = f * f + f := by ring
          omega))
      have hw2 : (n + (f + 1)) / (f + 1 + 1) ≤ f - 1 :=
        Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by
          rw [Nat.succ_eq_add_one, hsub]
          have : (f + 1 + 1) * f = f * f + 2 * f := by ring
          omega))
      have hm1 : max 2 ((n + (f - 1)) / f) ≤ f := by omega
      have hm2 : max 2 ((n + (f + 1)) / (f + 1 + 1)) ≤ f - 1 := by omega
      have hmul : max 2 ((n + (f - 1)) / f) * max 2 ((n + (f + 1)) / (f + 1 + 1)) ≤ f * (f - 1) :=
        Nat.mul_le_mul hm1 hm2
      have hlt : f * (f - 1) < f * f := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    · have hgt : f * f < n := lt_of_le_of_ne hf_le (Ne.symm h1)
      have hw : (n + f) / (f + 1) ≤ f :=
        Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by
          rw [Nat.succ_eq_add_one]
          have : (f + 1) * (f + 1) = f * f + 2 * f + 1 := by ring
          omega))
      have hm : max 2 ((n + f) / (f + 1)) ≤ f := by omega
      have hmul := Nat.mul_le_mul hm hm
      omega
    · have hw1 : (n + f) / (f + 1) ≤ f + 1 :=
        Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by
          rw [Nat.succ_eq_add_one]
          have : (f + 1) * (f + 1 + 1) = (f + 1) * (f + 1) + (f + 1) := by ring
          omega))
      have hw2 : (n + (f + 1)) / (f + 1 + 1) ≤ f :=
        Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by
          rw [Nat.succ_eq_add_one]
          have : (f + 1 + 1) * (f + 1) = (f + 1) * (f + 1) + (f + 1) := by ring
          omega))
      have hm1 : max 2 ((n + f) / (f + 1)) ≤ f + 1 := by omega
      have hm2 : max 2 ((n + (f + 1)) / (f + 1 + 1)) ≤ f := by omega
      have hmul := Nat.mul_le_mul hm1 hm2
      have hprod : (f + 1) * f = f * f + f := by ring
      omega
  -- Show cap4 ≥ t₁ * t₂
  set q := n^2 / k
  set r := n^2 % k
  have hdiv : k * q + r = n^2 := Nat.div_add_mod (n^2) k
  have hrl : r < k := Nat.mod_lt _ (by omega)
  have hq3 : 3 ≤ q :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hcap4 : t₁ * t₂ ≤ r * ((q + 1) / 4) + (k - r) * (q / 4) := by
    by_cases hq_eq3 : q = 3
    · rw [hq_eq3] at hdiv ⊢
      have : r ≥ n + 2 * f + 3 := by omega
      simp only [show (3 + 1) / 4 = 1 by decide, show 3 / 4 = 0 by decide, mul_one, mul_zero, add_zero]
      omega
    · have hq4 : 4 ≤ q := by omega
      have h7a : q ≤ 7 * (q / 4) := by omega
      have h7b : q + 1 ≤ 7 * ((q + 1) / 4) := by omega
      have h7tot : n^2 ≤ 7 * (r * ((q + 1) / 4) + (k - r) * (q / 4)) := by
        have hkr : r * (q + 1) + (k - r) * q = n^2 := by
          have hadd : r + (k - r) = k := by omega
          calc r * (q + 1) + (k - r) * q = (r + (k - r)) * q + r := by ring
            _ = k * q + r := by rw [hadd]
            _ = n^2 := hdiv
        calc n^2 = r * (q + 1) + (k - r) * q := hkr.symm
          _ ≤ r * (7 * ((q + 1) / 4)) + (k - r) * (7 * (q / 4)) :=
            Nat.add_le_add (Nat.mul_le_mul_left r h7b) (Nat.mul_le_mul_left (k - r) h7a)
          _ = 7 * (r * ((q + 1) / 4) + (k - r) * (q / 4)) := by ring
      have h7A : 7 * (t₁ * t₂) < n^2 := by
        have h1 : 7 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        have h2 : n^2 = n * n := by ring
        omega
      omega
  -- Show odd ≤ F = (n - 2 * t₁) * (n - 2 * t₂)
  set F := (n - 2 * t₁) * (n - 2 * t₂)
  have h5F : n^2 ≤ 5 * F ∧ n^2 ≤ 3 * F + 4 * n + 8 * f + 12 := by
    by_cases hn36 : 36 ≤ n
    · have hf6 : 6 ≤ f := by
        by_contra hlt
        have hle6 : f + 1 ≤ 6 := by omega
        have : (f + 1) * (f + 1) ≤ 6 * 6 := Nat.mul_le_mul hle6 hle6
        omega
      have hle_t1 : t₁ ≤ f := by dsimp only [t₁]; split_ifs <;> omega
      have hle_t2 : t₂ ≤ f + 1 := by dsimp only [t₂]; split_ifs <;> omega
      have hF_ge : (n - 2 * f) * (n - 2 * (f + 1)) ≤ F :=
        Nat.mul_le_mul (by omega) (by omega)
      have h52 : 5 * (2 * (f + 1)) ≤ 2 * n := by
        have : 6 * f ≤ f * f := Nat.mul_le_mul_right f hf6
        omega
      have h3n1 : 3 * n ≤ 5 * (n - 2 * f) := by omega
      have h3n2 : 3 * n ≤ 5 * (n - 2 * (f + 1)) := by omega
      have h25F : 9 * n^2 ≤ 25 * F := by
        calc 9 * n^2 = (3 * n) * (3 * n) := by ring
          _ ≤ (5 * (n - 2 * f)) * (5 * (n - 2 * (f + 1))) := Nat.mul_le_mul h3n1 h3n2
          _ = 25 * ((n - 2 * f) * (n - 2 * (f + 1))) := by ring
          _ ≤ 25 * F := Nat.mul_le_mul_left 25 hF_ge
      constructor <;> omega
    · have hf_le5 : f ≤ 5 := by
        by_contra hgt
        have : 6 * 6 ≤ f * f := Nat.mul_le_mul (by omega) (by omega)
        omega
      dsimp only [F, t₁, t₂]
      interval_cases f
      · -- f = 3, 11 ≤ n ≤ 15
        split_ifs with h1 h2
        · omega
        · have hn1 : n = 11 ∨ n = 12 := by omega
          rcases hn1 with rfl | rfl <;> norm_num
        · have hn2 : n = 13 ∨ n = 14 ∨ n = 15 := by omega
          rcases hn2 with rfl | rfl | rfl <;> norm_num
      · -- f = 4, 16 ≤ n ≤ 24
        split_ifs with h1 h2
        · subst h1; norm_num
        · have hn4 : n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
          rcases hn4 with rfl | rfl | rfl | rfl <;> norm_num
        · have hn4 : n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
          rcases hn4 with rfl | rfl | rfl | rfl <;> norm_num
      · -- f = 5, 25 ≤ n ≤ 35
        split_ifs with h1 h2
        · subst h1; norm_num
        · have hn5 : n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 := by omega
          rcases hn5 with rfl | rfl | rfl | rfl | rfl <;> norm_num
        · have hn5 : n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 := by omega
          rcases hn5 with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hodd : (if (q + 1) % 2 = 1 then r else 0) + (if q % 2 = 1 then k - r else 0) ≤ F := by
    by_cases hq_eq3 : q = 3
    · rw [hq_eq3] at hdiv ⊢
      simp only [show (3 + 1) % 2 = 0 by decide, show 3 % 2 = 1 by decide,
        zero_ne_one, ↓reduceIte, zero_add]
      have h3odd : 3 * (k - r) ≤ n^2 - 4 * n - 8 * f - 12 := by omega
      omega
    · by_cases hq_eq4 : q = 4
      · rw [hq_eq4] at hdiv ⊢
        simp only [show (4 + 1) % 2 = 1 by decide, show 4 % 2 = 0 by decide,
          zero_ne_one, ↓reduceIte, add_zero]
        have h5r : 5 * r ≤ n^2 := by omega
        omega
      · have hq5 : 5 ≤ q := by omega
        have h5k : 5 * k ≤ n^2 := by
          have : k * 5 ≤ k * q := Nat.mul_le_mul_left k hq5
          omega
        have hle_k : (if (q + 1) % 2 = 1 then r else 0) + (if q % 2 = 1 then k - r else 0) ≤ k := by
          split_ifs <;> omega
        omega
  exact lower_bound_rect (by omega) hk1 ht₁_ge ht₂_ge h2t₁ h2t₂ harea hcap4 hodd

private def rectCheck (n k t₁ t₂ : ℕ) : Bool :=
  decide (1 ≤ t₁) && decide (1 ≤ t₂) && decide (2 * t₁ ≤ n) && decide (2 * t₂ ≤ n) &&
  decide (max 2 ((n + t₁) / (t₁ + 1)) * max 2 ((n + t₂) / (t₂ + 1)) < n) &&
  decide (t₁ * t₂ ≤ (n^2 % k) * ((n^2 / k + 1) / 4) + (k - n^2 % k) * ((n^2 / k) / 4)) &&
  decide ((if (n^2 / k + 1) % 2 = 1 then n^2 % k else 0) +
          (if (n^2 / k) % 2 = 1 then k - n^2 % k else 0) ≤ (n - 2 * t₁) * (n - 2 * t₂))

private lemma lower_bound_of_rectCheck {n k t₁ t₂ : ℕ} (hn : 5 ≤ n) (hk : 1 ≤ k)
    (hok : rectCheck n k t₁ t₂ = true) :
    ∃ M ∈ validColorings n k, IsEmpty (Snake M) := by
  unfold rectCheck at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hok
  exact lower_bound_rect hn hk h1 h2 h3 h4 h5 h6 h7

private lemma small_rect_5 :
    (List.range 5).all (fun k => decide (k < 1) || rectCheck 5 k 2 2) = true := rfl
private lemma small_rect_6 :
    (List.range 7).all (fun k => decide (k < 1) || rectCheck 6 k 2 2) = true := rfl
private lemma small_rect_7 :
    (List.range 12).all (fun k => decide (k < 1 ∨ k ∈ [7, 9, 10, 11]) || rectCheck 7 k 2 3) = true := rfl
private lemma small_rect_8 :
    (List.range 17).all (fun k => decide (k < 1 ∨ k = 13) || rectCheck 8 k 2 3) = true := rfl
private lemma small_rect_9 :
    (List.range 22).all (fun k => decide (k < 1 ∨ k ∈ [9, 11, 12, 15, 16, 17, 18]) || rectCheck 9 k 2 4) = true := rfl
private lemma small_rect_10 :
    (List.range 28).all (fun k => decide (k < 1 ∨ k = 20) || rectCheck 10 k 3 3) = true := rfl

private lemma nat_sqrt_eq_of_bounds {n s : ℕ} (h1 : s * s ≤ n) (h2 : n < (s + 1) * (s + 1)) :
    Nat.sqrt n = s := by
  have hle := Nat.sqrt_le n
  have hlt := Nat.lt_succ_sqrt n
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : Nat.sqrt n + 1 ≤ s := by omega
    nlinarith
  · have : s + 1 ≤ Nat.sqrt n := by omega
    nlinarith

private lemma lower_bound (n : ℕ) (hn : n ≥ 5) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : 3 * k + n + 2 * Nat.floor (Real.sqrt n) + 3 ≤ n^2) :
    ∃ M ∈ validColorings n k, IsEmpty (Snake M) := by
  rw [floor_sqrt_eq_isqrt] at hk
  by_cases hn11 : 11 ≤ n
  · exact lower_bound_ge11_aux n (Nat.sqrt n) k hn11 hk1 (Nat.sqrt_le n) (Nat.lt_succ_sqrt n) hk
  · have hn_le10 : n ≤ 10 := by omega
    interval_cases n
    · -- n = 5
      have hs : Nat.sqrt 5 = 2 := nat_sqrt_eq_of_bounds (by norm_num) (by norm_num)
      rw [hs] at hk
      have hkl : k < 5 := by omega
      have h := List.all_eq_true.mp small_rect_5 k (List.mem_range.mpr hkl)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      exact lower_bound_of_rectCheck (by omega) hk1 (h.resolve_left (by omega))
    · -- n = 6
      have hs : Nat.sqrt 6 = 2 := nat_sqrt_eq_of_bounds (by norm_num) (by norm_num)
      rw [hs] at hk
      by_cases h7 : k = 7
      · subst h7; exact witness_of_checkWitness2D (by omega) witM_6_7 witR_6_7 wit_ok_6_7
      · have hkl : k < 7 := by omega
        have h := List.all_eq_true.mp small_rect_6 k (List.mem_range.mpr hkl)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        exact lower_bound_of_rectCheck (by omega) hk1 (h.resolve_left (by omega))
    · -- n = 7
      have hs : Nat.sqrt 7 = 2 := nat_sqrt_eq_of_bounds (by norm_num) (by norm_num)
      rw [hs] at hk
      by_cases h7 : k = 7
      · subst h7; exact witness_of_checkWitness2D (by omega) witM_7_7 witR_7_7 wit_ok_7_7
      · by_cases h9 : k = 9
        · subst h9; exact witness_of_checkWitness2D (by omega) witM_7_9 witR_7_9 wit_ok_7_9
        · by_cases h10 : k = 10
          · subst h10; exact witness_of_checkWitness2D (by omega) witM_7_10 witR_7_10 wit_ok_7_10
          · by_cases h11 : k = 11
            · subst h11; exact witness_of_checkWitness2D (by omega) witM_7_11 witR_7_11 wit_ok_7_11
            · have hkl : k < 12 := by omega
              have h := List.all_eq_true.mp small_rect_7 k (List.mem_range.mpr hkl)
              simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
              exact lower_bound_of_rectCheck (by omega) hk1 (h.resolve_left (by omega))
    · -- n = 8
      have hs : Nat.sqrt 8 = 2 := nat_sqrt_eq_of_bounds (by norm_num) (by norm_num)
      rw [hs] at hk
      by_cases h13 : k = 13
      · subst h13; exact witness_of_checkWitness2D (by omega) witM_8_13 witR_8_13 wit_ok_8_13
      · have hkl : k < 17 := by omega
        have h := List.all_eq_true.mp small_rect_8 k (List.mem_range.mpr hkl)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        exact lower_bound_of_rectCheck (by omega) hk1 (h.resolve_left (by omega))
    · -- n = 9
      have hs : Nat.sqrt 9 = 3 := nat_sqrt_eq_of_bounds (by norm_num) (by norm_num)
      rw [hs] at hk
      by_cases h9 : k = 9
      · subst h9; exact witness_of_checkWitness2D (by omega) witM_9_9 witR_9_9 wit_ok_9_9
      · by_cases h11 : k = 11
        · subst h11; exact witness_of_checkWitness2D (by omega) witM_9_11 witR_9_11 wit_ok_9_11
        · by_cases h12 : k = 12
          · subst h12; exact witness_of_checkWitness2D (by omega) witM_9_12 witR_9_12 wit_ok_9_12
          · by_cases h15 : k = 15
            · subst h15; exact witness_of_checkWitness2D (by omega) witM_9_15 witR_9_15 wit_ok_9_15
            · by_cases h16 : k = 16
              · subst h16; exact witness_of_checkWitness2D (by omega) witM_9_16 witR_9_16 wit_ok_9_16
              · by_cases h17 : k = 17
                · subst h17; exact witness_of_checkWitness2D (by omega) witM_9_17 witR_9_17 wit_ok_9_17
                · by_cases h18 : k = 18
                  · subst h18; exact witness_of_checkWitness2D (by omega) witM_9_18 witR_9_18 wit_ok_9_18
                  · have hkl : k < 22 := by omega
                    have h := List.all_eq_true.mp small_rect_9 k (List.mem_range.mpr hkl)
                    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
                    exact lower_bound_of_rectCheck (by omega) hk1 (h.resolve_left (by omega))
    · -- n = 10
      have hs : Nat.sqrt 10 = 3 := nat_sqrt_eq_of_bounds (by norm_num) (by norm_num)
      rw [hs] at hk
      by_cases h20 : k = 20
      · subst h20; exact witness_of_checkWitness2D (by omega) witM_10_20 witR_10_20 wit_ok_10_20
      · have hkl : k < 28 := by omega
        have h := List.all_eq_true.mp small_rect_10 k (List.mem_range.mpr hkl)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        exact lower_bound_of_rectCheck (by omega) hk1 (h.resolve_left (by omega))

private lemma assembly (n : ℕ) (hn : n ≥ 5) : |(3 * a n - n^2 : ℤ)| ≤ n + 2 * √ n + 3 := by
  set f : ℕ := Nat.floor (Real.sqrt n) with hf
  set S : Set ℕ := { k : ℕ | k ≥ 1 ∧ ∀ M ∈ validColorings n k, Nonempty (Snake M) } with hS
  have ha_def : a n = sInf S := by simp [hS, a]
  set k0 : ℕ := n^2 / 3 + 1 with hk0
  have hk0mem : k0 ∈ S := by
    refine ⟨by omega, ?_⟩
    apply upper_bound n hn
    omega
  have hne : S.Nonempty := ⟨k0, hk0mem⟩
  have hmem : a n ∈ S := by rw [ha_def]; exact Nat.sInf_mem hne
  have ha1 : 1 ≤ a n := hmem.1
  have haprop : ∀ M ∈ validColorings n (a n), Nonempty (Snake M) := hmem.2
  have hle : a n ≤ k0 := by
    rw [ha_def]; exact Nat.sInf_le hk0mem
  have h3a : 3 * a n ≤ n^2 + 3 := by omega
  have hub : (3 * (a n : ℤ) - (n : ℤ)^2) ≤ (n : ℤ) + 2 * (f : ℤ) + 3 := by
    have h : (3 * (a n : ℤ)) ≤ ((n^2 + 3 : ℕ) : ℤ) := by exact_mod_cast h3a
    push_cast at h ⊢
    linarith
  have hnle : ¬ (3 * a n + n + 2 * f + 3 ≤ n^2) := by
    intro h
    obtain ⟨M, hM, hE⟩ := lower_bound n hn (a n) ha1 h
    exact hE.false (haprop M hM).some
  have hlt : n^2 < 3 * a n + n + 2 * f + 3 := Nat.lt_of_not_le hnle
  have hlb : -((n : ℤ) + 2 * (f : ℤ) + 3) ≤ 3 * (a n : ℤ) - (n : ℤ)^2 := by
    have h : ((n^2 : ℕ) : ℤ) < ((3 * a n + n + 2 * f + 3 : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at h ⊢
    linarith
  have habs : |(3 * a n - n^2 : ℤ)| ≤ (n : ℤ) + 2 * (f : ℤ) + 3 := by
    rw [abs_le]
    constructor <;> linarith
  have hfl : ((f : ℤ) : ℝ) ≤ Real.sqrt n := by
    have := Nat.floor_le (Real.sqrt_nonneg n)
    simpa [hf] using this
  have hcast : (((n : ℤ) + 2 * (f : ℤ) + 3 : ℤ) : ℝ) = (n : ℝ) + 2 * ((f : ℤ) : ℝ) + 3 := by
    push_cast; ring
  calc |(3 * a n - n^2 : ℤ)| = ((((|(3 * a n - n^2 : ℤ)| : ℤ)) : ℝ)) := by simp
    _ ≤ ((((n : ℤ) + 2 * (f : ℤ) + 3 : ℤ)) : ℝ) := by exact_mod_cast habs
    _ = (n : ℝ) + 2 * ((f : ℤ) : ℝ) + 3 := hcast
    _ ≤ (n : ℝ) + 2 * Real.sqrt n + 3 := by linarith

end PB018

theorem PBAdvanced018 (n : ℕ) (hn : n ≥ 5) : |(3 * a n - n^2 : ℤ)| ≤ n + 2 * √ n + 3 :=
  PB018.assembly n hn
