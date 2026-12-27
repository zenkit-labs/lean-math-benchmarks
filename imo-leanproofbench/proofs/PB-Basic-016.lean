import Mathlib

/-
101 stones are arranged in a circle, numbered 1 through 101 in order (so that stone 1 is next to stone 101). Each stone is painted either red, white, or blue. Initially, stone 101 is the only blue stone. Among the remaining stones, even-numbered stones are red, and odd-numbered stones are white.

We perform a sequence of modifications to the coloring, where in each step, we may choose a stone and repaint it a different color, as long as we ensure that no two adjacent stones are ever the same color. Prove that it is not possible to eventually reach a state where again stone 101 is the only blue stone, but among the remaining stones, all even-numbered stones are white and all odd-numbered stones are red."
-/
open Relation

inductive Color
| red
| white
| blue
deriving DecidableEq

def Coloring := Fin 101 → Color

-- a coloring is valid if no adjacent stones have the same color
def Coloring.Valid (coloring : Coloring) :=
  ∀ i : Fin 101, coloring i ≠ coloring (i+1)

-- the initial coloring, we swap even / odd from the problem statement because we use 0-based indexing
def Coloring.initial : Coloring := fun i ↦
  if i = 100 then .blue else if i % 2 = 1 then .red else .white
-- the final coloring is the same but with white & red swapped
def Coloring.final : Coloring := fun i ↦
  if i = 100 then .blue else if i % 2 = 1 then .white else .red

-- `c2` can be obtained with a single step from `c1`
def Coloring.Step (c1 c2 : Coloring) : Prop :=
  ∃ i : Fin 101, c2.Valid ∧ ∀ j, j ≠ i ↔ c1 j = c2 j

private def sgn : Color → Color → ℤ
| .red, .white => 1
| .red, .blue => -1
| .white, .red => -1
| .white, .blue => 1
| .blue, .red => 1
| .blue, .white => -1
| _, _ => 0

private def swapRW : Color → Color
| .red => .white
| .white => .red
| .blue => .blue

private def inv (c : Coloring) : ℤ := ∑ j : Fin 101, sgn (c j) (c (j+1))

private lemma sgn_swapRW (a b : Color) : sgn (swapRW a) (swapRW b) = - sgn a b := by
  cases a <;> cases b <;> rfl

private lemma final_eq_swapRW_initial (i : Fin 101) :
    Coloring.final i = swapRW (Coloring.initial i) := by
  unfold Coloring.final Coloring.initial swapRW
  split_ifs <;> rfl

private lemma inv_final_eq_neg_initial : inv Coloring.final = - inv Coloring.initial := by
  unfold inv
  simp_rw [final_eq_swapRW_initial, sgn_swapRW, Finset.sum_neg_distrib]

private lemma sgn_cast_zmod2 (a b : Color) (h : a ≠ b) : (sgn a b : ZMod 2) = 1 := by
  cases a <;> cases b <;> first | exact absurd rfl h | decide

private lemma local_identity : ∀ (z y x c : Color),
    x ≠ y → x ≠ z → c ≠ z → c ≠ y → c ≠ x →
    sgn c y + sgn z c - sgn x y - sgn z x = 0 := by
  intro z y x c
  cases z <;> cases y <;> cases x <;> cases c <;> decide

private lemma predF_ne (i : Fin 101) : i - 1 ≠ i := by
  intro h
  have h1 : (-1 : Fin 101) = 0 := by
    have := congrArg (fun x => x - i) h
    simpa [sub_eq_add_neg, add_assoc] using this
  exact absurd h1 (by decide)

private lemma add_one_ne (i : Fin 101) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin 101) = 0 := by
    have := congrArg (fun x => x - i) h
    simpa [sub_eq_add_neg, add_assoc] using this
  exact absurd h1 (by decide)

private lemma add_one_eq_pred (j i : Fin 101) (h : j + 1 = i) : j = i - 1 :=
  eq_sub_of_add_eq h

private lemma predF_add_one (i : Fin 101) : (i - 1) + 1 = i := sub_add_cancel i 1

private lemma inv_step {c1 c2 : Coloring} (h1 : c1.Valid) (hs : Coloring.Step c1 c2) :
    inv c1 = inv c2 := by
  obtain ⟨i, h2, heq⟩ := hs
  let p : Fin 101 := i - 1
  have hxcc : c1 i ≠ c2 i := by
    intro h; exact (heq i).mpr h rfl
  have hi1ne : i + 1 ≠ i := add_one_ne i
  have hpi_ne : p ≠ i := predF_ne i
  have hp1 : p + 1 = i := predF_add_one i
  have hc1_i1 : c1 (i+1) = c2 (i+1) := (heq (i+1)).mp hi1ne
  have hc_p : c1 p = c2 p := (heq p).mp hpi_ne
  have h1_i : c1 i ≠ c1 (i+1) := h1 i
  have h1_p : c1 p ≠ c1 (p+1) := h1 p
  rw [hp1] at h1_p
  have h2_i : c2 i ≠ c2 (i+1) := h2 i
  have h2_p : c2 p ≠ c2 (p+1) := h2 p
  rw [hp1] at h2_p
  have hloc := local_identity (c1 p) (c1 (i+1)) (c1 i) (c2 i)
    h1_i (Ne.symm h1_p)
    (by rw [hc_p]; exact Ne.symm h2_p)
    (by rw [hc1_i1]; exact h2_i)
    (Ne.symm hxcc)
  let d : Fin 101 → ℤ := fun j => sgn (c2 j) (c2 (j+1)) - sgn (c1 j) (c1 (j+1))
  have hzero : ∀ j : Fin 101, j ≠ i → j ≠ p → d j = 0 := by
    intro j hji hjp
    have hj1 : j + 1 ≠ i := by
      intro h; exact hjp (add_one_eq_pred j i h)
    have hcj : c1 j = c2 j := (heq j).mp hji
    have hcj1 : c1 (j+1) = c2 (j+1) := (heq (j+1)).mp hj1
    simp [d, hcj, hcj1]
  have hsub : ∑ j ∈ ({i, p} : Finset (Fin 101)), d j = ∑ j : Fin 101, d j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp at hx
    exact hzero x hx.1 hx.2
  have hpair : ∑ j ∈ ({i, p} : Finset (Fin 101)), d j = d i + d p := by
    rw [Finset.sum_pair (Ne.symm hpi_ne)]
  have hdi : d i = sgn (c2 i) (c1 (i+1)) - sgn (c1 i) (c1 (i+1)) := by
    simp [d, ← hc1_i1]
  have hdp : d p = sgn (c1 p) (c2 i) - sgn (c1 p) (c1 i) := by
    simp [d, hp1, ← hc_p]
  have hdip : d i + d p = 0 := by
    rw [hdi, hdp]; linarith
  have hdiff : inv c2 - inv c1 = ∑ j : Fin 101, d j := by
    simp [inv, d, Finset.sum_sub_distrib]
  rw [← hsub, hpair] at hdiff
  linarith

private lemma rtg_valid {a b : Coloring} (h : ReflTransGen Coloring.Step a b) (ha : a.Valid) :
    b.Valid := by
  induction h with
  | refl => exact ha
  | tail _ hs _ => obtain ⟨_, hv, _⟩ := hs; exact hv

private lemma rtg_inv_eq {a b : Coloring} (h : ReflTransGen Coloring.Step a b) (ha : a.Valid) :
    inv a = inv b := by
  induction h with
  | refl => rfl
  | tail hprev hs ih =>
      have hv : _ := rtg_valid hprev ha
      rw [ih, inv_step hv hs]

private lemma initial_valid : Coloring.initial.Valid := by
  intro i
  revert i
  decide

-- The main problem: the final coloring is not reachable, that is, the edge (initial, final)
-- is not in the transitive closure.
theorem PBBasic016 : ¬ ReflTransGen Coloring.Step .initial .final := by
  intro h
  have hS : inv Coloring.initial = inv Coloring.final := rtg_inv_eq h initial_valid
  rw [inv_final_eq_neg_initial] at hS
  have hzero : inv Coloring.initial = 0 := by linarith
  have hmod : (inv Coloring.initial : ZMod 2) = 1 := by
    unfold inv
    push_cast
    have h1 : ∀ j : Fin 101, (sgn (Coloring.initial j) (Coloring.initial (j + 1)) : ZMod 2) = 1 :=
      fun j => sgn_cast_zmod2 _ _ (initial_valid j)
    simp_rw [h1]
    simp
    decide
  rw [hzero] at hmod
  exact absurd hmod (by decide)
