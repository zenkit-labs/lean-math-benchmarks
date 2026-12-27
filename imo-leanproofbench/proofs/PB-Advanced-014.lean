import Mathlib

open Relation

/--
The single-step operation in the problem: either adding 2 or multiplying by 3.
-/
def operation (x x' : ℕ) : Prop :=
  x' = x + 2 ∨ x' = 3 * x

/--
A single step in the blackboard game, applied simultaneously to both numbers.
We define the relation on pairs of natural numbers.
-/
def single_step (p q : ℕ × ℕ) : Prop :=
  operation p.fst q.fst ∧ operation p.snd q.snd

/--
The pair `q` is reachable from `p` if it can be obtained by a finite sequence of steps.
This is the reflexive and transitive closure of the `single_step` relation.
-/
def reachable (p q : ℕ × ℕ) : Prop :=
  ReflTransGen single_step p q

/--
A pair of numbers `(a, b)` can eventually be made equal if there exists some number `x`
such that the state `(x, x)` is reachable from the initial state `(a, b)`.
-/
def eventually_equal (a b : ℕ) : Prop :=
  ∃ x : ℕ, reachable (a, b) (x, x)

/--
The property characterizing the pairs (a, b) that can eventually be made equal,
as given in the answer: Either both are even, or both are odd and congruent modulo 4.
-/
def good_pair (a b : ℕ) : Prop :=
  (a % 2 = 0 ∧ b % 2 = 0) ∨ (a % 2 = 1 ∧ b % 2 = 1 ∧ a % 4 = b % 4)

private def applyOp (o : Bool) (x : ℕ) : ℕ :=
  if o then 3 * x else x + 2

private def step2 (o : Bool × Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  (applyOp o.1 p.1, applyOp o.2 p.2)

private def exec : List (Bool × Bool) → ℕ × ℕ → ℕ × ℕ
  | [], p => p
  | o :: L, p => exec L (step2 o p)

private def runOne (L : List Bool) (x : ℕ) : ℕ :=
  L.foldl (fun y o => applyOp o y) x

private def pattern (k r : ℕ) : List Bool :=
  List.replicate k false ++ [true] ++ List.replicate r false

private lemma single_step_step2 (p : ℕ × ℕ) (o : Bool × Bool) :
    single_step p (step2 o p) := by
  rcases p with ⟨x, y⟩
  rcases o with ⟨o₁, o₂⟩
  cases o₁ <;> cases o₂ <;> simp [single_step, operation, step2, applyOp]

private lemma exec_reachable (L : List (Bool × Bool)) (p : ℕ × ℕ) :
    reachable p (exec L p) := by
  induction L generalizing p with
  | nil => exact ReflTransGen.refl
  | cons o L ih =>
      exact ReflTransGen.head (single_step_step2 p o) (ih (step2 o p))

private lemma exec_zip (L₁ L₂ : List Bool) (p : ℕ × ℕ)
    (h : L₁.length = L₂.length) :
    exec (List.zip L₁ L₂) p = (runOne L₁ p.1, runOne L₂ p.2) := by
  induction L₁ generalizing L₂ p with
  | nil =>
      cases L₂ with
      | nil => simp [exec, runOne]
      | cons _ _ => simp at h
  | cons o₁ L₁ ih =>
      cases L₂ with
      | nil => simp at h
      | cons o₂ L₂ =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp only [List.zip_cons_cons, exec, runOne, step2, List.foldl_cons]
          exact ih L₂ (applyOp o₁ p.1, applyOp o₂ p.2) h

private lemma runOne_replicate_false (k x : ℕ) :
    runOne (List.replicate k false) x = x + 2 * k := by
  induction k generalizing x with
  | zero => simp [runOne]
  | succ k ih =>
      rw [List.replicate_succ]
      simp only [runOne, List.foldl_cons, applyOp, Bool.false_eq_true, ↓reduceIte]
      change runOne (List.replicate k false) (x + 2) = x + 2 * (k + 1)
      rw [ih (x + 2)]
      omega

private lemma runOne_append (L₁ L₂ : List Bool) (x : ℕ) :
    runOne (L₁ ++ L₂) x = runOne L₂ (runOne L₁ x) := by
  simp [runOne, List.foldl_append]

private lemma runOne_pattern (k r x : ℕ) :
    runOne (pattern k r) x = 3 * x + 6 * k + 2 * r := by
  rw [pattern, runOne_append, runOne_append, runOne_replicate_false, runOne_replicate_false]
  simp only [runOne, List.foldl_cons, List.foldl_nil, applyOp, ↓reduceIte]
  ring

private lemma reachable_of_patterns (a b k r l s : ℕ)
    (hlen : k + 1 + r = l + 1 + s) :
    reachable (a, b) (3 * a + 6 * k + 2 * r, 3 * b + 6 * l + 2 * s) := by
  have hz := exec_reachable (List.zip (pattern k r) (pattern l s)) (a, b)
  have hlenz : (pattern k r).length = (pattern l s).length := by
    simp [pattern]; omega
  rw [exec_zip _ _ _ hlenz, runOne_pattern, runOne_pattern] at hz
  exact hz

private lemma reachable_same_mod4 (a b : ℕ) (h : a % 4 = b % 4) :
    eventually_equal a b := by
  rcases le_total a b with hle | hle
  · let d := (b - a) / 4
    have hba : b = a + 4 * d := by omega
    have hr := reachable_of_patterns a b (3 * d) 0 0 (3 * d) (by omega)
    have h1 : 3 * a + 6 * (3 * d) + 2 * 0 = 3 * a + 18 * d := by ring
    have h2 : 3 * b + 6 * 0 + 2 * (3 * d) = 3 * a + 18 * d := by rw [hba]; ring
    rw [h1, h2] at hr
    exact ⟨3 * a + 18 * d, hr⟩
  · let d := (a - b) / 4
    have hab : a = b + 4 * d := by omega
    have hr := reachable_of_patterns a b 0 (3 * d) (3 * d) 0 (by omega)
    have h1 : 3 * a + 6 * 0 + 2 * (3 * d) = 3 * b + 18 * d := by rw [hab]; ring
    have h2 : 3 * b + 6 * (3 * d) + 2 * 0 = 3 * b + 18 * d := by ring
    rw [h1, h2] at hr
    exact ⟨3 * b + 18 * d, hr⟩

private lemma parity_of_operation (x x' : ℕ) (h : operation x x') :
    x' % 2 = x % 2 := by
  rcases h with rfl | rfl <;> omega

private lemma odd_mod4_of_operation (x x' : ℕ) (hx : x % 2 = 1)
    (h : operation x x') : x' % 4 = (x % 4 + 2) % 4 := by
  rcases h with rfl | rfl <;> omega

private lemma good_pair_single_step_iff (p q : ℕ × ℕ)
    (h : single_step p q) : good_pair p.1 p.2 ↔ good_pair q.1 q.2 := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨x', y'⟩
  rcases h with ⟨hx, hy⟩
  have hpx := parity_of_operation x x' hx
  have hpy := parity_of_operation y y' hy
  simp only [good_pair]
  by_cases hx1 : x % 2 = 1 <;> by_cases hy1 : y % 2 = 1
  · have hx4 := odd_mod4_of_operation x x' hx1 hx
    have hy4 := odd_mod4_of_operation y y' hy1 hy
    omega
  · omega
  · omega
  · omega

private lemma good_pair_of_reachable (p q : ℕ × ℕ) (h : reachable p q)
    (hq : good_pair q.1 q.2) : good_pair p.1 p.2 := by
  induction h with
  | refl => exact hq
  | tail _ hstep ih =>
      exact ih ((good_pair_single_step_iff _ _ hstep).mpr hq)

/--
The main theorem: Two distinct positive integers a and b can be made equal
if and only if they satisfy the `good_pair` property.
The hypothesis requires a and b to be positive and distinct, as stated in the problem.
Note: If a and b were allowed to be equal initially, `eventually_equal a a` would be trivally true
via zero steps, and the `good_pair` condition would still hold for any positive `a`.
-/
theorem PBAdvanced014 (a b : ℕ) (h_pos : a > 0 ∧ b > 0) (h_ne : a ≠ b) :
    eventually_equal a b ↔ good_pair a b := by
  constructor
  · rintro ⟨x, hx⟩
    have hgoodx : good_pair x x := by
      simp only [good_pair]
      by_cases h : x % 2 = 0
      · left; exact ⟨h, h⟩
      · right; exact ⟨by omega, by omega, by simp⟩
    exact good_pair_of_reachable (a, b) (x, x) hx hgoodx
  · intro hgood
    rcases hgood with ⟨ha2, hb2⟩ | ⟨_, _, h4⟩
    · by_cases h4 : a % 4 = b % 4
      · exact reachable_same_mod4 a b h4
      · by_cases ha4 : a % 4 = 0
        · have hb4 : b % 4 = 2 := by omega
          have hstep : single_step (a, b) (3 * a, b + 2) := by
            simp [single_step, operation]
          have hmod : (3 * a) % 4 = (b + 2) % 4 := by omega
          rcases reachable_same_mod4 (3 * a) (b + 2) hmod with ⟨x, hx⟩
          exact ⟨x, ReflTransGen.head hstep hx⟩
        · have ha4' : a % 4 = 2 := by omega
          have hb4 : b % 4 = 0 := by omega
          have hstep : single_step (a, b) (a + 2, 3 * b) := by
            simp [single_step, operation]
          have hmod : (a + 2) % 4 = (3 * b) % 4 := by omega
          rcases reachable_same_mod4 (a + 2) (3 * b) hmod with ⟨x, hx⟩
          exact ⟨x, ReflTransGen.head hstep hx⟩
    · exact reachable_same_mod4 a b h4
