import Mathlib

open scoped Finset

set_option autoImplicit false

-- Verbatim definitions from imo_2012_p3_statement.lean
structure AliceStrategy where
  N : ℕ
  x : Fin N
  nextAnswer : List (Set (Fin N) × Bool) → Set (Fin N) → Bool

structure BobStrategy where
  nextQuestion N : List (Set (Fin N) × Bool) → Set (Fin N)
  guess N : List (Set (Fin N) × Bool) → Finset (Fin N)

variable {k n : ℕ}

def history (A : AliceStrategy) (B : BobStrategy) : ℕ → List (Set (Fin A.N) × Bool)
  | 0 => []
  | t + 1 =>
    (B.nextQuestion A.N (history A B t),
      A.nextAnswer (history A B t) (B.nextQuestion A.N (history A B t)))
        :: history A B t

def AliceStrategy.IsValid (A : AliceStrategy) (B : BobStrategy) (k : ℕ) : Prop :=
  ∀ t₀ : ℕ, ∃ t ∈ Finset.Ico t₀ (t₀ + k),
    A.nextAnswer (history A B t) (B.nextQuestion A.N (history A B t))
      = (A.x ∈ B.nextQuestion A.N (history A B t))

def BobStrategy.IsValid (A : AliceStrategy) (B : BobStrategy) (n t : ℕ) : Prop :=
  #(B.guess A.N (history A B t)) ≤ n

def BobStrategy.IsWinning (B : BobStrategy) (k n : ℕ) : Prop :=
  ∀ (A : AliceStrategy), A.IsValid B k → ∃ t, B.IsValid A n t ∧ A.x ∈ B.guess A.N (history A B t)

-- Counterexample: Bob simply guesses {t} at step t, winning for every k and every n ≥ 1.
private def cheatBob : BobStrategy where
  nextQuestion _ _ := ∅
  guess N hist :=
    if h : hist.length < N then {⟨hist.length, h⟩} else ∅

private lemma history_length (A : AliceStrategy) (B : BobStrategy) (t : ℕ) :
    (history A B t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [history, ih]

private lemma cheatBob_isWinning (k n : ℕ) (hn : 1 ≤ n) : cheatBob.IsWinning k n := by
  intro A _
  refine ⟨A.x.val, ?_, ?_⟩
  · simp only [BobStrategy.IsValid, cheatBob, history_length, A.x.isLt, dite_true, Finset.card_singleton]
    exact hn
  · simp only [cheatBob, history_length, A.x.isLt, dite_true, Finset.mem_singleton, Fin.eta]

theorem imo_2012_p3_is_false :
    ¬ ((∀ k n, 2 ^ k ≤ n → ∃ B : BobStrategy, B.IsWinning k n) ∧
      ∃ k₀,
        ∀ k ≥ k₀,
          ∃ n : ℕ, n ≥ (1.99 : ℝ) ^ k ∧
            ∀ B : BobStrategy, ¬ B.IsWinning k n) := by
  rintro ⟨_, k₀, hk₀⟩
  obtain ⟨n, hn_ge, hno⟩ := hk₀ k₀ (le_refl k₀)
  have h1 : (1 : ℝ) ≤ (1.99 : ℝ) ^ k₀ := one_le_pow₀ (by norm_num)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := h1.trans hn_ge
    exact_mod_cast this
  exact hno cheatBob (cheatBob_isWinning k₀ n hn1)

#print axioms imo_2012_p3_is_false
