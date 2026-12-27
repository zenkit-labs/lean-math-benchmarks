import Mathlib

abbrev hackmath_9_solution : ℕ := 126

namespace Hackmath9

def W (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range (n + 1))).filter
    (fun f => ∑ i, f i = n)

lemma mem_W {k n : ℕ} {f : Fin k → ℕ} : f ∈ W k n ↔ ∑ i, f i = n := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    rw [W, Finset.mem_filter]
    refine ⟨?_, h⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    apply Nat.lt_succ_of_le
    calc
      f i ≤ ∑ j, f j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)
      _ = n := h

lemma card_W_zero (n : ℕ) : (W 0 n).card = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    have hW : W 0 0 = {Fin.elim0} := by
      ext f
      simp only [mem_W, Fin.sum_univ_zero, Finset.mem_singleton, true_iff]
      funext i
      exact i.elim0
    simp [hW]
  · have hW : W 0 n = ∅ := by
      ext f
      simp only [mem_W, Fin.sum_univ_zero, Finset.notMem_empty, iff_false]
      exact Ne.symm hn
    simp [hn, hW]

lemma snoc_inj (k j : ℕ) :
    Function.Injective (fun g : Fin k → ℕ => Fin.snoc (α := fun _ => ℕ) g j) := by
  intro g h hgh
  funext i
  have := congrFun hgh i.castSucc
  simpa [Fin.snoc_castSucc] using this

lemma card_W_succ (k n : ℕ) :
    (W (k + 1) n).card =
      ∑ j ∈ Finset.range (n + 1), (W k (n - j)).card := by
  let t : ℕ → Finset (Fin (k + 1) → ℕ) :=
    fun j => (W k (n - j)).image (fun g => Fin.snoc (α := fun _ => ℕ) g j)
  have hset : W (k + 1) n = (Finset.range (n + 1)).biUnion t := by
    ext q
    constructor
    · intro hq
      have hsum : ∑ i, q i = n := mem_W.mp hq
      let j := q (Fin.last k)
      let g : Fin k → ℕ := Fin.init q
      have hqsplit : (∑ i : Fin k, g i) + j = n := by
        simpa [g, j, Fin.sum_univ_castSucc] using hsum
      have hjle : j ≤ n := by omega
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), ?_⟩
      rw [Finset.mem_image]
      refine ⟨g, ?_, ?_⟩
      · rw [mem_W]
        omega
      · exact Fin.snoc_init_self q
    · intro hq
      rw [Finset.mem_biUnion] at hq
      rcases hq with ⟨j, hj, hqj⟩
      rw [Finset.mem_image] at hqj
      rcases hqj with ⟨g, hg, rfl⟩
      rw [mem_W] at hg
      rw [mem_W, Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
  have hdisj :
      (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint t := by
    intro a _ b _ hab
    change Disjoint (t a) (t b)
    rw [Finset.disjoint_left]
    intro q hqa hqb
    rw [Finset.mem_image] at hqa hqb
    rcases hqa with ⟨g, _, rfl⟩
    rcases hqb with ⟨h, _, hEq⟩
    have hlast : b = a := by
      have := congrFun hEq (Fin.last k)
      simpa [Fin.snoc_last] using this
    exact hab hlast.symm
  rw [hset, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.card_image_of_injective _ (snoc_inj k j)

def W_card : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ j ∈ Finset.range (n + 1), W_card k (n - j)

lemma card_W_eq (k n : ℕ) : (W k n).card = W_card k n := by
  induction k generalizing n with
  | zero => exact card_W_zero n
  | succ k ih =>
    rw [card_W_succ, W_card]
    apply Finset.sum_congr rfl
    intro j _
    exact ih (n - j)

lemma card_W_six_four : (W 6 4).card = 126 := by
  rw [card_W_eq]
  decide

end Hackmath9

/--
The father has six sons and ten identical, indistinguishable balls. How many ways can he give the balls to his sons if everyone gets at least one?
-/
theorem hackmath_9 (sols : Finset (Fin 6 → ℕ))
    (h_sols : ∀ f, f ∈ sols ↔ ((∀ i, f i > 0) ∧ (∑ i, f i = 10))) :
    sols.card = hackmath_9_solution := by
  rw [hackmath_9_solution]
  have hcard : sols.card = (Hackmath9.W 6 4).card := by
    refine Finset.card_nbij
      (fun f : Fin 6 → ℕ => fun i => f i - 1) ?hmaps ?hinj ?hsurj
    · intro f hf
      simp only [Finset.mem_coe, h_sols] at hf
      simp only [Finset.mem_coe, Hackmath9.mem_W]
      have hpos : ∀ i, f i > 0 := hf.1
      have hsum : ∑ i, f i = 10 := hf.2
      have hadd : (∑ i, (f i - 1)) + 6 = ∑ i, f i := by
        have h1 : (∑ i : Fin 6, (f i - 1)) + ∑ _i : Fin 6, 1 = ∑ i : Fin 6, f i := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          have := hpos i
          omega
        simpa using h1
      omega
    · intro f hf g hg hfg
      simp only [Finset.mem_coe, h_sols] at hf hg
      funext i
      have hfi : f i - 1 = g i - 1 := congrFun hfg i
      have h1 := hf.1 i
      have h2 := hg.1 i
      omega
    · intro g hg
      simp only [Finset.mem_coe, Hackmath9.mem_W] at hg
      refine ⟨fun i => g i + 1, ?_, ?_⟩
      · simp only [Finset.mem_coe, h_sols]
        refine ⟨fun i => Nat.succ_pos (g i), ?_⟩
        calc
          ∑ i : Fin 6, (g i + 1) = (∑ i, g i) + 6 := by
            rw [Finset.sum_add_distrib]
            simp
          _ = 10 := by omega
      · funext i
        simp
  rw [hcard, Hackmath9.card_W_six_four]
