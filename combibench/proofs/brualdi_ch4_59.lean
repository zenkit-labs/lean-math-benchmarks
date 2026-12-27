import Mathlib

def invNum {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ x ∈ Equiv.Perm.finPairsLT n, if σ x.fst ≤ σ x.snd then 1 else 0

private lemma pair_double {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    2 * (∑ σ : Equiv.Perm (Fin n), if σ a ≤ σ b then 1 else 0) = n.factorial := by
  let sw : Equiv.Perm (Fin n) := Equiv.swap a b
  let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
  { toFun := fun σ => sw.trans σ
    invFun := fun σ => sw.trans σ
    left_inv := by
      intro σ
      ext x
      simp [sw, Equiv.trans_apply, Equiv.swap_apply_self]
    right_inv := by
      intro σ
      ext x
      simp [sw, Equiv.trans_apply, Equiv.swap_apply_self] }
  let A : Equiv.Perm (Fin n) → ℕ := fun σ => if σ a ≤ σ b then 1 else 0
  let B : Equiv.Perm (Fin n) → ℕ := fun σ => if σ b ≤ σ a then 1 else 0
  have hre : (∑ σ, A σ) = (∑ σ, B σ) := by
    refine Fintype.sum_equiv e A B ?_
    intro σ
    simp [A, B, e, sw, Equiv.trans_apply]
  have hcomp : ∀ σ : Equiv.Perm (Fin n), A σ + B σ = 1 := by
    intro σ
    have hne : σ a ≠ σ b := fun h => hab (σ.injective h)
    by_cases h : σ a ≤ σ b
    · have hnot : ¬ σ b ≤ σ a := fun hb => hne (le_antisymm h hb)
      simp [A, B, h, hnot]
    · rcases le_total (σ b) (σ a) with hb | ha
      · simp [A, B, h, hb]
      · exact absurd ha h
  have hsum : (∑ σ, A σ) + (∑ σ, B σ) = n.factorial := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ σ : Equiv.Perm (Fin n), (A σ + B σ)) = ∑ _σ : Equiv.Perm (Fin n), (1 : ℕ) := by
        exact Finset.sum_congr rfl (fun σ _ => hcomp σ)
      _ = n.factorial := by simp [Fintype.card_perm, Fintype.card_fin]
  calc
    2 * (∑ σ : Equiv.Perm (Fin n), if σ a ≤ σ b then 1 else 0)
        = (∑ σ, A σ) + (∑ σ, A σ) := by simp [A, two_mul]
    _ = (∑ σ, A σ) + (∑ σ, B σ) := by rw [hre]
    _ = n.factorial := hsum

private lemma card_finPairsLT_mul_two (n : ℕ) :
    2 * (Equiv.Perm.finPairsLT n).card = n * (n - 1) := by
  rw [Equiv.Perm.finPairsLT, Finset.card_sigma]
  simp only [Finset.card_attachFin, Finset.card_range, Finset.card_univ]
  have h : (∑ a : Fin n, a.val) = ∑ i ∈ Finset.range n, i := by
    simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n)
  rw [h, mul_comm, Finset.sum_range_id_mul_two]

/--
Let $n \geq 2$ be an integer. Prove that the total number of inversions of all $n$ ! permutations of $1,2, \ldots, n$ equals $\frac{1}{2} n!\binom{n}{2}=n!\frac{n(n-1)}{4}$ (Hint: Pair up the permutations so that the number of inversions in each pair is $\frac{n(n-1)}{2}$.)
-/
theorem brualdi_ch4_59 (n : ℕ) (hn : n ≥ 2) : ∑ σ : Equiv.Perm (Fin n), invNum σ =
    n.factorial * n * (n - 1) / 4 := by
  let s := Equiv.Perm.finPairsLT n
  let S := ∑ σ : Equiv.Perm (Fin n), invNum σ
  have hrewrite : S = ∑ x ∈ s, ∑ σ : Equiv.Perm (Fin n),
      if σ x.fst ≤ σ x.snd then 1 else 0 := by
    simp only [S, invNum]
    rw [Finset.sum_comm]
  have hpair : ∀ x ∈ s, (∑ σ : Equiv.Perm (Fin n),
      if σ x.fst ≤ σ x.snd then 1 else 0) +
      (∑ σ : Equiv.Perm (Fin n),
      if σ x.fst ≤ σ x.snd then 1 else 0) = n.factorial := by
    intro x hx
    have hlt : x.snd < x.fst := (Equiv.Perm.mem_finPairsLT).mp hx
    have hne : x.fst ≠ x.snd := ne_of_gt hlt
    have h2 := pair_double x.fst x.snd hne
    calc
      (∑ σ : Equiv.Perm (Fin n), if σ x.fst ≤ σ x.snd then 1 else 0) +
          (∑ σ : Equiv.Perm (Fin n), if σ x.fst ≤ σ x.snd then 1 else 0)
          = 2 * (∑ σ : Equiv.Perm (Fin n), if σ x.fst ≤ σ x.snd then 1 else 0) := by omega
      _ = n.factorial := h2
  have hdouble : S + S = s.card * n.factorial := by
    rw [hrewrite, ← Finset.sum_add_distrib]
    calc
      (∑ x ∈ s, ((∑ σ : Equiv.Perm (Fin n), if σ x.fst ≤ σ x.snd then 1 else 0) +
          (∑ σ : Equiv.Perm (Fin n), if σ x.fst ≤ σ x.snd then 1 else 0)))
          = ∑ _x ∈ s, n.factorial := by
            exact Finset.sum_congr rfl (fun x hx => hpair x hx)
      _ = s.card * n.factorial := by simp
  have h4 : S * 4 = n.factorial * n * (n - 1) := by
    have hc := card_finPairsLT_mul_two n
    have hS4 : S * 4 = (S + S) * 2 := by ring
    rw [hS4, hdouble]
    calc
      (s.card * n.factorial) * 2 = (2 * s.card) * n.factorial := by ring
      _ = (n * (n - 1)) * n.factorial := by rw [← hc]
      _ = n.factorial * n * (n - 1) := by ring
  rw [← h4]
  exact (Nat.mul_div_cancel S (by norm_num : 0 < 4)).symm
