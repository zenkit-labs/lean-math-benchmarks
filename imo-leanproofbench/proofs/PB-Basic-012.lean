import Mathlib

/-
Consider a positive integer $n$. We define $f(n)$ as the number of pairs of paths on an $n \times n$ grid that:
 (1) Both paths start at $(0, 0)$ (bottom left corner) and end at $(n, n)$ (top right corner).
 (2) Both paths allow only right or up movements (one unit each).
 (3) The $y$ coordinate of the first path never exceeds the y coordinate of the second path at any timestep.

 For example, when $n = 2$, consider the following pair of paths:

 The first path: $(0,0) \rightarrow (1,0) \rightarrow (1,1) \rightarrow (2,1) \rightarrow (2,2)$
 The second path: $(0,0) \rightarrow (1,0) \rightarrow (2,0) \rightarrow (2,1) \rightarrow(2,2)$
 The example is invalid because after 2 steps, the y coordinate of the first path (1) is larger than the y coordinate of the second path (0).

 However, the following example is valid,

 The first path: $(0,0) \rightarrow (1,0) \rightarrow (2,0) \rightarrow (2,1) \rightarrow (2,2)$
 The second path: $(0,0) \rightarrow (1,0) \rightarrow (1,1) \rightarrow (2,1) \rightarrow (2,2)$

 since the y coordinate of the first path is never larger than the second path. Find $f(10)$."

Answer: $\binom{20}{10}^2 - \binom{20}{9}^2$
-/

-- a predicate asserting that a path only goes up or right by a single step
structure ProblemPath (n : ℕ) where
  -- points of the path, (0,0), (0,1), (1,1), ...
  points : List (ℕ × ℕ)
  nonempty : points ≠ [] -- auxuliary condition to easier state the rest
  -- starts at (0,0)
  start : points.head nonempty = (0,0)
  -- ends at (n,n)
  finish : points.getLast nonempty = (n,n)
  -- every step goes up or right
  up_right : points.Chain' (fun (x₁,y₁) (x₂,y₂) ↦ (x₂,y₂) = (x₁+1,y₁) ∨ (x₂,y₂) = (x₁,y₁+1))

-- a pair of paths satisfying the condition from the problem statement:
-- The $y$ coordinate of the first path never exceeds the y coordinate of the second path at any timestep.
structure ProblemPath.pair n where
  (path1 path2 : ProblemPath n)
  (cond : ∀ (i : ℕ) (_ : i < path1.points.length) (_ : i < path2.points.length),
    path1.points[i].2 ≤ path2.points[i].2)

noncomputable
def f (n : ℕ) : ℕ := Nat.card (ProblemPath.pair n)

namespace PBBasic012Proof

private abbrev StepRel : ℕ × ℕ → ℕ × ℕ → Prop :=
  fun (x₁, y₁) (x₂, y₂) => (x₂, y₂) = (x₁ + 1, y₁) ∨ (x₂, y₂) = (x₁, y₁ + 1)

private lemma chain_step_getElem {l : List (ℕ × ℕ)} (h : l.IsChain StepRel)
    (i : ℕ) (hi : i + 1 < l.length) :
    l[i + 1] = (l[i].1 + 1, l[i].2) ∨ l[i + 1] = (l[i].1, l[i].2 + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b u =>
      rw [List.isChain_cons_cons] at h
      obtain ⟨hab, hbu⟩ := h
      cases i with
      | zero =>
        rcases a with ⟨x₁, y₁⟩
        rcases b with ⟨x₂, y₂⟩
        exact hab
      | succ i =>
        exact ih hbu i (by simpa using hi)

private lemma chain'_of_step {l : List (ℕ × ℕ)}
    (h : ∀ (i : ℕ) (hi : i + 1 < l.length),
      l[i + 1] = (l[i].1 + 1, l[i].2) ∨ l[i + 1] = (l[i].1, l[i].2 + 1)) :
    l.IsChain StepRel := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b u =>
      rw [List.isChain_cons_cons]
      refine ⟨?_, ih fun i hi => h (i + 1) (by simpa using hi)⟩
      have h0 := h 0 (by simp)
      rcases a with ⟨x₁, y₁⟩
      rcases b with ⟨x₂, y₂⟩
      exact h0

private lemma path_coord_sum {n : ℕ} (p : ProblemPath n) (i : ℕ) (hi : i < p.points.length) :
    p.points[i].1 + p.points[i].2 = i := by
  induction i with
  | zero =>
    have h0 : p.points[0] = p.points.head p.nonempty := (List.head_eq_getElem p.nonempty).symm
    rw [h0, p.start]
    rfl
  | succ i ih =>
    have hstep := chain_step_getElem p.up_right i hi
    have hprev := ih (by omega)
    rcases hstep with h1 | h1 <;> (rw [h1]; dsimp; omega)

private lemma path_length {n : ℕ} (p : ProblemPath n) : p.points.length = 2 * n + 1 := by
  have hpos : 0 < p.points.length := List.length_pos_iff.mpr p.nonempty
  have hlast : p.points[p.points.length - 1]'(by omega) = p.points.getLast p.nonempty :=
    (List.getLast_eq_getElem p.nonempty).symm
  have hsum := path_coord_sum p (p.points.length - 1) (by omega)
  rw [hlast, p.finish] at hsum
  simp at hsum
  omega

private def yAt {N : ℕ} (S : Finset (Fin N)) (t : ℕ) : ℕ :=
  (S.filter (fun i : Fin N => i.val < t)).card

private lemma yAt_zero {N : ℕ} (S : Finset (Fin N)) : yAt S 0 = 0 := by
  simp [yAt]

private lemma yAt_eq_card {N : ℕ} (S : Finset (Fin N)) : yAt S N = S.card := by
  unfold yAt
  congr 1
  ext i
  simp

private lemma yAt_succ {N : ℕ} (S : Finset (Fin N)) {t : ℕ} (ht : t < N) :
    yAt S (t + 1) = yAt S t + if (⟨t, ht⟩ : Fin N) ∈ S then 1 else 0 := by
  unfold yAt
  by_cases hmem : (⟨t, ht⟩ : Fin N) ∈ S
  · rw [if_pos hmem]
    have heq : S.filter (fun i : Fin N => i.val < t + 1) =
        insert ⟨t, ht⟩ (S.filter (fun i : Fin N => i.val < t)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hiS, hilt⟩
        by_cases h : i.val = t
        · left; exact Fin.ext h
        · right; exact ⟨hiS, by omega⟩
      · rintro (rfl | ⟨hiS, hilt⟩)
        · exact ⟨hmem, by dsimp; omega⟩
        · exact ⟨hiS, by omega⟩
    rw [heq, Finset.card_insert_of_notMem]
    · simp
  · rw [if_neg hmem]
    have heq : S.filter (fun i : Fin N => i.val < t + 1) =
        S.filter (fun i : Fin N => i.val < t) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hiS, hilt⟩
        refine ⟨hiS, ?_⟩
        by_contra hge
        have hval : i = ⟨t, ht⟩ := Fin.ext (by dsimp; omega)
        exact hmem (hval ▸ hiS)
      · rintro ⟨hiS, hilt⟩
        exact ⟨hiS, by omega⟩
    rw [heq, add_zero]

private lemma yAt_le {N : ℕ} (S : Finset (Fin N)) (t : ℕ) (ht : t ≤ N) : yAt S t ≤ t := by
  induction t with
  | zero => simp [yAt_zero]
  | succ t ih =>
    rw [yAt_succ S (by omega)]
    have := ih (by omega)
    split_ifs <;> omega

private def ptAt {N : ℕ} (S : Finset (Fin N)) (t : ℕ) : ℕ × ℕ :=
  (t - yAt S t, yAt S t)

private def pathOfSet {n : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = n) : ProblemPath n where
  points := List.ofFn (fun t : Fin (2 * n + 1) => ptAt S t.val)
  nonempty := by
    intro h
    have := congrArg List.length h
    simp at this
  start := by
    rw [List.head_eq_getElem]
    simp [ptAt, yAt_zero]
  finish := by
    rw [List.getLast_eq_getElem]
    simp only [List.length_ofFn, add_tsub_cancel_right, List.getElem_ofFn, ptAt, yAt_eq_card, hS]
    ext <;> dsimp <;> omega
  up_right := by
    apply chain'_of_step
    intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, ptAt]
    have hlt : i < 2 * n := by omega
    have hle : yAt S i ≤ i := yAt_le S i (by omega)
    rw [yAt_succ S hlt]
    by_cases hmem : (⟨i, hlt⟩ : Fin (2 * n)) ∈ S
    · right
      rw [if_pos hmem]
      ext <;> dsimp <;> omega
    · left
      rw [if_neg hmem]
      ext <;> dsimp <;> omega

private def setOfPath {n : ℕ} (p : ProblemPath n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun i : Fin (2 * n) =>
    (p.points[i.val + 1]'(by rw [path_length]; omega)).2 =
      (p.points[i.val]'(by rw [path_length]; omega)).2 + 1)

private lemma path_getElem_eq_ptAt {n : ℕ} (p : ProblemPath n) (t : ℕ) (ht : t ≤ 2 * n) :
    p.points[t]'(by rw [path_length]; omega) = ptAt (setOfPath p) t := by
  induction t with
  | zero =>
    have h0 : p.points[0]'(by rw [path_length]; omega) = p.points.head p.nonempty :=
      (List.head_eq_getElem p.nonempty).symm
    rw [h0, p.start]
    simp [ptAt, yAt_zero]
  | succ t ih =>
    have hprev := ih (by omega)
    have hlt : t < 2 * n := by omega
    have hle : yAt (setOfPath p) t ≤ t := yAt_le (setOfPath p) t (by omega)
    have hstep := chain_step_getElem p.up_right t (by rw [path_length]; omega)
    rw [ptAt, yAt_succ (setOfPath p) hlt]
    rcases hstep with hright | hup
    · have hnot : (⟨t, hlt⟩ : Fin (2 * n)) ∉ setOfPath p := by
        simp only [setOfPath, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hright]
        dsimp
        omega
      rw [if_neg hnot, hright, hprev]
      ext <;> dsimp [ptAt] <;> omega
    · have hmem : (⟨t, hlt⟩ : Fin (2 * n)) ∈ setOfPath p := by
        simp only [setOfPath, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hup]
      rw [if_pos hmem, hup, hprev]
      ext <;> dsimp [ptAt] <;> omega

private lemma setOfPath_card {n : ℕ} (p : ProblemPath n) : (setOfPath p).card = n := by
  have h := path_getElem_eq_ptAt p (2 * n) (le_refl _)
  have hlast : p.points[2 * n]'(by rw [path_length]; omega) = p.points.getLast p.nonempty := by
    rw [List.getLast_eq_getElem]
    congr 1
    rw [path_length]
    omega
  rw [hlast, p.finish] at h
  have h2 := congrArg Prod.snd h
  simpa [ptAt, yAt_eq_card] using h2.symm

private lemma path_ext {n : ℕ} {p q : ProblemPath n} (h : p.points = q.points) : p = q := by
  cases p; cases q; simp_all

private lemma pair_ext {n : ℕ} {p q : ProblemPath.pair n}
    (h1 : p.path1 = q.path1) (h2 : p.path2 = q.path2) : p = q := by
  cases p; cases q; simp_all

private def GoodPairs (n : ℕ) : Finset (Finset (Fin (2 * n)) × Finset (Fin (2 * n))) :=
  ((Finset.univ.powersetCard n) ×ˢ (Finset.univ.powersetCard n)).filter
    (fun ab => ∀ t ≤ 2 * n, yAt ab.1 t ≤ yAt ab.2 t)

private def BadPairs (n : ℕ) : Finset (Finset (Fin (2 * n)) × Finset (Fin (2 * n))) :=
  ((Finset.univ.powersetCard n) ×ˢ (Finset.univ.powersetCard n)).filter
    (fun ab => ¬ ∀ t ≤ 2 * n, yAt ab.1 t ≤ yAt ab.2 t)

private def TargetPairs (n : ℕ) : Finset (Finset (Fin (2 * n)) × Finset (Fin (2 * n))) :=
  (Finset.univ.powersetCard (n + 1)) ×ˢ (Finset.univ.powersetCard (n - 1))

private def pairEquivGood (n : ℕ) : ProblemPath.pair n ≃ GoodPairs n where
  toFun pr :=
    ⟨(setOfPath pr.path1, setOfPath pr.path2), by
      simp only [GoodPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      refine ⟨⟨setOfPath_card pr.path1, setOfPath_card pr.path2⟩, fun t ht => ?_⟩
      have h1 := path_getElem_eq_ptAt pr.path1 t ht
      have h2 := path_getElem_eq_ptAt pr.path2 t ht
      have hc := pr.cond t (by rw [path_length]; omega) (by rw [path_length]; omega)
      rw [h1, h2] at hc
      simpa [ptAt] using hc⟩
  invFun ab := by
    have hmem := ab.2
    simp only [GoodPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hmem
    refine ⟨pathOfSet ab.1.1 hmem.1.1, pathOfSet ab.1.2 hmem.1.2, ?_⟩
    intro i hi1 hi2
    simp only [pathOfSet, List.length_ofFn] at hi1 hi2
    simp only [pathOfSet, List.getElem_ofFn, ptAt]
    exact hmem.2 i (by omega)
  left_inv := by
    intro pr
    apply pair_ext <;> apply path_ext <;> apply List.ext_getElem
    · simp [pathOfSet, path_length]
    · intro i hi1 hi2
      simp only [pathOfSet, List.getElem_ofFn]
      exact (path_getElem_eq_ptAt pr.path1 i (by rw [path_length] at hi2; omega)).symm
    · simp [pathOfSet, path_length]
    · intro i hi1 hi2
      simp only [pathOfSet, List.getElem_ofFn]
      exact (path_getElem_eq_ptAt pr.path2 i (by rw [path_length] at hi2; omega)).symm
  right_inv := by
    intro ab
    apply Subtype.ext
    apply Prod.ext <;> ext i
    · simp only [setOfPath, Finset.mem_filter, Finset.mem_univ, true_and, pathOfSet,
        List.getElem_ofFn, ptAt, yAt_succ ab.1.1 i.isLt]
      split_ifs with h <;> simp [h]
    · simp only [setOfPath, Finset.mem_filter, Finset.mem_univ, true_and, pathOfSet,
        List.getElem_ofFn, ptAt, yAt_succ ab.1.2 i.isLt]
      split_ifs with h <;> simp [h]

private def swapFrom {N : ℕ} (t : ℕ) (A B : Finset (Fin N)) :
    Finset (Fin N) × Finset (Fin N) :=
  (A.filter (fun i => i.val < t) ∪ B.filter (fun i => t ≤ i.val),
   B.filter (fun i => i.val < t) ∪ A.filter (fun i => t ≤ i.val))

private lemma swapFrom_yAt_le {N : ℕ} (t : ℕ) (A B : Finset (Fin N)) {s : ℕ} (hs : s ≤ t) :
    yAt (swapFrom t A B).1 s = yAt A s ∧ yAt (swapFrom t A B).2 s = yAt B s := by
  constructor <;>
  · unfold yAt swapFrom
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    by_cases h1 : i.val < s
    · have h2 : i.val < t := by omega
      have h3 : ¬ t ≤ i.val := by omega
      simp [h1, h2, h3]
    · simp [h1]

private lemma swapFrom_invol {N : ℕ} (t : ℕ) (A B : Finset (Fin N)) :
    swapFrom t (swapFrom t A B).1 (swapFrom t A B).2 = (A, B) := by
  apply Prod.ext <;> ext i <;>
  · simp only [swapFrom, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : i.val < t
    · have h2 : ¬ t ≤ i.val := by omega
      simp [h1, h2]
    · have h2 : t ≤ i.val := by omega
      simp [h1, h2]

private lemma swapFrom_card {N : ℕ} (t : ℕ) (A B : Finset (Fin N))
    (hdiff : yAt A t = yAt B t + 1) :
    (swapFrom t A B).1.card = B.card + 1 ∧ (swapFrom t A B).2.card = A.card - 1 := by
  have hdisj1 : Disjoint (A.filter (fun i : Fin N => i.val < t))
      (B.filter (fun i : Fin N => t ≤ i.val)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    omega
  have hdisj2 : Disjoint (B.filter (fun i : Fin N => i.val < t))
      (A.filter (fun i : Fin N => t ≤ i.val)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    omega
  have hA : A.card = yAt A t + (A.filter (fun i : Fin N => t ≤ i.val)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := A) (p := fun i : Fin N => i.val < t)
    simp only [not_lt] at h
    simpa [yAt] using h.symm
  have hB : B.card = yAt B t + (B.filter (fun i : Fin N => t ≤ i.val)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := B) (p := fun i : Fin N => i.val < t)
    simp only [not_lt] at h
    simpa [yAt] using h.symm
  simp only [swapFrom]
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
  change yAt A t + (B.filter (fun i : Fin N => t ≤ i.val)).card = B.card + 1 ∧
    yAt B t + (A.filter (fun i : Fin N => t ≤ i.val)).card = A.card - 1
  omega

private lemma first_exceed_diff {N : ℕ} (A B : Finset (Fin N))
    (hex : ∃ t, t ≤ N ∧ yAt B t < yAt A t) :
    Nat.find hex ≤ N ∧ yAt A (Nat.find hex) = yAt B (Nat.find hex) + 1 := by
  classical
  set t₀ := Nat.find hex with ht₀_def
  have hspec : t₀ ≤ N ∧ yAt B t₀ < yAt A t₀ := Nat.find_spec hex
  refine ⟨hspec.1, ?_⟩
  have hpos : 0 < t₀ := by
    by_contra h0
    have ht0 : t₀ = 0 := by omega
    have hlt := hspec.2
    rw [ht0, yAt_zero, yAt_zero] at hlt
    omega
  have hprev_not := Nat.find_min hex (m := t₀ - 1) (by omega)
  have hprev : yAt A (t₀ - 1) ≤ yAt B (t₀ - 1) := by
    by_contra hlt
    exact hprev_not ⟨by omega, by omega⟩
  have hA := yAt_succ A (t := t₀ - 1) (by omega)
  have hB := yAt_succ B (t := t₀ - 1) (by omega)
  have heq : t₀ - 1 + 1 = t₀ := by omega
  rw [heq] at hA hB
  have hlt := hspec.2
  split_ifs at hA hB <;> omega

private noncomputable def reflectPair {N : ℕ} (ab : Finset (Fin N) × Finset (Fin N)) :
    Finset (Fin N) × Finset (Fin N) := by
  classical
  exact if h : ∃ t, t ≤ N ∧ yAt ab.2 t < yAt ab.1 t then
    swapFrom (Nat.find h) ab.1 ab.2
  else ab

private lemma reflectPair_spec {N : ℕ} (ab : Finset (Fin N) × Finset (Fin N))
    (h : ∃ t, t ≤ N ∧ yAt ab.2 t < yAt ab.1 t) :
    let ab' := reflectPair ab
    (∃ t, t ≤ N ∧ yAt ab'.2 t < yAt ab'.1 t) ∧
    ab'.1.card = ab.2.card + 1 ∧ ab'.2.card = ab.1.card - 1 ∧
    reflectPair ab' = ab := by
  classical
  intro ab'
  have hab' : ab' = swapFrom (Nat.find h) ab.1 ab.2 := by
    simp [ab', reflectPair, dif_pos h]
  have hfe := first_exceed_diff ab.1 ab.2 h
  have hcard := swapFrom_card (Nat.find h) ab.1 ab.2 hfe.2
  have hpres : ∀ s ≤ Nat.find h, yAt ab'.1 s = yAt ab.1 s ∧ yAt ab'.2 s = yAt ab.2 s := by
    intro s hs
    rw [hab']
    exact swapFrom_yAt_le (Nat.find h) ab.1 ab.2 hs
  have h' : ∃ t, t ≤ N ∧ yAt ab'.2 t < yAt ab'.1 t := by
    refine ⟨Nat.find h, hfe.1, ?_⟩
    have hsame := hpres (Nat.find h) (le_refl _)
    rw [hsame.1, hsame.2]
    exact (Nat.find_spec h).2
  have hfind_eq : Nat.find h' = Nat.find h := by
    apply le_antisymm
    · exact Nat.find_min' h' ⟨hfe.1, by
        have hsame := hpres (Nat.find h) (le_refl _)
        rw [hsame.1, hsame.2]
        exact (Nat.find_spec h).2⟩
    · by_contra hlt
      push_neg at hlt
      have hsp := Nat.find_spec h'
      have hsame := hpres (Nat.find h') (le_of_lt hlt)
      have : yAt ab.2 (Nat.find h') < yAt ab.1 (Nat.find h') := by
        rw [← hsame.1, ← hsame.2]; exact hsp.2
      exact Nat.find_min h hlt ⟨hsp.1, this⟩
  refine ⟨h', ?_, ?_, ?_⟩
  · rw [hab']; exact hcard.1
  · rw [hab']; exact hcard.2
  · have hstep : reflectPair ab' = swapFrom (Nat.find h') ab'.1 ab'.2 := by
      simp [reflectPair, dif_pos h']
    rw [hstep, hfind_eq, hab']
    exact swapFrom_invol (Nat.find h) ab.1 ab.2

private lemma card_badPairs_eq_targetPairs (n : ℕ) (hn : 1 ≤ n) :
    (BadPairs n).card = (TargetPairs n).card := by
  classical
  refine Finset.card_bij (fun ab _ => reflectPair ab) ?_ ?_ ?_
  · intro ab hab
    simp only [BadPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hab
    have hex : ∃ t, t ≤ 2 * n ∧ yAt ab.2 t < yAt ab.1 t := by
      have hnot := hab.2
      push_neg at hnot
      exact hnot
    have hsp := reflectPair_spec ab hex
    simp only [TargetPairs, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨by rw [hsp.2.1, hab.1.2], by rw [hsp.2.2.1, hab.1.1]⟩
  · intro ab₁ hab₁ ab₂ hab₂ heq
    simp only [BadPairs, Finset.mem_filter] at hab₁ hab₂
    have hex₁ : ∃ t, t ≤ 2 * n ∧ yAt ab₁.2 t < yAt ab₁.1 t := by
      have hnot := hab₁.2; push_neg at hnot; exact hnot
    have hex₂ : ∃ t, t ≤ 2 * n ∧ yAt ab₂.2 t < yAt ab₂.1 t := by
      have hnot := hab₂.2; push_neg at hnot; exact hnot
    have h1 := (reflectPair_spec ab₁ hex₁).2.2.2
    have h2 := (reflectPair_spec ab₂ hex₂).2.2.2
    dsimp only at heq
    rw [← h1, ← h2, heq]
  · intro cd hcd
    simp only [TargetPairs, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hcd
    have hex : ∃ t, t ≤ 2 * n ∧ yAt cd.2 t < yAt cd.1 t := by
      refine ⟨2 * n, le_refl _, ?_⟩
      rw [yAt_eq_card, yAt_eq_card, hcd.1, hcd.2]
      omega
    have hsp := reflectPair_spec cd hex
    refine ⟨reflectPair cd, ?_, hsp.2.2.2⟩
    simp only [BadPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨⟨by rw [hsp.2.1, hcd.2]; omega, by rw [hsp.2.2.1, hcd.1]; omega⟩, ?_⟩
    push_neg
    exact hsp.1

private lemma f_formula (n : ℕ) (hn : 1 ≤ n) :
    f n = (Nat.choose (2 * n) n) ^ 2 - Nat.choose (2 * n) (n + 1) * Nat.choose (2 * n) (n - 1) := by
  classical
  unfold f
  rw [Nat.card_congr (pairEquivGood n), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hsum : (GoodPairs n).card + (BadPairs n).card =
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard n) ×ˢ
        ((Finset.univ : Finset (Fin (2 * n))).powersetCard n)).card := by
    exact Finset.card_filter_add_card_filter_not _
  have htot : (((Finset.univ : Finset (Fin (2 * n))).powersetCard n) ×ˢ
        ((Finset.univ : Finset (Fin (2 * n))).powersetCard n)).card =
      (Nat.choose (2 * n) n) ^ 2 := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, sq]
  have htarget : (TargetPairs n).card =
      Nat.choose (2 * n) (n + 1) * Nat.choose (2 * n) (n - 1) := by
    simp [TargetPairs, Finset.card_product, Finset.card_powersetCard]
  rw [card_badPairs_eq_targetPairs n hn, htarget] at hsum
  omega

end PBBasic012Proof

theorem PBBasic012 : f 10 = (Nat.choose 20 10)^2 - (Nat.choose 20 9)^2 := by
  rw [PBBasic012Proof.f_formula 10 (by omega)]
  have hsym : Nat.choose 20 11 = Nat.choose 20 9 := by decide
  rw [show 2 * 10 = 20 by rfl, show 10 + 1 = 11 by rfl, show 10 - 1 = 9 by rfl, hsym, ← sq]
