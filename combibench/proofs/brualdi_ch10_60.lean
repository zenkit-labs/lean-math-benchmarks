import Mathlib

structure LatinSquare (n : ℕ) where
  carrier : Matrix (Fin n) (Fin n) (ZMod n)
  pairwise_1 : ∀ i j1 j2, j1 ≠ j2 → carrier i j1 ≠ carrier i j2
  pairwise_2 : ∀ j i1 i2, i1 ≠ i2 → carrier i1 j ≠ carrier i2 j

def IsIdempotent {n : ℕ} (L : LatinSquare n) : Prop :=
  ∀ i, L.carrier i i = i

private lemma row_exists {n : ℕ} [NeZero n] (L : LatinSquare n)
    (i : Fin n) (k : ZMod n) : ∃ j : Fin n, L.carrier i j = k := by
  let f : Fin n → ZMod n := fun j => L.carrier i j
  have hinj : Function.Injective f := by
    intro j1 j2 h
    by_contra hne
    exact L.pairwise_1 i j1 j2 hne h
  have hcard : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  by_contra hex
  push_neg at hex
  have hnot : k ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j
    exact hex j
  have hsub : insert k (Finset.univ.image f) ⊆ (Finset.univ : Finset (ZMod n)) := by
    intro x _; simp
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, hcard] at hle
  have hZu : (Finset.univ : Finset (ZMod n)).card = n := by
    rw [Finset.card_univ, ZMod.card]
  rw [hZu] at hle
  omega

private lemma row_unique {n : ℕ} (L : LatinSquare n) (i : Fin n) (k : ZMod n)
    {j1 j2 : Fin n} (h1 : L.carrier i j1 = k) (h2 : L.carrier i j2 = k) : j1 = j2 := by
  by_contra hne
  exact L.pairwise_1 i j1 j2 hne (h1.trans h2.symm)

private lemma diag_ne_zero {n : ℕ} [NeZero n] (L : LatinSquare n)
    (hid : IsIdempotent L) (i : Fin n) (hi : i ≠ 0) : L.carrier i i ≠ 0 := by
  have hval : i.val ≠ 0 := by
    intro h
    apply hi
    exact Fin.ext h
  have hpos : 0 < i.val := Nat.pos_of_ne_zero hval
  intro h
  have hid' := hid i
  have hzero : ((i.val : ℕ) : ZMod n) = 0 := by
    rw [← hid']
    exact h
  rw [ZMod.natCast_eq_zero_iff i.val n] at hzero
  have hle : n ≤ i.val := Nat.le_of_dvd hpos hzero
  omega

private lemma card_pairs_even {n : ℕ} (L : LatinSquare n) (hsymm : L.1.IsSymm) :
    Even (Finset.univ.filter
      (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ L.carrier p.1 p.2 = 0)).card := by
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ L.carrier p.1 p.2 = 0)
  let A : Finset (Fin n × Fin n) := S.filter (fun p => p.1 < p.2)
  let B : Finset (Fin n × Fin n) := S.filter (fun p => p.2 < p.1)
  have hs : ∀ i j, L.carrier i j = L.carrier j i := by
    intro i j
    exact hsymm.apply j i
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨hne, hv⟩, hlt⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro h
        exact hne h.symm
      · rw [hs]; exact hv
      · exact hlt
    · intro p1 hp1 p2 hp2 h
      rcases p1 with ⟨a, b⟩
      rcases p2 with ⟨c, d⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hb, ha⟩
      exact Prod.ext ha hb
    · intro q hq
      simp only [A, B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rcases hq with ⟨⟨hne, hv⟩, hgt⟩
      refine ⟨(q.2, q.1), ?_, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro h
        exact hne h.symm
      · rw [hs]; exact hv
      · exact hgt
  have hsplit : S = A ∪ B := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hp' : p.1 ≠ p.2 ∧ L.carrier p.1 p.2 = 0 := by simpa [S] using hp
      rcases hp' with ⟨hne, hv⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
    · intro hp
      rcases hp with ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB
    exact lt_asymm hpA.2 hpB.2
  have hcard : S.card = A.card + B.card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  rw [hcard, hAB]
  exact ⟨A.card, by omega⟩

/--
Prove that a symmetric, idempotent Latin square has odd order.
-/
theorem brualdi_ch10_60 {n : ℕ} (hn : n > 0) (L : LatinSquare n) :
    IsIdempotent L ∧ L.1.IsSymm → Odd n := by
  rintro ⟨hid, hsymm⟩
  haveI : NeZero n := ⟨by omega⟩
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ L.carrier p.1 p.2 = 0)
  let T : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase (0 : Fin n)
  have hcardS : S.card = T.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 ≠ p.2 ∧ L.carrier p.1 p.2 = 0 := by simpa [S] using hp
      simp only [T, Finset.mem_erase, Finset.mem_univ, and_true]
      intro hp0
      have h00 : L.carrier (0 : Fin n) (0 : Fin n) = 0 := by
        have := hid (0 : Fin n)
        simpa using this
      have hp2 : p.2 = 0 := row_unique L (0 : Fin n) 0 (by simpa [hp0] using hp'.2) h00
      exact hp'.1 (hp0.trans hp2.symm)
    · intro p1 hp1 p2 hp2 h
      dsimp only at h
      have hp1p : p1.1 ≠ p1.2 ∧ L.carrier p1.1 p1.2 = 0 := by simpa [S] using hp1
      have hp2p : p2.1 ≠ p2.2 ∧ L.carrier p2.1 p2.2 = 0 := by simpa [S] using hp2
      have h2 : L.carrier p1.1 p2.2 = 0 := by rw [h]; exact hp2p.2
      have hp12 : p1.2 = p2.2 := row_unique L p1.1 0 hp1p.2 h2
      exact Prod.ext h hp12
    · intro q hq
      have hq0 : q ≠ (0 : Fin n) := by simpa [T] using hq
      obtain ⟨j, hj⟩ := row_exists L q 0
      have hneq : j ≠ q := by
        intro hjq
        rw [hjq] at hj
        exact diag_ne_zero L hid q hq0 hj
      refine ⟨(q, j), ?_, rfl⟩
      have pairmem : q ≠ j ∧ L.carrier q j = 0 := ⟨hneq.symm, hj⟩
      simpa [S] using pairmem
  have hTcard : T.card = n - 1 := by
    simp [T, Fintype.card_fin]
  have heven : Even S.card := card_pairs_even L hsymm
  have heven' : Even (n - 1) := by
    rwa [hcardS, hTcard] at heven
  rcases heven' with ⟨m, hm⟩
  exact ⟨m, by omega⟩
