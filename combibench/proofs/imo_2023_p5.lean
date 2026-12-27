import Mathlib

structure Index (n : ℕ+) where
  row : ℕ
  col : ℕ
  -- counting from 1
  le_row : 1 ≤ row
  row_le : row ≤ n
  -- counting from 1
  le_col : 1 ≤ col
  col_le : col ≤ row

--     x
--   q x
-- p x x
def Index.atBottomLeft {n : ℕ+} (p q : Index n) : Prop :=
  q.row + 1 = p.row ∧ q.col = p.col

--     x
--   q x
-- x p x
def Index.atBottomRight {n : ℕ+} (p q : Index n) : Prop :=
  q.row + 1 = p.row ∧ q.col + 1 = p.col

@[simps]
def triangleGraph (n : ℕ+) : Digraph (Index n) where
  Adj p q :=
    p.atBottomLeft q ∨ p.atBottomRight q ∨
    q.atBottomLeft p ∨ q.atBottomRight p

/-- The "descend to a child" relation as a `SetRel`, for use with `RelSeries`.
`p.2` is one of the two circles immediately below `p.1`. -/
def triangleRel (n : ℕ+) : SetRel (Index n) (Index n) :=
  {p | p.2.atBottomLeft p.1 ∨ p.2.atBottomRight p.1}

-- each row has one red circle
abbrev JapaneseTriangle (n : ℕ+) := ∀ (i : Fin n), Fin (i + 1)

structure NinjaPath {n : ℕ+} (jt : JapaneseTriangle n) where
  path : RelSeries (triangleRel n)
  length : path.length = n.natPred
  -- the path starts in the top row; together with `triangleRel` this forces
  -- the `i`-th circle to lie in row `i + 1`
  head_row : path.head.row = 1

@[simp]
lemma NinjaPath.path_length_succ {n : ℕ+} {jt : JapaneseTriangle n} (p : NinjaPath jt) :
    p.path.length + 1 = n := by
  simp [p.length]

def NinjaPath.countRed {n : ℕ+} {jt : JapaneseTriangle n} (p : NinjaPath jt) : ℕ :=
  ∑ (i : Fin (p.path.length + 1)),
    if (jt (Fin.cast (by simp) i) : ℕ) + 1 = (p.path i).col
    then 1
    else 0

noncomputable abbrev imo_2023_p5_solution : ℕ+ → ℕ := fun n => Nat.log 2 (n : ℕ) + 1

private lemma ninjaPath_col_mono {n : ℕ+} {jt : JapaneseTriangle n} (p : NinjaPath jt) :
    Monotone (fun i : Fin (p.path.length + 1) => (p.path i).col) := by
  refine Fin.monotone_iff_le_succ.2 (fun i => ?_)
  have hstep := p.path.step i
  change (p.path i.succ).atBottomLeft (p.path i.castSucc) ∨
    (p.path i.succ).atBottomRight (p.path i.castSucc) at hstep
  rcases hstep with ⟨_, hcol⟩ | ⟨_, hcol⟩ <;> omega

private lemma imo_2023_p5_upper (n : ℕ+) :
    ∃ (jt : JapaneseTriangle n), ∀ (p : NinjaPath jt),
      p.countRed ≤ Nat.log 2 (n : ℕ) + 1 := by
  let jt : JapaneseTriangle n := fun i =>
    ⟨2 ^ (Nat.log 2 (i.1 + 1) + 1) - 1 - (i.1 + 1), by
      have h1 : 2 ^ Nat.log 2 (i.1 + 1) ≤ i.1 + 1 :=
        Nat.pow_log_le_self 2 (Nat.succ_ne_zero i.1)
      have h2 : i.1 + 1 < 2 ^ (Nat.log 2 (i.1 + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (i.1 + 1)
      have hpow : 2 ^ (Nat.log 2 (i.1 + 1) + 1) = 2 * 2 ^ Nat.log 2 (i.1 + 1) := by
        rw [pow_succ']
      omega⟩
  refine ⟨jt, fun p => ?_⟩
  let S : Finset (Fin (p.path.length + 1)) :=
    Finset.univ.filter (fun i => (jt (Fin.cast (by simp) i) : ℕ) + 1 = (p.path i).col)
  have hcount : p.countRed = S.card := by
    simp only [NinjaPath.countRed, S, Finset.card_filter]
  rw [hcount]
  let f : Fin (p.path.length + 1) → Fin (Nat.log 2 (n : ℕ) + 1) := fun i =>
    ⟨Nat.log 2 (i.1 + 1), by
      have hi : i.1 + 1 ≤ (n : ℕ) := by
        have := i.2
        have hlen := p.path_length_succ
        omega
      have hle : Nat.log 2 (i.1 + 1) ≤ Nat.log 2 (n : ℕ) := Nat.log_mono_right hi
      omega⟩
  have hinj : Set.InjOn f (S : Set (Fin (p.path.length + 1))) := by
    intro i hi j hj hfeq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hlog : Nat.log 2 (i.1 + 1) = Nat.log 2 (j.1 + 1) := congrArg Fin.val hfeq
    have hlt_i : i.1 + 1 < 2 ^ (Nat.log 2 (i.1 + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (i.1 + 1)
    have hlt_j : j.1 + 1 < 2 ^ (Nat.log 2 (j.1 + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (j.1 + 1)
    have hcol_i : (p.path i).col = 2 ^ (Nat.log 2 (i.1 + 1) + 1) - (i.1 + 1) := by
      simp only [jt, Fin.coe_cast] at hi
      omega
    have hcol_j : (p.path j).col = 2 ^ (Nat.log 2 (j.1 + 1) + 1) - (j.1 + 1) := by
      simp only [jt, Fin.coe_cast] at hj
      omega
    rw [hlog] at hcol_i hlt_i
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hmono : (p.path i).col ≤ (p.path j).col := ninjaPath_col_mono p (le_of_lt hlt)
      have hval : i.1 < j.1 := hlt
      omega
    · exact heq
    · have hmono : (p.path j).col ≤ (p.path i).col := ninjaPath_col_mono p (le_of_lt hgt)
      have hval : j.1 < i.1 := hgt
      omega
  have hcard : S.card ≤ (Finset.univ : Finset (Fin (Nat.log 2 (n : ℕ) + 1))).card :=
    Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa using hcard

private def reach {n : ℕ+} (jt : JapaneseTriangle n) (i j : Fin n) : Prop :=
  i.1 < j.1 ∧ (jt i).1 ≤ (jt j).1 ∧ i.1 - (jt i).1 ≤ j.1 - (jt j).1

private lemma reach_trans {n : ℕ+} {jt : JapaneseTriangle n} {i j k : Fin n}
    (hij : reach jt i j) (hjk : reach jt j k) : reach jt i k :=
  ⟨lt_trans hij.1 hjk.1, le_trans hij.2.1 hjk.2.1, le_trans hij.2.2 hjk.2.2⟩

private def IsRedChain {n : ℕ+} (jt : JapaneseTriangle n) (C : Finset (Fin n)) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i < j → reach jt i j

private noncomputable def redRank {n : ℕ+} (jt : JapaneseTriangle n) (i : Fin n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun C => IsRedChain jt C ∧ i ∈ C ∧ ∀ j ∈ C, j ≤ i)).sup Finset.card

private lemma redRank_exists_chain {n : ℕ+} (jt : JapaneseTriangle n) (i : Fin n) :
    ∃ C : Finset (Fin n), IsRedChain jt C ∧ i ∈ C ∧ (∀ j ∈ C, j ≤ i) ∧ C.card = redRank jt i := by
  classical
  let F := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun C => IsRedChain jt C ∧ i ∈ C ∧ ∀ j ∈ C, j ≤ i)
  have hmem : ({i} : Finset (Fin n)) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      forall_eq, le_refl, and_true]
    intro a ha b hb hab
    simp only [Finset.mem_singleton] at ha hb
    subst ha; subst hb
    exact (lt_irrefl _ hab).elim
  obtain ⟨C, hCF, hCeq⟩ := Finset.exists_mem_eq_sup F ⟨{i}, hmem⟩ Finset.card
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hCF
  exact ⟨C, hCF.1, hCF.2.1, hCF.2.2, by simpa [redRank, F] using hCeq.symm⟩

private lemma redRank_pos {n : ℕ+} (jt : JapaneseTriangle n) (i : Fin n) :
    1 ≤ redRank jt i := by
  obtain ⟨C, _, hiC, _, hcard⟩ := redRank_exists_chain jt i
  rw [← hcard]
  exact Finset.one_le_card.2 ⟨i, hiC⟩

private lemma redRank_lt_of_reach {n : ℕ+} {jt : JapaneseTriangle n} {i j : Fin n}
    (hij : reach jt i j) : redRank jt i < redRank jt j := by
  classical
  obtain ⟨C, hCchain, hiC, hCle, hCcard⟩ := redRank_exists_chain jt i
  have hj_not_mem : j ∉ C := by
    intro hjC
    have hle := hCle j hjC
    have hlt : i.1 < j.1 := hij.1
    have hle' : j.1 ≤ i.1 := hle
    omega
  let C' := insert j C
  have hC'chain : IsRedChain jt C' := by
    intro a ha b hb hab
    simp only [C', Finset.mem_insert] at ha hb
    rcases ha with rfl | haC
    · rcases hb with rfl | hbC
      · exact (lt_irrefl _ hab).elim
      · have hle := hCle b hbC
        have : a.1 < b.1 := hab
        have : b.1 ≤ i.1 := hle
        have : i.1 < a.1 := hij.1
        omega
    · rcases hb with rfl | hbC
      · have hle := hCle a haC
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hij
        · exact reach_trans (hCchain a haC i hiC hlt) hij
      · exact hCchain a haC b hbC hab
  have hC'le : ∀ x ∈ C', x ≤ j := by
    intro x hx
    simp only [C', Finset.mem_insert] at hx
    rcases hx with rfl | hxC
    · exact le_rfl
    · exact le_trans (hCle x hxC) (le_of_lt hij.1)
  have hmem : C' ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun D => IsRedChain jt D ∧ j ∈ D ∧ ∀ x ∈ D, x ≤ j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hC'chain, Finset.mem_insert_self j C, hC'le⟩
  have hle_sup : C'.card ≤ redRank jt j := by
    simpa [redRank] using Finset.le_sup (f := Finset.card) hmem
  rw [Finset.card_insert_of_notMem hj_not_mem, hCcard] at hle_sup
  omega

private lemma antichain_card_le_min {n : ℕ+} (jt : JapaneseTriangle n)
    (A : Finset (Fin n)) (hA : ∀ i ∈ A, ∀ j ∈ A, ¬ reach jt i j)
    (hne : A.Nonempty) :
    A.card ≤ (A.min' hne).1 + 1 := by
  classical
  let i0 := A.min' hne
  have hi0 : i0 ∈ A := Finset.min'_mem A hne
  have hmin : ∀ j ∈ A, i0 ≤ j := fun j hj => Finset.min'_le A j hj
  let AL := A.filter (fun j => (jt j).1 < (jt i0).1)
  let AR := A.filter (fun j => j.1 - (jt j).1 < i0.1 - (jt i0).1)
  have hsub : A ⊆ insert i0 (AL ∪ AR) := by
    intro j hj
    by_cases hjeq : j = i0
    · simp [hjeq]
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_union]
      have hlt : i0.1 < j.1 := lt_of_le_of_ne (hmin j hj) (fun h => hjeq (Fin.ext h.symm))
      have hnr : ¬ reach jt i0 j := hA i0 hi0 j hj
      simp only [reach, not_and_or, not_le] at hnr
      rcases hnr with h1 | h2 | h3
      · omega
      · left; exact Finset.mem_filter.2 ⟨hj, h2⟩
      · right; exact Finset.mem_filter.2 ⟨hj, h3⟩
  have hAL_le : AL.card ≤ (jt i0).1 := by
    have hinj : Set.InjOn (fun j : Fin n => (jt j).1) (AL : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, AL, Finset.mem_filter] at ha hb
      dsimp only at hab
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exfalso; apply hA a ha.1 b hb.1
        refine ⟨hlt, le_of_eq hab, ?_⟩
        have : a.1 < b.1 := hlt
        omega
      · exact heq
      · exfalso; apply hA b hb.1 a ha.1
        refine ⟨hgt, le_of_eq hab.symm, ?_⟩
        have : b.1 < a.1 := hgt
        omega
    have hmaps : ∀ j ∈ AL, (jt j).1 ∈ Finset.range (jt i0).1 := by
      intro j hj
      simp only [AL, Finset.mem_filter] at hj
      exact Finset.mem_range.2 hj.2
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj
  have hAR_le : AR.card ≤ i0.1 - (jt i0).1 := by
    have hinj : Set.InjOn (fun j : Fin n => j.1 - (jt j).1) (AR : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, AR, Finset.mem_filter] at ha hb
      dsimp only at hab
      have ha_le : (jt a).1 ≤ a.1 := Nat.lt_succ_iff.1 (jt a).2
      have hb_le : (jt b).1 ≤ b.1 := Nat.lt_succ_iff.1 (jt b).2
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exfalso; apply hA a ha.1 b hb.1
        refine ⟨hlt, ?_, le_of_eq hab⟩
        have : a.1 < b.1 := hlt
        omega
      · exact heq
      · exfalso; apply hA b hb.1 a ha.1
        refine ⟨hgt, ?_, le_of_eq hab.symm⟩
        have : b.1 < a.1 := hgt
        omega
    have hmaps : ∀ j ∈ AR, j.1 - (jt j).1 ∈ Finset.range (i0.1 - (jt i0).1) := by
      intro j hj
      simp only [AR, Finset.mem_filter] at hj
      exact Finset.mem_range.2 hj.2
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj
  have hi0_le : (jt i0).1 ≤ i0.1 := Nat.lt_succ_iff.1 (jt i0).2
  have h1 : A.card ≤ (insert i0 (AL ∪ AR)).card := Finset.card_le_card hsub
  have h2 : (insert i0 (AL ∪ AR)).card ≤ (AL ∪ AR).card + 1 := Finset.card_insert_le _ _
  have h3 : (AL ∪ AR).card ≤ AL.card + AR.card := Finset.card_union_le _ _
  omega

private lemma antichain_cover_bound {n : ℕ+} (f : ℕ → Finset (Fin n)) :
    ∀ (t : ℕ) (K : Finset ℕ), K.card = t →
      (∀ k ∈ K, ∀ h : (f k).Nonempty, (f k).card ≤ ((f k).min' h).1 + 1) →
      (∀ k ∈ K, ∀ h : (f k).Nonempty, ∀ x : Fin n, x < (f k).min' h → x ∈ K.biUnion f) →
      (K.biUnion f).card + 1 ≤ 2 ^ t := by
  intro t
  induction t with
  | zero =>
    intro K hK _ _
    have hKe : K = ∅ := Finset.card_eq_zero.1 hK
    subst hKe
    simp
  | succ t ih =>
    intro K hK hcard hinv
    classical
    let Kne := K.filter (fun k => (f k).Nonempty)
    by_cases hKne : Kne.Nonempty
    · let val : ℕ → ℕ := fun k =>
        if h : (f k).Nonempty then ((f k).min' h).1 else 0
      obtain ⟨kmax, hkmax_mem, hkmax_max⟩ := Finset.exists_max_image Kne val hKne
      have hkmax_K : kmax ∈ K := (Finset.mem_filter.1 hkmax_mem).1
      have hkmax_ne : (f kmax).Nonempty := (Finset.mem_filter.1 hkmax_mem).2
      let K' := K.erase kmax
      have hK'_card : K'.card = t := by
        rw [Finset.card_erase_of_mem hkmax_K, hK]
        simp
      have hK'_card_prop : ∀ k ∈ K', ∀ h : (f k).Nonempty, (f k).card ≤ ((f k).min' h).1 + 1 :=
        fun k hk h => hcard k (Finset.mem_of_mem_erase hk) h
      have hK'_inv : ∀ k ∈ K', ∀ h : (f k).Nonempty, ∀ x : Fin n,
          x < (f k).min' h → x ∈ K'.biUnion f := by
        intro k hk h x hx
        have hkK : k ∈ K := Finset.mem_of_mem_erase hk
        have hxU : x ∈ K.biUnion f := hinv k hkK h x hx
        rw [Finset.mem_biUnion] at hxU ⊢
        obtain ⟨k1, hk1K, hxk1⟩ := hxU
        by_cases hk1eq : k1 = kmax
        · subst hk1eq
          exfalso
          have hmin_le : (f k1).min' hkmax_ne ≤ x := Finset.min'_le (f k1) x hxk1
          have hmax_le : val k ≤ val k1 := hkmax_max k (Finset.mem_filter.2 ⟨hkK, h⟩)
          simp only [val, h, hkmax_ne, dite_true] at hmax_le
          have h1 : ((f k1).min' hkmax_ne).1 ≤ x.1 := hmin_le
          have h2 : x.1 < ((f k).min' h).1 := hx
          omega
        · exact ⟨k1, Finset.mem_erase.2 ⟨hk1eq, hk1K⟩, hxk1⟩
      have hih : (K'.biUnion f).card + 1 ≤ 2 ^ t := ih K' hK'_card hK'_card_prop hK'_inv
      let m := (f kmax).min' hkmax_ne
      have hsub_lt : (Finset.univ.filter (fun x : Fin n => x < m)) ⊆ K'.biUnion f := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxU : x ∈ K.biUnion f := hinv kmax hkmax_K hkmax_ne x hx
        rw [Finset.mem_biUnion] at hxU ⊢
        obtain ⟨k1, hk1K, hxk1⟩ := hxU
        by_cases hk1eq : k1 = kmax
        · subst hk1eq
          have hle : m ≤ x := Finset.min'_le (f k1) x hxk1
          exact (not_lt_of_ge hle hx).elim
        · exact ⟨k1, Finset.mem_erase.2 ⟨hk1eq, hk1K⟩, hxk1⟩
      have hlt_card : (Finset.univ.filter (fun x : Fin n => x < m)).card = m.1 := by
        have hbij : (Finset.univ.filter (fun x : Fin n => x < m)).card =
            (Finset.range m.1).card := by
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_range.2 hx
          · intro a _ b _ hab
            exact Fin.ext hab
          · intro y hy
            rw [Finset.mem_range] at hy
            refine ⟨⟨y, lt_trans hy m.2⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hy
        rw [hbij, Finset.card_range]
      have hm_le : m.1 ≤ (K'.biUnion f).card := by
        rw [← hlt_card]
        exact Finset.card_le_card hsub_lt
      have hfmax_le : (f kmax).card ≤ m.1 + 1 := hcard kmax hkmax_K hkmax_ne
      have hU_sub : K.biUnion f ⊆ K'.biUnion f ∪ f kmax := by
        intro x hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨k1, hk1K, hxk1⟩ := hx
        rw [Finset.mem_union]
        by_cases hk1eq : k1 = kmax
        · right; subst hk1eq; exact hxk1
        · left; exact Finset.mem_biUnion.2 ⟨k1, Finset.mem_erase.2 ⟨hk1eq, hk1K⟩, hxk1⟩
      have hU_card : (K.biUnion f).card ≤ (K'.biUnion f).card + (f kmax).card :=
        le_trans (Finset.card_le_card hU_sub) (Finset.card_union_le _ _)
      have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
      omega
    · have hempty : K.biUnion f = ∅ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
        intro k hk hxk
        exact hKne ⟨k, Finset.mem_filter.2 ⟨hk, ⟨x, hxk⟩⟩⟩
      rw [hempty, Finset.card_empty]
      have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega

private lemma ninjaPath_of_chain {n : ℕ+} (jt : JapaneseTriangle n)
    (C : Finset (Fin n)) (hC : IsRedChain jt C) :
    ∃ p : NinjaPath jt, C.card ≤ p.countRed := by
  classical
  let prevPair : ℕ → ℕ × ℕ := fun m =>
    let Cle := C.filter (fun i => i.1 ≤ m)
    if h : Cle.Nonempty then
      let i := Cle.max' h
      (i.1, (jt i).1)
    else (0, 0)
  let colFn : ℕ → ℕ := fun m =>
    let (pr, pc) := prevPair m
    let Cgt := C.filter (fun j => m < j.1)
    if h : Cgt.Nonempty then
      let j := Cgt.min' h
      min (jt j).1 (pc + (m - pr))
    else pc
  have hprev_le : ∀ m, (prevPair m).1 ≤ m ∧ (prevPair m).2 ≤ (prevPair m).1 := by
    intro m
    dsimp only [prevPair]
    split_ifs with h
    · set i := (C.filter (fun i => i.1 ≤ m)).max' h
      have hi : i ∈ C.filter (fun i => i.1 ≤ m) := Finset.max'_mem _ h
      have him : i.1 ≤ m := (Finset.mem_filter.1 hi).2
      exact ⟨him, Nat.lt_succ_iff.1 (jt i).2⟩
    · exact ⟨Nat.zero_le m, le_refl 0⟩
  have hprev_reach : ∀ m (j : Fin n), j ∈ C → m < j.1 →
      (prevPair m).2 ≤ (jt j).1 ∧ (prevPair m).1 - (prevPair m).2 ≤ j.1 - (jt j).1 := by
    intro m j hjC hmj
    dsimp only [prevPair]
    split_ifs with h
    · set i := (C.filter (fun i => i.1 ≤ m)).max' h
      have hi : i ∈ C.filter (fun i => i.1 ≤ m) := Finset.max'_mem _ h
      have hiC : i ∈ C := (Finset.mem_filter.1 hi).1
      have him : i.1 ≤ m := (Finset.mem_filter.1 hi).2
      have hij : i < j := Fin.lt_iff_val_lt_val.2 (lt_of_le_of_lt him hmj)
      have hr := hC i hiC j hjC hij
      exact ⟨hr.2.1, hr.2.2⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hcol_at : ∀ i ∈ C, colFn i.1 = (jt i).1 := by
    intro i hiC
    have hprev_eq : prevPair i.1 = (i.1, (jt i).1) := by
      dsimp only [prevPair]
      have hne : (C.filter (fun x => x.1 ≤ i.1)).Nonempty :=
        ⟨i, Finset.mem_filter.2 ⟨hiC, le_refl _⟩⟩
      rw [dif_pos hne]
      have hmax : (C.filter (fun x => x.1 ≤ i.1)).max' hne = i := by
        apply le_antisymm
        · exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
        · exact Finset.le_max' (C.filter (fun x => x.1 ≤ i.1)) i (Finset.mem_filter.2 ⟨hiC, le_refl _⟩)
      rw [hmax]
    dsimp only [colFn]
    rw [hprev_eq]
    split_ifs with hgt
    · set j := (C.filter (fun x => i.1 < x.1)).min' hgt
      have hj : j ∈ C.filter (fun x => i.1 < x.1) := Finset.min'_mem _ hgt
      have hr := hC i hiC j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2
      have hle : (jt i).1 ≤ (jt j).1 := hr.2.1
      simp only [Nat.sub_self, Nat.add_zero]
      exact min_eq_right hle
    · rfl
  have hcol0 : colFn 0 = 0 := by
    dsimp only [colFn]
    have hprev0 : prevPair 0 = (0, 0) := by
      dsimp only [prevPair]
      split_ifs with h
      · set i := (C.filter (fun x => x.1 ≤ 0)).max' h
        have hi : i ∈ C.filter (fun x => x.1 ≤ 0) := Finset.max'_mem _ h
        have hi0 : i.1 = 0 := Nat.eq_zero_of_le_zero (Finset.mem_filter.1 hi).2
        have hjt0 : (jt i).1 = 0 := by
          have := (jt i).2
          omega
        exact Prod.ext hi0 hjt0
      · rfl
    rw [hprev0]
    split_ifs <;> simp
  have hstep : ∀ m, m + 1 < (n : ℕ) → colFn (m + 1) = colFn m ∨ colFn (m + 1) = colFn m + 1 := by
    intro m hm
    let m1 : Fin n := ⟨m + 1, hm⟩
    by_cases hm1C : m1 ∈ C
    · have hnext : colFn (m + 1) = (jt m1).1 := hcol_at m1 hm1C
      have hgt_ne : (C.filter (fun j => m < j.1)).Nonempty :=
        ⟨m1, Finset.mem_filter.2 ⟨hm1C, by simp [m1]⟩⟩
      have hmin_eq : (C.filter (fun j => m < j.1)).min' hgt_ne = m1 := by
        apply le_antisymm
        · exact Finset.min'_le _ m1 (Finset.mem_filter.2 ⟨hm1C, by simp [m1]⟩)
        · have hm' := Finset.mem_filter.1 (Finset.min'_mem _ hgt_ne)
          show m + 1 ≤ ((C.filter (fun j => m < j.1)).min' hgt_ne).1
          exact hm'.2
      have hcm : colFn m = min (jt m1).1 ((prevPair m).2 + (m - (prevPair m).1)) := by
        dsimp only [colFn]
        rw [dif_pos hgt_ne, hmin_eq]
      have hpr := hprev_le m
      have hreach := hprev_reach m m1 hm1C (by simp [m1])
      have hjt_le : (jt m1).1 ≤ m + 1 := Nat.lt_succ_iff.1 (jt m1).2
      have hm1_val : m1.1 = m + 1 := rfl
      rw [hnext, hcm]
      omega
    · have hfilt_le : C.filter (fun i => i.1 ≤ m + 1) = C.filter (fun i => i.1 ≤ m) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxC, hle⟩
          refine ⟨hxC, ?_⟩
          by_contra hgt
          have hxeq : x = m1 := Fin.ext (by simp [m1]; omega)
          exact hm1C (hxeq ▸ hxC)
        · rintro ⟨hxC, hle⟩
          exact ⟨hxC, Nat.le_succ_of_le hle⟩
      have hfilt_gt : C.filter (fun j => m + 1 < j.1) = C.filter (fun j => m < j.1) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxC, hlt⟩
          exact ⟨hxC, lt_trans (Nat.lt_succ_self m) hlt⟩
        · rintro ⟨hxC, hlt⟩
          refine ⟨hxC, ?_⟩
          by_contra hle
          have hxeq : x = m1 := Fin.ext (by simp [m1]; omega)
          exact hm1C (hxeq ▸ hxC)
      have hprev_eq : prevPair (m + 1) = prevPair m := by
        dsimp only [prevPair]
        have heq_set : ∀ (S₁ S₂ : Finset (Fin n)), S₁ = S₂ →
            (if h : S₁.Nonempty then ((S₁.max' h).1, (jt (S₁.max' h)).1) else (0, 0)) =
            (if h : S₂.Nonempty then ((S₂.max' h).1, (jt (S₂.max' h)).1) else (0, 0)) := by
          rintro S₁ _ rfl; rfl
        exact heq_set _ _ hfilt_le
      have hpr := hprev_le m
      dsimp only [colFn]
      rw [hprev_eq, hfilt_gt]
      split_ifs with hgt
      · omega
      · left; rfl
  have hcol_le : ∀ m, m < (n : ℕ) → colFn m ≤ m := by
    intro m
    induction m with
    | zero => intro _; rw [hcol0]
    | succ m ih =>
      intro hm
      have h1 := ih (Nat.lt_of_succ_lt hm)
      rcases hstep m hm with h | h <;> omega
  let toIdx : Fin (n.natPred + 1) → Index n := fun i =>
    have hi : i.1 < (n : ℕ) := by have := i.2; simp at this; exact this
    { row := i.1 + 1
      col := colFn i.1 + 1
      le_row := by omega
      row_le := by omega
      le_col := by omega
      col_le := by have := hcol_le i.1 hi; omega }
  let rs : RelSeries (triangleRel n) :=
    { length := n.natPred
      toFun := toIdx
      step := fun i => by
        have hi : i.1 + 1 < (n : ℕ) := by
          have := i.2
          have hnp : n.natPred + 1 = (n : ℕ) := by simp
          omega
        change (toIdx i.succ).atBottomLeft (toIdx i.castSucc) ∨
          (toIdx i.succ).atBottomRight (toIdx i.castSucc)
        rcases hstep i.1 hi with h | h
        · left
          refine ⟨rfl, ?_⟩
          show colFn i.1 + 1 = colFn (i.1 + 1) + 1
          omega
        · right
          refine ⟨rfl, ?_⟩
          show colFn i.1 + 1 + 1 = colFn (i.1 + 1) + 1
          omega }
  let p : NinjaPath jt :=
    { path := rs
      length := rfl
      head_row := rfl }
  refine ⟨p, ?_⟩
  have hcount : p.countRed =
      (Finset.univ.filter (fun i : Fin (p.path.length + 1) =>
        (jt (Fin.cast (by simp) i) : ℕ) + 1 = (p.path i).col)).card := by
    simp only [NinjaPath.countRed, Finset.card_filter]
  rw [hcount]
  let castInv : Fin n → Fin (p.path.length + 1) := Fin.cast p.path_length_succ.symm
  refine Finset.card_le_card_of_injOn castInv ?_ ?_
  · intro i hiC
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : Fin.cast (by simp) (castInv i) = i := by
      ext; rfl
    rw [h1]
    change (jt i).1 + 1 = colFn i.1 + 1
    rw [hcol_at i hiC]
  · intro a _ b _ hab
    exact Fin.ext (by simpa [castInv] using congrArg Fin.val hab)

private lemma imo_2023_p5_lower (n : ℕ+) :
    ∀ (jt : JapaneseTriangle n), ∃ (p : NinjaPath jt),
      Nat.log 2 (n : ℕ) + 1 ≤ p.countRed := by
  intro jt
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, n.pos⟩, Finset.mem_univ _⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ (redRank jt) hne
  let L := redRank jt imax
  obtain ⟨C, hCchain, _, _, hCcard⟩ := redRank_exists_chain jt imax
  obtain ⟨p, hp⟩ := ninjaPath_of_chain jt C hCchain
  refine ⟨p, ?_⟩
  have hL_le : L ≤ p.countRed := by dsimp only [L]; rw [← hCcard]; exact hp
  let f : ℕ → Finset (Fin n) := fun k => Finset.univ.filter (fun i => redRank jt i = k)
  let K : Finset ℕ := Finset.Icc 1 L
  have hK_card : K.card = L := by simp [K]
  have hU_eq : K.biUnion f = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, f, K, Finset.mem_Icc,
      Finset.mem_filter, true_and]
    exact ⟨redRank jt i, ⟨redRank_pos jt i, himax i (Finset.mem_univ i)⟩, rfl⟩
  have hcard_prop : ∀ k ∈ K, ∀ h : (f k).Nonempty, (f k).card ≤ ((f k).min' h).1 + 1 := by
    intro k _ h
    apply antichain_card_le_min jt (f k) _ h
    intro a ha b hb hab
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hlt := redRank_lt_of_reach hab
    omega
  have hinv_prop : ∀ k ∈ K, ∀ h : (f k).Nonempty, ∀ x : Fin n,
      x < (f k).min' h → x ∈ K.biUnion f := by
    intro _ _ _ x _
    rw [hU_eq]
    exact Finset.mem_univ x
  have hbound := antichain_cover_bound f L K hK_card hcard_prop hinv_prop
  rw [hU_eq, Finset.card_univ, Fintype.card_fin] at hbound
  have hlt_pow : (n : ℕ) < 2 ^ L := by omega
  have hlog : Nat.log 2 (n : ℕ) < L :=
    Nat.log_lt_of_lt_pow (Nat.ne_of_gt n.pos) hlt_pow
  omega

/--
Let $n$ be a positive integer. A Japanese triangle consists of $1 + 2 + \dots + n$ circles arranged in an equilateral triangular shape such that for each $i = 1$, $2$, $\dots$, $n$, the $i^{th}$ row contains exactly $i$ circles, exactly one of which is coloured red. A ninja path in a Japanese triangle is a sequence of $n$ circles obtained by starting in the top row, then repeatedly going from a circle to one of the two circles immediately below it and finishing in the bottom row. In terms of $n$, find the greatest $k$ such that in each Japanese triangle there is a ninja path containing at least $k$ red circles.
-/
theorem imo_2023_p5 (n : ℕ+) :
    IsGreatest {k | ∀ (jt : JapaneseTriangle n), ∃ (p : NinjaPath jt), k ≤ p.countRed}
    (imo_2023_p5_solution n) := by
  constructor
  · simpa [imo_2023_p5_solution] using imo_2023_p5_lower n
  · intro k hk
    obtain ⟨jt, hjt⟩ := imo_2023_p5_upper n
    obtain ⟨p, hp⟩ := hk jt
    have hle := hjt p
    simp [imo_2023_p5_solution] at hp hle ⊢
    omega
