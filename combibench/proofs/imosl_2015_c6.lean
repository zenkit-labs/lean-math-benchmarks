import Mathlib

def clean (S : Set ℕ+) (n : ℕ) : Prop :=
  ∃! (S' : Finset ℕ+),
    ((S' : Set _) ⊆ S) ∧ (Odd S'.card) ∧ (∑ s ∈ S', (s : ℕ) = n)

private lemma finite_S_inf_bad (S : Set ℕ+) (hfin : S.Finite) :
    ∀ (N : ℕ), ∃ m : ℕ, N < m ∧ ¬ clean S m := by
  intro N
  set B : ℕ := ∑ s ∈ hfin.toFinset, (s : ℕ) with hB
  refine ⟨max N B + 1, ?_, ?_⟩
  · omega
  · intro hc
    obtain ⟨S', hS', _⟩ := hc
    obtain ⟨hsub, _, hsum⟩ := hS'
    have hsub' : S' ⊆ hfin.toFinset := by
      intro x hx
      rw [Set.Finite.mem_toFinset]
      exact hsub hx
    have hle : (∑ s ∈ S', (s : ℕ)) ≤ B := by
      rw [hB]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub' (by intros; exact Nat.zero_le _)
    omega

private lemma exists_mem_S_gt (S : Set ℕ+) (hSinf : S.Infinite) (F : Finset ℕ+) (K : ℕ) :
    ∃ x ∈ S, x ∉ F ∧ K < (x : ℕ) := by
  have hle_fin : {s : ℕ+ | (s : ℕ) ≤ K}.Finite :=
    (Set.finite_le_nat K).preimage (fun a _ b _ h => Subtype.ext h)
  have hBfin : ((F : Set ℕ+) ∪ {s : ℕ+ | (s : ℕ) ≤ K}).Finite :=
    F.finite_toSet.union hle_fin
  obtain ⟨x, hxS, hxB⟩ := (hSinf.diff hBfin).nonempty
  refine ⟨x, hxS, ?_, ?_⟩
  · intro hxF
    exact hxB (Or.inl hxF)
  · by_contra hle
    exact hxB (Or.inr (Nat.le_of_not_lt hle))

private def HasOdd (T : Set ℕ+) (k : ℕ) : Prop :=
  ∃ A : Finset ℕ+, (A : Set ℕ+) ⊆ T ∧ Odd A.card ∧ (∑ s ∈ A, (s : ℕ)) = k

private def HasEven (T : Set ℕ+) (k : ℕ) : Prop :=
  ∃ A : Finset ℕ+, (A : Set ℕ+) ⊆ T ∧ Even A.card ∧ (∑ s ∈ A, (s : ℕ)) = k

private noncomputable def oInd (T : Set ℕ+) (k : ℕ) : ℤ := by
  classical exact if HasOdd T k then 1 else 0

private noncomputable def eInd (T : Set ℕ+) (k : ℕ) : ℤ := by
  classical exact if HasEven T k then 1 else 0

private noncomputable def dInd (T : Set ℕ+) (k : ℕ) : ℤ :=
  eInd T k - oInd T k

private lemma odd_uniq_of_all_clean {S : Set ℕ+} {N : ℕ} (hSinf : S.Infinite)
    (hclean : ∀ m : ℕ, N < m → clean S m)
    {A B : Finset ℕ+} (hA : (A : Set ℕ+) ⊆ S) (hB : (B : Set ℕ+) ⊆ S)
    (hAo : Odd A.card) (hBo : Odd B.card)
    (hsum : (∑ s ∈ A, (s : ℕ)) = ∑ s ∈ B, (s : ℕ)) : A = B := by
  obtain ⟨x, hxS, hxAB, hxN⟩ := exists_mem_S_gt S hSinf (A ∪ B) N
  obtain ⟨y, hyS, hyAB, _⟩ := exists_mem_S_gt S hSinf (insert x (A ∪ B)) 0
  have hxA : x ∉ A := fun h => hxAB (Finset.mem_union_left B h)
  have hxB : x ∉ B := fun h => hxAB (Finset.mem_union_right A h)
  have hxy : y ≠ x := fun h => hyAB (by simp [h])
  have hyA : y ∉ A := fun h => hyAB (Finset.mem_insert_of_mem (Finset.mem_union_left B h))
  have hyB : y ∉ B := fun h => hyAB (Finset.mem_insert_of_mem (Finset.mem_union_right A h))
  have hx_yA : x ∉ insert y A := by simp [hxA, hxy.symm]
  have hx_yB : x ∉ insert y B := by simp [hxB, hxy.symm]
  set A' : Finset ℕ+ := insert x (insert y A)
  set B' : Finset ℕ+ := insert x (insert y B)
  have hA'sum : ∑ s ∈ A', (s : ℕ) = (x : ℕ) + ((y : ℕ) + ∑ s ∈ A, (s : ℕ)) := by
    simp [A', Finset.sum_insert hx_yA, Finset.sum_insert hyA]
  have hB'sum : ∑ s ∈ B', (s : ℕ) = (x : ℕ) + ((y : ℕ) + ∑ s ∈ B, (s : ℕ)) := by
    simp [B', Finset.sum_insert hx_yB, Finset.sum_insert hyB]
  have hm : N < ∑ s ∈ A', (s : ℕ) := by omega
  obtain ⟨W, _, hWuniq⟩ := hclean (∑ s ∈ A', (s : ℕ)) hm
  have hA'sub : (A' : Set ℕ+) ⊆ S := by
    intro z hz
    simp only [A', Finset.coe_insert, Set.mem_insert_iff] at hz
    rcases hz with rfl | rfl | hz
    · exact hxS
    · exact hyS
    · exact hA hz
  have hB'sub : (B' : Set ℕ+) ⊆ S := by
    intro z hz
    simp only [B', Finset.coe_insert, Set.mem_insert_iff] at hz
    rcases hz with rfl | rfl | hz
    · exact hxS
    · exact hyS
    · exact hB hz
  have hA'odd : Odd A'.card := by
    rw [show A'.card = A.card + 2 by simp [A', Finset.card_insert_of_notMem hx_yA, Finset.card_insert_of_notMem hyA]]
    obtain ⟨t, ht⟩ := hAo
    exact ⟨t + 1, by omega⟩
  have hB'odd : Odd B'.card := by
    rw [show B'.card = B.card + 2 by simp [B', Finset.card_insert_of_notMem hx_yB, Finset.card_insert_of_notMem hyB]]
    obtain ⟨t, ht⟩ := hBo
    exact ⟨t + 1, by omega⟩
  have hA'eq : A' = W := hWuniq A' ⟨hA'sub, hA'odd, rfl⟩
  have hB'eq : B' = W := hWuniq B' ⟨hB'sub, hB'odd, by omega⟩
  have hAB' : A' = B' := hA'eq.trans hB'eq.symm
  ext z
  have hz : z ∈ A' ↔ z ∈ B' := by rw [hAB']
  simp only [A', B', Finset.mem_insert] at hz
  constructor
  · intro hzA
    have hzx : z ≠ x := fun h => hxA (h ▸ hzA)
    have hzy : z ≠ y := fun h => hyA (h ▸ hzA)
    rcases hz.mp (Or.inr (Or.inr hzA)) with rfl | rfl | hzB
    · exact absurd rfl hzx
    · exact absurd rfl hzy
    · exact hzB
  · intro hzB
    have hzx : z ≠ x := fun h => hxB (h ▸ hzB)
    have hzy : z ≠ y := fun h => hyB (h ▸ hzB)
    rcases hz.mpr (Or.inr (Or.inr hzB)) with rfl | rfl | hzA
    · exact absurd rfl hzx
    · exact absurd rfl hzy
    · exact hzA

private lemma even_uniq_of_all_clean {S : Set ℕ+} {N : ℕ} (hSinf : S.Infinite)
    (hclean : ∀ m : ℕ, N < m → clean S m)
    {A B : Finset ℕ+} (hA : (A : Set ℕ+) ⊆ S) (hB : (B : Set ℕ+) ⊆ S)
    (hAe : Even A.card) (hBe : Even B.card)
    (hsum : (∑ s ∈ A, (s : ℕ)) = ∑ s ∈ B, (s : ℕ)) : A = B := by
  obtain ⟨x, hxS, hxAB, hxN⟩ := exists_mem_S_gt S hSinf (A ∪ B) N
  have hxA : x ∉ A := fun h => hxAB (Finset.mem_union_left B h)
  have hxB : x ∉ B := fun h => hxAB (Finset.mem_union_right A h)
  set A' : Finset ℕ+ := insert x A
  set B' : Finset ℕ+ := insert x B
  have hA'sum : ∑ s ∈ A', (s : ℕ) = (x : ℕ) + ∑ s ∈ A, (s : ℕ) := Finset.sum_insert hxA
  have hB'sum : ∑ s ∈ B', (s : ℕ) = (x : ℕ) + ∑ s ∈ B, (s : ℕ) := Finset.sum_insert hxB
  have hm : N < ∑ s ∈ A', (s : ℕ) := by omega
  obtain ⟨W, _, hWuniq⟩ := hclean (∑ s ∈ A', (s : ℕ)) hm
  have hA'sub : (A' : Set ℕ+) ⊆ S := by
    intro z hz
    simp only [A', Finset.coe_insert, Set.mem_insert_iff] at hz
    rcases hz with rfl | hz
    · exact hxS
    · exact hA hz
  have hB'sub : (B' : Set ℕ+) ⊆ S := by
    intro z hz
    simp only [B', Finset.coe_insert, Set.mem_insert_iff] at hz
    rcases hz with rfl | hz
    · exact hxS
    · exact hB hz
  have hA'odd : Odd A'.card := by
    rw [show A'.card = A.card + 1 by simp [A', Finset.card_insert_of_notMem hxA]]
    obtain ⟨t, ht⟩ := hAe
    exact ⟨t, by omega⟩
  have hB'odd : Odd B'.card := by
    rw [show B'.card = B.card + 1 by simp [B', Finset.card_insert_of_notMem hxB]]
    obtain ⟨t, ht⟩ := hBe
    exact ⟨t, by omega⟩
  have hA'eq : A' = W := hWuniq A' ⟨hA'sub, hA'odd, rfl⟩
  have hB'eq : B' = W := hWuniq B' ⟨hB'sub, hB'odd, by omega⟩
  have hAB' : A' = B' := hA'eq.trans hB'eq.symm
  ext z
  have hz : z ∈ A' ↔ z ∈ B' := by rw [hAB']
  simp only [A', B', Finset.mem_insert] at hz
  constructor
  · intro hzA
    have hzx : z ≠ x := fun h => hxA (h ▸ hzA)
    rcases hz.mp (Or.inr hzA) with rfl | hzB
    · exact absurd rfl hzx
    · exact hzB
  · intro hzB
    have hzx : z ≠ x := fun h => hxB (h ▸ hzB)
    rcases hz.mpr (Or.inr hzB) with rfl | hzA
    · exact absurd rfl hzx
    · exact hzA

private lemma hasOdd_split {T : Set ℕ+} {a : ℕ+} (ha : a ∈ T) (k : ℕ) :
    HasOdd T k ↔ HasOdd (T \ {a}) k ∨ ((a : ℕ) ≤ k ∧ HasEven (T \ {a}) (k - a)) := by
  constructor
  · rintro ⟨A, hAT, hAo, hAsum⟩
    by_cases haA : a ∈ A
    · right
      have hsum_er : ∑ s ∈ A.erase a, (s : ℕ) + (a : ℕ) = ∑ s ∈ A, (s : ℕ) :=
        Finset.sum_erase_add A (fun s => (s : ℕ)) haA
      refine ⟨by omega, A.erase a, ?_, ?_, by omega⟩
      · intro z hz
        simp only [Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff] at hz
        exact ⟨hAT hz.1, hz.2⟩
      · have hc : (A.erase a).card + 1 = A.card := Finset.card_erase_add_one haA
        obtain ⟨t, ht⟩ := hAo
        exact ⟨t, by omega⟩
    · left
      refine ⟨A, ?_, hAo, hAsum⟩
      intro z hz
      exact ⟨hAT hz, fun hza => haA (hza ▸ hz)⟩
  · rintro (⟨A, hAT', hAo, hAsum⟩ | ⟨hle, B, hBT', hBe, hBsum⟩)
    · exact ⟨A, hAT'.trans Set.diff_subset, hAo, hAsum⟩
    · have haB : a ∉ B := fun h => (hBT' h).2 rfl
      refine ⟨insert a B, ?_, ?_, ?_⟩
      · intro z hz
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
        rcases hz with rfl | hz
        · exact ha
        · exact (hBT' hz).1
      · rw [Finset.card_insert_of_notMem haB]
        obtain ⟨t, ht⟩ := hBe
        exact ⟨t, by omega⟩
      · rw [Finset.sum_insert haB, hBsum]
        omega

private lemma hasEven_split {T : Set ℕ+} {a : ℕ+} (ha : a ∈ T) (k : ℕ) :
    HasEven T k ↔ HasEven (T \ {a}) k ∨ ((a : ℕ) ≤ k ∧ HasOdd (T \ {a}) (k - a)) := by
  constructor
  · rintro ⟨A, hAT, hAe, hAsum⟩
    by_cases haA : a ∈ A
    · right
      have hsum_er : ∑ s ∈ A.erase a, (s : ℕ) + (a : ℕ) = ∑ s ∈ A, (s : ℕ) :=
        Finset.sum_erase_add A (fun s => (s : ℕ)) haA
      refine ⟨by omega, A.erase a, ?_, ?_, by omega⟩
      · intro z hz
        simp only [Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff] at hz
        exact ⟨hAT hz.1, hz.2⟩
      · have hc : (A.erase a).card + 1 = A.card := Finset.card_erase_add_one haA
        obtain ⟨t, ht⟩ := hAe
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨a, haA⟩
        exact ⟨t - 1, by omega⟩
    · left
      refine ⟨A, ?_, hAe, hAsum⟩
      intro z hz
      exact ⟨hAT hz, fun hza => haA (hza ▸ hz)⟩
  · rintro (⟨A, hAT', hAe, hAsum⟩ | ⟨hle, B, hBT', hBo, hBsum⟩)
    · exact ⟨A, hAT'.trans Set.diff_subset, hAe, hAsum⟩
    · have haB : a ∉ B := fun h => (hBT' h).2 rfl
      refine ⟨insert a B, ?_, ?_, ?_⟩
      · intro z hz
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
        rcases hz with rfl | hz
        · exact ha
        · exact (hBT' hz).1
      · rw [Finset.card_insert_of_notMem haB]
        obtain ⟨t, ht⟩ := hBo
        exact ⟨t + 1, by omega⟩
      · rw [Finset.sum_insert haB, hBsum]
        omega

private lemma oInd_split {S T : Set ℕ+} {N : ℕ} (hSinf : S.Infinite)
    (hclean : ∀ m : ℕ, N < m → clean S m) (hTS : T ⊆ S) {a : ℕ+} (ha : a ∈ T) (k : ℕ) :
    oInd T k = oInd (T \ {a}) k + if (a : ℕ) ≤ k then eInd (T \ {a}) (k - a) else 0 := by
  classical
  have hdisj : ¬ (HasOdd (T \ {a}) k ∧ (a : ℕ) ≤ k ∧ HasEven (T \ {a}) (k - a)) := by
    rintro ⟨⟨A, hA, hAo, hAsum⟩, hle, ⟨B, hB, hBe, hBsum⟩⟩
    have haB : a ∉ B := fun h => (hB h).2 rfl
    have hAB : A = insert a B := by
      refine odd_uniq_of_all_clean hSinf hclean (hA.trans (Set.diff_subset.trans hTS)) ?_ hAo ?_ ?_
      · intro z hz
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
        rcases hz with rfl | hz
        · exact hTS ha
        · exact hTS (hB hz).1
      · rw [Finset.card_insert_of_notMem haB]
        obtain ⟨t, ht⟩ := hBe
        exact ⟨t, by omega⟩
      · rw [Finset.sum_insert haB, hAsum, hBsum]
        omega
    have haA : a ∈ A := by rw [hAB]; exact Finset.mem_insert_self a B
    exact (hA haA).2 rfl
  simp only [oInd, eInd, hasOdd_split ha k]
  by_cases h1 : HasOdd (T \ {a}) k <;> by_cases h2 : (a : ℕ) ≤ k <;>
    by_cases h3 : HasEven (T \ {a}) (k - a) <;> simp_all

private lemma eInd_split {S T : Set ℕ+} {N : ℕ} (hSinf : S.Infinite)
    (hclean : ∀ m : ℕ, N < m → clean S m) (hTS : T ⊆ S) {a : ℕ+} (ha : a ∈ T) (k : ℕ) :
    eInd T k = eInd (T \ {a}) k + if (a : ℕ) ≤ k then oInd (T \ {a}) (k - a) else 0 := by
  classical
  have hdisj : ¬ (HasEven (T \ {a}) k ∧ (a : ℕ) ≤ k ∧ HasOdd (T \ {a}) (k - a)) := by
    rintro ⟨⟨A, hA, hAe, hAsum⟩, hle, ⟨B, hB, hBo, hBsum⟩⟩
    have haB : a ∉ B := fun h => (hB h).2 rfl
    have hAB : A = insert a B := by
      refine even_uniq_of_all_clean hSinf hclean (hA.trans (Set.diff_subset.trans hTS)) ?_ hAe ?_ ?_
      · intro z hz
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
        rcases hz with rfl | hz
        · exact hTS ha
        · exact hTS (hB hz).1
      · rw [Finset.card_insert_of_notMem haB]
        obtain ⟨t, ht⟩ := hBo
        exact ⟨t + 1, by omega⟩
      · rw [Finset.sum_insert haB, hAsum, hBsum]
        omega
    have haA : a ∈ A := by rw [hAB]; exact Finset.mem_insert_self a B
    exact (hA haA).2 rfl
  simp only [oInd, eInd, hasEven_split ha k]
  by_cases h1 : HasEven (T \ {a}) k <;> by_cases h2 : (a : ℕ) ≤ k <;>
    by_cases h3 : HasOdd (T \ {a}) (k - a) <;> simp_all

private lemma dInd_split {S T : Set ℕ+} {N : ℕ} (hSinf : S.Infinite)
    (hclean : ∀ m : ℕ, N < m → clean S m) (hTS : T ⊆ S) {a : ℕ+} (ha : a ∈ T) (k : ℕ) :
    dInd T k = dInd (T \ {a}) k - if (a : ℕ) ≤ k then dInd (T \ {a}) (k - a) else 0 := by
  simp only [dInd, eInd_split hSinf hclean hTS ha k, oInd_split hSinf hclean hTS ha k]
  split_ifs <;> ring

private lemma dInd_zero (S : Set ℕ+) : dInd S 0 = 1 := by
  classical
  have hEven0 : HasEven S 0 := ⟨∅, by simp, ⟨0, rfl⟩, by simp⟩
  have hNotOdd0 : ¬ HasOdd S 0 := by
    rintro ⟨A, _, hAo, hAsum⟩
    have hne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hAo
    obtain ⟨s, hs⟩ := hne
    have hle : (s : ℕ) ≤ ∑ t ∈ A, (t : ℕ) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs
    have hspos : 0 < (s : ℕ) := s.pos
    omega
  simp [dInd, eInd, oInd, hEven0, hNotOdd0]

private lemma oInd_bounds (T : Set ℕ+) (k : ℕ) : oInd T k = 0 ∨ oInd T k = 1 := by
  classical
  unfold oInd
  split_ifs <;> simp

private lemma eInd_le_one (T : Set ℕ+) (k : ℕ) : eInd T k ≤ 1 := by
  classical
  unfold eInd
  split_ifs <;> omega

private lemma exists_D_dInd_zero {S : Set ℕ+} {N : ℕ} (hS : S.Nonempty) (hSinf : S.Infinite)
    (hclean : ∀ m : ℕ, N < m → clean S m) :
    ∃ D : ℕ, ∀ k > D, dInd S k = 0 := by
  classical
  obtain ⟨a, ha⟩ := hS
  set S' : Set ℕ+ := S \ {a}
  have ho_one : ∀ m : ℕ, N < m → oInd S m = 1 := by
    intro m hm
    obtain ⟨A, hA, _⟩ := hclean m hm
    have hodd : HasOdd S m := ⟨A, hA⟩
    simp [oInd, hodd]
  have he_eq : ∀ k : ℕ, N < k → (a : ℕ) ≤ k →
      eInd S k = 1 - oInd S' (k + a) + oInd S' (k - a) := by
    intro k hkN hka
    have h1 := oInd_split hSinf hclean Set.Subset.rfl ha (k + (a : ℕ))
    have h2 := eInd_split hSinf hclean Set.Subset.rfl ha k
    have hka' : (a : ℕ) ≤ k + (a : ℕ) := Nat.le_add_left _ _
    have ho1 : oInd S (k + (a : ℕ)) = 1 := ho_one (k + (a : ℕ)) (by omega)
    simp only [hka', ↓reduceIte, Nat.add_sub_cancel, ho1] at h1
    simp only [hka, ↓reduceIte] at h2
    linarith
  have hmono_step : ∀ m : ℕ, N < m → oInd S' m ≤ oInd S' (m + 2 * (a : ℕ)) := by
    intro m hm
    have hk := he_eq (m + (a : ℕ)) (by omega) (Nat.le_add_left _ _)
    have hle := eInd_le_one S (m + (a : ℕ))
    rw [show m + (a : ℕ) + (a : ℕ) = m + 2 * (a : ℕ) by omega,
        show m + (a : ℕ) - (a : ℕ) = m by omega] at hk
    linarith
  have hmono : ∀ m : ℕ, N < m → ∀ n : ℕ, oInd S' m ≤ oInd S' (m + n * (2 * (a : ℕ))) := by
    intro m hm n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hmono_step (m + n * (2 * (a : ℕ))) (by omega)
      rw [show m + n * (2 * (a : ℕ)) + 2 * (a : ℕ) = m + (n + 1) * (2 * (a : ℕ)) by ring] at hstep
      exact ih.trans hstep
  have hconst_res : ∀ r : Fin (2 * (a : ℕ)), ∃ t0 : ℕ, ∀ t ≥ t0,
      oInd S' (N + 1 + r.1 + t * (2 * (a : ℕ))) =
      oInd S' (N + 1 + r.1 + (t + 1) * (2 * (a : ℕ))) := by
    intro r
    by_cases h1 : ∃ t0 : ℕ, oInd S' (N + 1 + r.1 + t0 * (2 * (a : ℕ))) = 1
    · obtain ⟨t0, ht0⟩ := h1
      refine ⟨t0, fun t ht => ?_⟩
      have hm1 := hmono (N + 1 + r.1 + t0 * (2 * (a : ℕ))) (by omega) (t - t0)
      have hm2 := hmono (N + 1 + r.1 + t0 * (2 * (a : ℕ))) (by omega) (t + 1 - t0)
      have heq1 : N + 1 + r.1 + t0 * (2 * (a : ℕ)) + (t - t0) * (2 * (a : ℕ)) =
          N + 1 + r.1 + t * (2 * (a : ℕ)) := by
        have : t0 + (t - t0) = t := by omega
        nlinarith
      have heq2 : N + 1 + r.1 + t0 * (2 * (a : ℕ)) + (t + 1 - t0) * (2 * (a : ℕ)) =
          N + 1 + r.1 + (t + 1) * (2 * (a : ℕ)) := by
        have : t0 + (t + 1 - t0) = t + 1 := by omega
        nlinarith
      rw [heq1, ht0] at hm1
      rw [heq2, ht0] at hm2
      rcases oInd_bounds S' (N + 1 + r.1 + t * (2 * (a : ℕ))) with hA | hA <;>
        rcases oInd_bounds S' (N + 1 + r.1 + (t + 1) * (2 * (a : ℕ))) with hB | hB <;> omega
    · push_neg at h1
      refine ⟨0, fun t _ => ?_⟩
      have hA := h1 t
      have hB := h1 (t + 1)
      rcases oInd_bounds S' (N + 1 + r.1 + t * (2 * (a : ℕ))) with ha0 | ha1 <;>
        rcases oInd_bounds S' (N + 1 + r.1 + (t + 1) * (2 * (a : ℕ))) with hb0 | hb1 <;> omega
  choose f hf using hconst_res
  set Tmax : ℕ := Finset.univ.sup f
  refine ⟨N + 1 + Tmax * (2 * (a : ℕ)) + 2 * (a : ℕ), fun k hk => ?_⟩
  have ha_pos : 0 < (a : ℕ) := a.pos
  set m : ℕ := k - (a : ℕ)
  have hm_ge : N + 1 + Tmax * (2 * (a : ℕ)) ≤ m := by omega
  set q : ℕ := (m - (N + 1)) / (2 * (a : ℕ))
  set r : Fin (2 * (a : ℕ)) := ⟨(m - (N + 1)) % (2 * (a : ℕ)), Nat.mod_lt _ (by omega)⟩
  have hdiv : (m - (N + 1)) % (2 * (a : ℕ)) + (2 * (a : ℕ)) * ((m - (N + 1)) / (2 * (a : ℕ))) =
      m - (N + 1) := Nat.mod_add_div _ _
  have hq_ge : f r ≤ q := by
    have hfr : f r ≤ Tmax := Finset.le_sup (Finset.mem_univ r)
    have hTq : Tmax ≤ q := by
      have : Tmax * (2 * (a : ℕ)) ≤ m - (N + 1) := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    omega
  have hEq := hf r q hq_ge
  have hm_eq : N + 1 + r.1 + q * (2 * (a : ℕ)) = k - (a : ℕ) := by
    have : r.1 + q * (2 * (a : ℕ)) = m - (N + 1) := by
      simpa [r, q, mul_comm] using hdiv
    omega
  have hka_eq : N + 1 + r.1 + (q + 1) * (2 * (a : ℕ)) = k + (a : ℕ) := by
    have : (q + 1) * (2 * (a : ℕ)) = q * (2 * (a : ℕ)) + 2 * (a : ℕ) := by ring
    omega
  rw [hm_eq, hka_eq] at hEq
  have he1 : eInd S k = 1 := by
    have := he_eq k (by omega) (by omega)
    linarith
  have ho1 : oInd S k = 1 := ho_one k (by omega)
  simp [dInd, he1, ho1]

private lemma abs_dInd_le_one (T : Set ℕ+) (k : ℕ) : |(dInd T k : ℝ)| ≤ 1 := by
  classical
  unfold dInd eInd oInd
  split_ifs <;> norm_num

private lemma summable_dInd (T : Set ℕ+) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun k : ℕ => (dInd T k : ℝ) * x ^ k) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hx0.le hx1) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx0 k)]
  have h1 := abs_dInd_le_one T k
  nlinarith [pow_pos hx0 k]

private lemma abs_tsum_dInd_le (T : Set ℕ+) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    |∑' k : ℕ, (dInd T k : ℝ) * x ^ k| ≤ (1 - x)⁻¹ := by
  have hsum := summable_dInd T hx0 hx1
  have hgeom := summable_geometric_of_lt_one hx0.le hx1
  calc |∑' k : ℕ, (dInd T k : ℝ) * x ^ k|
      = ‖∑' k : ℕ, (dInd T k : ℝ) * x ^ k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖(dInd T k : ℝ) * x ^ k‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' k : ℕ, x ^ k := by
        refine hsum.norm.tsum_le_tsum (fun k => ?_) hgeom
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx0 k)]
        have h1 := abs_dInd_le_one T k
        nlinarith [pow_pos hx0 k]
    _ = (1 - x)⁻¹ := tsum_geometric_of_lt_one hx0.le hx1

private lemma tsum_dInd_step {S T : Set ℕ+} {N : ℕ} (hSinf : S.Infinite)
    (hclean : ∀ m : ℕ, N < m → clean S m) (hTS : T ⊆ S) {a : ℕ+} (ha : a ∈ T)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∑' k : ℕ, (dInd T k : ℝ) * x ^ k =
      (1 - x ^ (a : ℕ)) * ∑' k : ℕ, (dInd (T \ {a}) k : ℝ) * x ^ k := by
  set f : ℕ → ℝ := fun k => (dInd (T \ {a}) k : ℝ) * x ^ k
  set g : ℕ → ℝ := fun k => if (a : ℕ) ≤ k then (dInd (T \ {a}) (k - a) : ℝ) * x ^ k else 0
  have hf : HasSum f (∑' k, f k) := (summable_dInd (T \ {a}) hx0 hx1).hasSum
  have hg_shift : HasSum (fun n => g (n + (a : ℕ))) (x ^ (a : ℕ) * ∑' k, f k) := by
    have hmul : HasSum (fun n => x ^ (a : ℕ) * f n) (x ^ (a : ℕ) * ∑' k, f k) :=
      hf.mul_left (x ^ (a : ℕ))
    refine hmul.congr_fun fun n => ?_
    simp only [g, f, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring
  have hg_init : ∑ i ∈ Finset.range (a : ℕ), g i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hlt : i < (a : ℕ) := Finset.mem_range.mp hi
    simp [g, Nat.not_le.mpr hlt]
  have hg : HasSum g (x ^ (a : ℕ) * ∑' k, f k) := by
    rw [← hasSum_nat_add_iff' (a : ℕ), hg_init, sub_zero]
    exact hg_shift
  have hsub : HasSum (fun k => f k - g k) ((∑' k, f k) - x ^ (a : ℕ) * ∑' k, f k) :=
    hf.sub hg
  have heq : (fun k : ℕ => (dInd T k : ℝ) * x ^ k) = fun k => f k - g k := by
    funext k
    have hsp := dInd_split hSinf hclean hTS ha k
    simp only [f, g]
    rw [hsp]
    split_ifs <;> push_cast <;> ring
  rw [heq, hsub.tsum_eq]
  ring

private lemma tsum_dInd_sdiff_finset {S : Set ℕ+} {N : ℕ} (hSinf : S.Infinite)
    (hclean : ∀ m : ℕ, N < m → clean S m) (U : Finset ℕ+) (hU : (U : Set ℕ+) ⊆ S)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∑' k : ℕ, (dInd S k : ℝ) * x ^ k =
      (∏ b ∈ U, (1 - x ^ (b : ℕ))) * ∑' k : ℕ, (dInd (S \ (U : Set ℕ+)) k : ℝ) * x ^ k := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U haU ih =>
    have hUsub : (U : Set ℕ+) ⊆ S := by
      intro z hz
      exact hU (Finset.mem_insert_of_mem hz)
    have haS : a ∈ S := hU (Finset.mem_insert_self a U)
    have haDiff : a ∈ S \ (U : Set ℕ+) := ⟨haS, haU⟩
    have hset : S \ ((insert a U : Finset ℕ+) : Set ℕ+) = (S \ (U : Set ℕ+)) \ {a} := by
      ext z
      simp only [Finset.coe_insert, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [ih hUsub, tsum_dInd_step hSinf hclean Set.diff_subset haDiff hx0 hx1,
        Finset.prod_insert haU, hset]
    ring

private lemma poly_bound_contradiction (D : ℕ) (P : Polynomial ℝ) (hPdeg : P.natDegree ≤ D)
    (hP0 : P.eval 0 = 1) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 0 < x → x < 1 → |P.eval x| ≤ C * (1 - x) ^ (D + 1)) : False := by
  classical
  set Q : Polynomial ℝ := P.comp (Polynomial.C 1 - Polynomial.X)
  have hQeval : ∀ t : ℝ, Q.eval t = P.eval (1 - t) := by
    intro t
    simp [Q, Polynomial.eval_comp]
  have hQne : Q ≠ 0 := by
    intro h0
    have h1 : Q.eval 1 = 0 := by simp [h0]
    rw [hQeval 1, sub_self, hP0] at h1
    norm_num at h1
  have hQdeg : Q.natDegree ≤ D := by
    have h1 : (Polynomial.C (1 : ℝ) - Polynomial.X).natDegree ≤ 1 := by
      calc (Polynomial.C (1 : ℝ) - Polynomial.X).natDegree
          ≤ max (Polynomial.C (1 : ℝ)).natDegree Polynomial.X.natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 1 := by simp
    calc Q.natDegree
        ≤ P.natDegree * (Polynomial.C (1 : ℝ) - Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ D * 1 := Nat.mul_le_mul hPdeg h1
      _ = D := mul_one D
  have hex : ∃ m : ℕ, Q.coeff m ≠ 0 := by
    by_contra h
    push_neg at h
    apply hQne
    ext m
    exact h m
  set m : ℕ := Nat.find hex
  have hm_ne : Q.coeff m ≠ 0 := Nat.find_spec hex
  have hm_min : ∀ i < m, Q.coeff i = 0 := fun i hi => by
    by_contra hne
    exact Nat.find_min hex hi hne
  have hm_le : m ≤ D := le_trans (Polynomial.le_natDegree_of_ne_zero hm_ne) hQdeg
  set M : ℝ := ∑ i ∈ Finset.Ico (m + 1) (D + 1), |Q.coeff i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlin : ∀ t : ℝ, 0 < t → t < 1 → |Q.coeff m| ≤ (C + M) * t := by
    intro t ht0 ht1
    have hQsum : Q.eval t = ∑ i ∈ Finset.range (D + 1), Q.coeff i * t ^ i :=
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQdeg) t
    have hsplit : Q.eval t =
        Q.coeff m * t ^ m + ∑ i ∈ Finset.Ico (m + 1) (D + 1), Q.coeff i * t ^ i := by
      rw [hQsum]
      have h1 : Finset.range (D + 1) = Finset.range (m + 1) ∪ Finset.Ico (m + 1) (D + 1) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (D + 1)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
        omega
      rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
      have hzero : ∑ i ∈ Finset.range m, Q.coeff i * t ^ i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [hm_min i (Finset.mem_range.mp hi), zero_mul]
      rw [hzero, zero_add]
    have htail : |∑ i ∈ Finset.Ico (m + 1) (D + 1), Q.coeff i * t ^ i| ≤ M * t ^ (m + 1) := by
      calc |∑ i ∈ Finset.Ico (m + 1) (D + 1), Q.coeff i * t ^ i|
          ≤ ∑ i ∈ Finset.Ico (m + 1) (D + 1), |Q.coeff i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Ico (m + 1) (D + 1), |Q.coeff i| * t ^ (m + 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [abs_mul, abs_of_pos (pow_pos ht0 i)]
            have hpow : t ^ i ≤ t ^ (m + 1) :=
              pow_le_pow_of_le_one ht0.le ht1.le (Finset.mem_Ico.mp hi).1
            exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = M * t ^ (m + 1) := (Finset.sum_mul _ _ _).symm
    have hQb : |Q.eval t| ≤ C * t ^ (D + 1) := by
      rw [hQeval t]
      have := hbound (1 - t) (by linarith) (by linarith)
      simpa [sub_sub_cancel] using this
    have hpowD : t ^ (D + 1) ≤ t ^ (m + 1) :=
      pow_le_pow_of_le_one ht0.le ht1.le (by omega)
    have hlead : |Q.coeff m| * t ^ m ≤ (C + M) * t ^ (m + 1) := by
      have htri : |Q.coeff m * t ^ m| ≤ |Q.eval t| +
          |∑ i ∈ Finset.Ico (m + 1) (D + 1), Q.coeff i * t ^ i| := by
        have hrew : Q.coeff m * t ^ m =
            Q.eval t - ∑ i ∈ Finset.Ico (m + 1) (D + 1), Q.coeff i * t ^ i := by linarith
        rw [hrew]
        exact abs_sub _ _
      rw [abs_mul, abs_of_pos (pow_pos ht0 m)] at htri
      nlinarith
    have htm : 0 < t ^ m := pow_pos ht0 m
    have hrew : (C + M) * t ^ (m + 1) = ((C + M) * t) * t ^ m := by
      rw [pow_succ]; ring
    rw [hrew] at hlead
    exact le_of_mul_le_mul_right hlead htm
  have hpos : 0 < |Q.coeff m| := abs_pos.mpr hm_ne
  set t0 : ℝ := min (1 / 2) (|Q.coeff m| / (2 * (C + M + 1)))
  have ht0_pos : 0 < t0 := lt_min (by norm_num) (div_pos hpos (by linarith))
  have ht0_lt1 : t0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1 := hlin t0 ht0_pos ht0_lt1
  have h2 : t0 ≤ |Q.coeff m| / (2 * (C + M + 1)) := min_le_right _ _
  have h3 : (C + M) * t0 ≤ (C + M) * (|Q.coeff m| / (2 * (C + M + 1))) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : (C + M) * (|Q.coeff m| / (2 * (C + M + 1))) < |Q.coeff m| := by
    have hden : 0 < 2 * (C + M + 1) := by linarith
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  linarith

/--
Let $S$ be a nonempty set of positive integers. We say that a positive integer $n$ is clean if it has a unique representation as a sum of an odd number of distinct elements from $S$. Prove that there exist infinitely many positive integers that are not clean.
-/
theorem imosl_2015_c6 (S : Set ℕ+) (hS : S.Nonempty): ∀ (N : ℕ), ∃ (m : ℕ), N < m ∧ ¬ clean S m := by
  by_cases hfin : S.Finite
  · exact finite_S_inf_bad S hfin
  · have hSinf : S.Infinite := hfin
    intro N
    by_contra hno
    push_neg at hno
    obtain ⟨D, hD⟩ := exists_D_dInd_zero hS hSinf hno
    obtain ⟨U, hUsub, hUcard⟩ := hSinf.exists_subset_card_eq (D + 2)
    set P : Polynomial ℝ := ∑ k ∈ Finset.range (D + 1), Polynomial.C (dInd S k : ℝ) * Polynomial.X ^ k
    have hPdeg : P.natDegree ≤ D := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (dInd S k : ℝ) k) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hP0 : P.eval 0 = 1 := by
      simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.sum_eq_single 0]
      · simp [dInd_zero S]
      · intro k _ hk0
        simp [zero_pow hk0]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos D)) h0
    set C : ℝ := ∏ b ∈ U, (b : ℝ)
    have hC : 0 ≤ C := Finset.prod_nonneg fun b _ => Nat.cast_nonneg (b : ℕ)
    refine poly_bound_contradiction D P hPdeg hP0 C hC fun x hx0 hx1 => ?_
    have hPeq : P.eval x = ∑' k : ℕ, (dInd S k : ℝ) * x ^ k := by
      rw [tsum_eq_sum (s := Finset.range (D + 1))]
      · simp [P, Polynomial.eval_finset_sum]
      · intro k hk
        have hgt : D < k := by
          simp only [Finset.mem_range, not_lt] at hk
          omega
        simp [hD k hgt]
    rw [hPeq, tsum_dInd_sdiff_finset hSinf hno U hUsub hx0 hx1, abs_mul]
    have hprod_nonneg : 0 ≤ ∏ b ∈ U, (1 - x ^ (b : ℕ)) := by
      refine Finset.prod_nonneg fun b _ => ?_
      have hpow : x ^ (b : ℕ) ≤ 1 := pow_le_one₀ hx0.le hx1.le
      linarith
    have hprod_le : ∏ b ∈ U, (1 - x ^ (b : ℕ)) ≤ (1 - x) ^ (D + 2) * C := by
      calc ∏ b ∈ U, (1 - x ^ (b : ℕ))
          ≤ ∏ b ∈ U, ((1 - x) * (b : ℝ)) := by
            refine Finset.prod_le_prod (fun b _ => ?_) (fun b _ => ?_)
            · have : x ^ (b : ℕ) ≤ 1 := pow_le_one₀ hx0.le hx1.le
              linarith
            · have hgeom : (∑ i ∈ Finset.range (b : ℕ), x ^ i) * (1 - x) = 1 - x ^ (b : ℕ) :=
                geom_sum_mul_neg x (b : ℕ)
              have hsum_le : ∑ i ∈ Finset.range (b : ℕ), x ^ i ≤ (b : ℝ) := by
                calc ∑ i ∈ Finset.range (b : ℕ), x ^ i
                    ≤ ∑ _i ∈ Finset.range (b : ℕ), (1 : ℝ) :=
                      Finset.sum_le_sum fun i _ => pow_le_one₀ hx0.le hx1.le
                  _ = (b : ℝ) := by simp
              rw [← hgeom]
              nlinarith
        _ = (∏ _b ∈ U, (1 - x)) * (∏ b ∈ U, (b : ℝ)) := Finset.prod_mul_distrib
        _ = (1 - x) ^ (D + 2) * C := by simp [hUcard, C]
    have htail := abs_tsum_dInd_le (S \ (U : Set ℕ+)) hx0 hx1
    rw [abs_of_nonneg hprod_nonneg]
    have h1x : 0 < 1 - x := by linarith
    calc (∏ b ∈ U, (1 - x ^ (b : ℕ))) * |∑' k : ℕ, (dInd (S \ (U : Set ℕ+)) k : ℝ) * x ^ k|
        ≤ ((1 - x) ^ (D + 2) * C) * (1 - x)⁻¹ :=
          mul_le_mul hprod_le htail (abs_nonneg _) (mul_nonneg (pow_nonneg h1x.le _) hC)
      _ = C * (1 - x) ^ (D + 1) := by
          rw [pow_succ]
          field_simp [h1x.ne']
