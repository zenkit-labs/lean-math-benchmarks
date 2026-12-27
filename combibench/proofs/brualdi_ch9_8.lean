import Mathlib

variable {α : Type*}

structure SDR {n : ℕ} (A : Fin n → Finset α) where
  toFun : Fin n → α
  mem_Ai : ∀ i, toFun i ∈ A i
  pairwise : ∀ i j, i ≠ j → toFun i ≠ toFun j

instance {n : ℕ} (A : Fin n → Finset α) : CoeFun (SDR A) (fun _ => Fin n → α) where
  coe s := s.toFun

noncomputable instance {n : ℕ} (A : Fin n → Finset α) : Fintype (SDR A) := by
  classical
  let Y := Finset.biUnion (@Finset.univ (Fin n) _) A
  if h : Nonempty (SDR A) then
    exact Fintype.ofSurjective (α := (Fin n → Y))
      (fun f ↦ if h1 : (∃(g : SDR A), ∀ i, f i = g i) then ⟨fun i => f i,
          fun i ↦ by have ⟨g, hg⟩ := h1; simp [hg, g.mem_Ai],
          fun i j hij ↦ by have ⟨g, hg⟩ := h1; simp [hg, g.pairwise i j hij]⟩
        else Classical.choice (α := (SDR A)) h) <| fun g ↦
          ⟨fun i => ⟨g i, by simp [Y]; use i; simp [g.mem_Ai]⟩, by
            simp; suffices ∃ (g' : SDR A), ∀ (i : Fin n), g.toFun i = g'.toFun i by simp [this]
            use g; simp⟩
  else exact fintypeOfNotInfinite (fun h1 ↦ by aesop)

abbrev A : Fin 6 → Finset ℕ := fun i ↦ match i with
  | 1 => {1, 2}
  | 2 => {2, 3}
  | 3 => {3, 4}
  | 4 => {4, 5}
  | 5 => {5, 6}
  | 6 => {6, 1}

private def sdrU : SDR A where
  toFun i := i.val + 1
  mem_Ai := by
    intro i
    fin_cases i <;> simp [A]
  pairwise := by
    intro i j hij h
    apply hij
    apply Fin.ext
    omega

private def sdrV : SDR A where
  toFun i := if i = 0 then 6 else i.val
  mem_Ai := by
    intro i
    fin_cases i <;> simp [A]
  pairwise := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

private lemma sdr_eq_of_toFun {s t : SDR A} (h : s.toFun = t.toFun) : s = t := by
  cases s
  cases t
  simp_all

private lemma sdr_char (s : SDR A) : s = sdrU ∨ s = sdrV := by
  have h0mem : s 0 = 6 ∨ s 0 = 1 := by
    have h := s.mem_Ai 0
    simp [A] at h
    exact h
  rcases h0mem with h0 | h0
  · right
    apply sdr_eq_of_toFun
    funext i
    have h5 : s 5 = 5 := by
      have hmem := s.mem_Ai 5
      have hne := s.pairwise 5 0 (by decide)
      simp [A] at hmem
      omega
    have h4 : s 4 = 4 := by
      have hmem := s.mem_Ai 4
      have hne := s.pairwise 4 5 (by decide)
      simp [A] at hmem
      omega
    have h3 : s 3 = 3 := by
      have hmem := s.mem_Ai 3
      have hne := s.pairwise 3 4 (by decide)
      simp [A] at hmem
      omega
    have h2 : s 2 = 2 := by
      have hmem := s.mem_Ai 2
      have hne := s.pairwise 2 3 (by decide)
      simp [A] at hmem
      omega
    have h1 : s 1 = 1 := by
      have hmem := s.mem_Ai 1
      have hne := s.pairwise 1 2 (by decide)
      simp [A] at hmem
      omega
    fin_cases i <;> simp [sdrV, h0, h1, h2, h3, h4, h5]
  · left
    apply sdr_eq_of_toFun
    funext i
    have h1 : s 1 = 2 := by
      have hmem := s.mem_Ai 1
      have hne := s.pairwise 1 0 (by decide)
      simp [A] at hmem
      omega
    have h2 : s 2 = 3 := by
      have hmem := s.mem_Ai 2
      have hne := s.pairwise 2 1 (by decide)
      simp [A] at hmem
      omega
    have h3 : s 3 = 4 := by
      have hmem := s.mem_Ai 3
      have hne := s.pairwise 3 2 (by decide)
      simp [A] at hmem
      omega
    have h4 : s 4 = 5 := by
      have hmem := s.mem_Ai 4
      have hne := s.pairwise 4 3 (by decide)
      simp [A] at hmem
      omega
    have h5 : s 5 = 6 := by
      have hmem := s.mem_Ai 5
      have hne := s.pairwise 5 4 (by decide)
      simp [A] at hmem
      omega
    fin_cases i <;> simp [sdrU, h0, h1, h2, h3, h4, h5]

private lemma sdrU_ne_sdrV : sdrU ≠ sdrV := by
  intro h
  have h0 := congrFun (congrArg SDR.toFun h) 0
  simp [sdrU, sdrV] at h0

abbrev brualdi_ch9_8_solution : ℕ := 2

/--
Let $\mathcal{A}=\left(A_{1}, A_{2}, A_{3}, A_{4}, A_{5}, A_{6}\right)$, where \[ \begin{aligned} & A_{1}=\{1,2\}, A_{2}=\{2,3\}, A_{3}=\{3,4\} \\ & A_{4}=\{4,5\}, A_{5}=\{5,6\}, A_{6}=\{6,1\} \end{aligned} \] Determine the number of different SDRs that $\mathcal{A}$ has.
-/
theorem brualdi_ch9_8 : Fintype.card (SDR A) = brualdi_ch9_8_solution := by
  classical
  rw [Fintype.card]
  have huniv : (Finset.univ : Finset (SDR A)) = ({sdrU, sdrV} : Finset (SDR A)) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact sdr_char s
  rw [huniv]
  rw [Finset.card_pair sdrU_ne_sdrV]
