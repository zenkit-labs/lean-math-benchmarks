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

private lemma SDR.ext {n : ℕ} {A : Fin n → Finset α} {s t : SDR A}
    (h : ∀ i, s i = t i) : s = t := by
  cases s with
  | mk fs hms hps =>
    cases t with
    | mk ft hmt hpt =>
      have hst : fs = ft := funext h
      subst hst
      rfl

private lemma sdr_value_bounds {n : ℕ} {A : Fin n → Finset ℕ}
    (hA : ∀ i, A i = Finset.Icc 1 n \ {i.1 + 1})
    (s : SDR A) (i : Fin n) :
    1 ≤ s i ∧ s i ≤ n ∧ s i ≠ i.1 + 1 := by
  have hmem := s.mem_Ai i
  rw [hA i, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hmem
  omega

private def sdrFin {n : ℕ} (A : Fin n → Finset ℕ)
    (hA : ∀ i, A i = Finset.Icc 1 n \ {i.1 + 1})
    (s : SDR A) (i : Fin n) : Fin n :=
  ⟨s i - 1, by
    have h := sdr_value_bounds hA s i
    omega⟩

private lemma sdrFin_injective {n : ℕ} (A : Fin n → Finset ℕ)
    (hA : ∀ i, A i = Finset.Icc 1 n \ {i.1 + 1})
    (s : SDR A) : Function.Injective (sdrFin A hA s) := by
  intro i j hij
  by_contra hne
  have hvals : sdrFin A hA s i = sdrFin A hA s j := hij
  have hv := congrArg Fin.val hvals
  have hi := sdr_value_bounds hA s i
  have hj := sdr_value_bounds hA s j
  simp only [sdrFin] at hv
  have hsi : s i = s j := by omega
  exact s.pairwise i j hne hsi

private lemma sdrFin_ne {n : ℕ} (A : Fin n → Finset ℕ)
    (hA : ∀ i, A i = Finset.Icc 1 n \ {i.1 + 1})
    (s : SDR A) (i : Fin n) : sdrFin A hA s i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  have hi := sdr_value_bounds hA s i
  simp only [sdrFin] at hv
  exact hi.2.2 (by omega)

private noncomputable def sdrToPerm {n : ℕ} (A : Fin n → Finset ℕ)
    (hA : ∀ i, A i = Finset.Icc 1 n \ {i.1 + 1})
    (s : SDR A) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (sdrFin A hA s)
    ((Finite.injective_iff_bijective).mp (sdrFin_injective A hA s))

private def permToSDR {n : ℕ} (A : Fin n → Finset ℕ)
    (hA : ∀ i, A i = Finset.Icc 1 n \ {i.1 + 1})
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) : SDR A where
  toFun i := (σ i).1 + 1
  mem_Ai i := by
    rw [hA i, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨⟨by omega, by have hi := (σ i).isLt; omega⟩, ?_⟩
    intro h
    have hv : (σ i).1 = i.1 := by omega
    exact hσ i (Fin.ext hv)
  pairwise i j hij := by
    intro h
    have hv : (σ i).1 = (σ j).1 := by omega
    exact hij (σ.injective (Fin.ext hv))

private lemma sdrToPerm_ne {n : ℕ} (A : Fin n → Finset ℕ)
    (hA : ∀ i, A i = Finset.Icc 1 n \ {i.1 + 1})
    (s : SDR A) (i : Fin n) : sdrToPerm A hA s i ≠ i := by
  exact sdrFin_ne A hA s i

private noncomputable def sdrEquivDerangements (n : ℕ) (A : Fin n → Finset ℕ)
    (hA : ∀ i, A i = Finset.Icc 1 n \ {i.1 + 1}) :
    SDR A ≃ ↥(derangements (Fin n)) where
  toFun s := ⟨sdrToPerm A hA s, sdrToPerm_ne A hA s⟩
  invFun d := permToSDR A hA d.1 d.2
  left_inv s := by
    apply SDR.ext
    intro i
    have hi := sdr_value_bounds hA s i
    simp [permToSDR, sdrToPerm, sdrFin]
    omega
  right_inv d := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply Fin.ext
    simp [sdrToPerm, sdrFin, permToSDR]

private lemma fin_add_one_ne_self {m : ℕ} (hm : m ≥ 1) (i : Fin (m + 1)) : i + 1 ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_add, Fin.val_one'] at hv
  rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1)] at hv
  have hi := i.isLt
  by_cases hlt : i.1 + 1 < m + 1
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have heq : i.1 + 1 = m + 1 := by omega
    rw [heq, Nat.mod_self] at hv
    omega

private lemma sdr_nonempty (n : ℕ) (hn : n > 1) (A : Fin n → Finset ℕ)
    (hA : ∀ i, A i = Finset.Icc 1 n \ {i.1 + 1}) : Nonempty (SDR A) := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : m ≥ 1 := by omega
    let σ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1)
    have hσ : ∀ i, σ i ≠ i := by
      intro i h
      have h' : i + 1 = i := by
        simpa [σ] using h
      exact fin_add_one_ne_self hm i h'
    exact ⟨permToSDR A hA σ hσ⟩

/--
Let $n>1$, and let $\mathcal{A}=\left(A_{1}, A_{2}, \ldots, A_{n}\right)$ be the family of subsets of $\{1,2, \ldots, n\}$, where \[ A_{i}=\{1,2, \ldots, n\}-\{i\}, \quad(i=1,2, \ldots, n) \] Prove that $\mathcal{A}$ has an SDR and that the number of SDRs is the $n$th derangement number $D_{n}$.
-/
theorem brualdi_ch9_11 (n : ℕ) (hn : n > 1) (A : Fin n → Finset ℕ)
    (hA : ∀ i, A i = Finset.Icc 1 n \ {i.1 + 1}) :
    Nonempty (SDR A) ∧ Fintype.card (SDR A) = numDerangements n := by
  constructor
  · exact sdr_nonempty n hn A hA
  · have hcard : Fintype.card (SDR A) = Fintype.card ↥(derangements (Fin n)) :=
      Fintype.card_congr (sdrEquivDerangements n A hA)
    exact hcard.trans card_derangements_fin_eq_numDerangements
