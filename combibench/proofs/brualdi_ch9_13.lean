import Mathlib

private def liftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (σ i))
  invFun := Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (σ.symm i))
  left_inv j := by
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i; simp
  right_inv j := by
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i; simp

private lemma exists_col_choice {n m k : ℕ} (r : ℕ → ℕ) (A : Matrix (Fin m) (Fin (n + 1)) ℕ)
    (hA : ∀ i j, A i j ∈ Finset.Icc 1 k)
    (hr : ∀ i ∈ Finset.Icc 1 k,
      (∑ x : Fin m, ∑ y : Fin (n + 1), if A x y = i then 1 else 0) = (n + 1) * r i) :
    ∃ c : Fin m → Fin (n + 1),
      ∀ i ∈ Finset.Icc 1 k, (∑ x : Fin m, if A x (c x) = i then 1 else 0) = r i := by
  classical
  let Y := Σ i : {i // i ∈ Finset.Icc 1 k}, Fin (r i.1)
  let t : Fin m → Finset Y := fun x =>
    Finset.univ.filter (fun y => ∃ j : Fin (n + 1), A x j = y.1.1)
  have hHall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion t).card := by
    intro s
    let P : ℕ → Prop := fun i => ∃ x ∈ s, ∃ j : Fin (n + 1), A x j = i
    have hbi : s.biUnion t = Finset.univ.filter (fun y : Y => P y.1.1) := by
      ext y
      simp [t, P]
    have hcard : (s.biUnion t).card = ∑ i ∈ Finset.Icc 1 k, if P i then r i else 0 := by
      rw [hbi, Finset.card_filter, Fintype.sum_sigma]
      have hinner : ∀ x : {i // i ∈ Finset.Icc 1 k},
          (∑ _ : Fin (r x.1), if P x.1 then 1 else 0) = if P x.1 then r x.1 else 0 := by
        intro x; simp
      simp_rw [hinner]
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach (Finset.Icc 1 k) (fun i => if P i then r i else 0)
    have hle : (n + 1) * s.card ≤ (n + 1) * (s.biUnion t).card := by
      rw [hcard, Finset.mul_sum]
      have h1 : (n + 1) * s.card =
          ∑ i ∈ Finset.Icc 1 k, ∑ x ∈ s, ∑ j : Fin (n + 1), if A x j = i then 1 else 0 := by
        calc
          (n + 1) * s.card = ∑ _x ∈ s, ∑ _j : Fin (n + 1), (1 : ℕ) := by
            simp [mul_comm]
          _ = ∑ x ∈ s, ∑ j : Fin (n + 1), ∑ i ∈ Finset.Icc 1 k, if A x j = i then 1 else 0 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
            simp [hA x j]
          _ = ∑ i ∈ Finset.Icc 1 k, ∑ x ∈ s, ∑ j : Fin (n + 1), if A x j = i then 1 else 0 := by
            trans ∑ x ∈ s, ∑ i ∈ Finset.Icc 1 k, ∑ j : Fin (n + 1), if A x j = i then 1 else 0
            · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
            · exact Finset.sum_comm
      rw [h1]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases hPi : P i
      · simp only [hPi, ↓reduceIte]
        rw [← hr i hi]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      · simp only [hPi, ↓reduceIte, mul_zero]
        have hzero : ∀ x ∈ s, ∀ j : Fin (n + 1), A x j ≠ i := by
          intro x hx j hEq
          exact hPi ⟨x, hx, j, hEq⟩
        have : (∑ x ∈ s, ∑ j : Fin (n + 1), if A x j = i then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun j _ => ?_
          simp [hzero x hx j]
        omega
    exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos n)
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hcardY : Fintype.card Y = m := by
    have hmul : (n + 1) * Fintype.card Y = (n + 1) * m := by
      have hcY : Fintype.card Y = ∑ i ∈ Finset.Icc 1 k, r i := by
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        rw [Finset.univ_eq_attach]
        simpa using Finset.sum_attach (Finset.Icc 1 k) (fun i => r i)
      rw [hcY, Finset.mul_sum]
      calc
        ∑ i ∈ Finset.Icc 1 k, (n + 1) * r i
            = ∑ i ∈ Finset.Icc 1 k, ∑ x : Fin m, ∑ j : Fin (n + 1),
                if A x j = i then 1 else 0 := by
              refine Finset.sum_congr rfl fun i hi => (hr i hi).symm
        _ = ∑ x : Fin m, ∑ j : Fin (n + 1), ∑ i ∈ Finset.Icc 1 k,
                if A x j = i then 1 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ _x : Fin m, ∑ _j : Fin (n + 1), (1 : ℕ) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
              simp [hA x j]
        _ = (n + 1) * m := by simp [mul_comm]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcardY]⟩
  let e : Fin m ≃ Y := Equiv.ofBijective f hf_bij
  have hex : ∀ x : Fin m, ∃ j : Fin (n + 1), A x j = (f x).1.1 := fun x => by
    have hx := hf_mem x
    simp [t] at hx
    exact hx
  choose c hc using hex
  refine ⟨c, fun i hi => ?_⟩
  calc
    (∑ x : Fin m, if A x (c x) = i then 1 else 0)
        = ∑ x : Fin m, if (e x).1.1 = i then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => by simp [e, hc x]
    _ = ∑ y : Y, if y.1.1 = i then 1 else 0 :=
          Equiv.sum_comp e (fun y : Y => if y.1.1 = i then 1 else 0)
    _ = ∑ i' : {i // i ∈ Finset.Icc 1 k}, ∑ _ : Fin (r i'.1), if i'.1 = i then 1 else 0 :=
          Fintype.sum_sigma _
    _ = ∑ i' ∈ Finset.Icc 1 k, if i' = i then r i' else 0 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite,
            mul_one, mul_zero]
          rw [Finset.univ_eq_attach]
          simpa using Finset.sum_attach (Finset.Icc 1 k) (fun i' => if i' = i then r i' else 0)
    _ = r i := by simp [hi]

private lemma brualdi_ch9_13_aux (n m k : ℕ) (r : ℕ → ℕ) (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ∈ Finset.Icc 1 k)
    (hr : ∀ i ∈ Finset.Icc 1 k, (∑ x : Fin m, ∑ y : Fin n, if A x y = i then 1 else 0) = n * r i) :
    ∃ (rσ : Fin m → Equiv.Perm (Fin n)),
      ∀ j : Fin n, ∀ i ∈ Finset.Icc 1 k,
      (∑ x : Fin m, if A x ((rσ x) j) = i then 1 else 0) = r i := by
  induction n with
  | zero =>
    exact ⟨fun _ => Equiv.refl _, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := exists_col_choice r A hA hr
    let τ : Fin m → Equiv.Perm (Fin (n + 1)) := fun x => Equiv.swap (Fin.last n) (c x)
    let A' : Matrix (Fin m) (Fin n) ℕ := fun x y => A x (τ x (Fin.castSucc y))
    have hA' : ∀ i j, A' i j ∈ Finset.Icc 1 k := fun i j => hA i _
    have hr' : ∀ i ∈ Finset.Icc 1 k,
        (∑ x : Fin m, ∑ y : Fin n, if A' x y = i then 1 else 0) = n * r i := by
      intro i hi
      have htot : (∑ x : Fin m, ∑ y : Fin (n + 1), if A x (τ x y) = i then 1 else 0) =
          (n + 1) * r i := by
        rw [← hr i hi]
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Equiv.sum_comp (τ x) (fun y => if A x y = i then 1 else 0)
      have hsplit : (∑ x : Fin m, ∑ y : Fin (n + 1), if A x (τ x y) = i then 1 else 0) =
          (∑ x : Fin m, ∑ y : Fin n, if A' x y = i then 1 else 0) +
          (∑ x : Fin m, if A x (c x) = i then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fin.sum_univ_castSucc]
        simp [A', τ]
      rw [hsplit, hc i hi] at htot
      have hmul : (n + 1) * r i = n * r i + r i := by ring
      omega
    obtain ⟨rσ', hrσ'⟩ := ih A' hA' hr'
    refine ⟨fun x => (liftPerm (rσ' x)).trans (τ x), fun j i hi => ?_⟩
    refine Fin.lastCases ?_ ?_ j
    · simpa [liftPerm, τ] using hc i hi
    · intro j'
      simpa [liftPerm, A'] using hrσ' j' i hi

/--
Let $A$ be a matrix with $n$ columns, with integer entries taken from the set $S=\{1,2, \ldots, k\}$. Assume that each integer $i$ in $S$ occurs exactly $n r_{i}$ times in $A$, where $r_{i}$ is an integer. Prove that it is possible to permute the entries in each row of $A$ to obtain a matrix $B$ in which each integer $i$ in $S$ appears $r_{i}$ times in each column.
-/
theorem brualdi_ch9_13 (n m k : ℕ) (r : ℕ → ℕ) (A : Matrix (Fin m) (Fin n) ℕ)
    (hn : n > 0) (hm : m > 0)(hk : k ≥ 1)
    (hA : ∀ i j, A i j ∈ Finset.Icc 1 k)
    (hr : ∀ i ∈ Finset.Icc 1 k, (∑ x : Fin m, ∑ y : Fin n, if A x y = i then 1 else 0) = n * r i) :
    ∃ (rσ : Fin m → Equiv.Perm (Fin n)),
      ∀ j : Fin n, ∀ i ∈ Finset.Icc 1 k,
      (∑ x : Fin m, if A x ((rσ x) j) = i then 1 else 0) = r i := by
  have _ : n > 0 ∧ m > 0 ∧ k ≥ 1 := ⟨hn, hm, hk⟩
  exact brualdi_ch9_13_aux n m k r A hA hr
