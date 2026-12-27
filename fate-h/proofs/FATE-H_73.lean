import Mathlib

private lemma exists_dvd_all_or_all_zero {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] :
    ∀ {n : ℕ} (f : Fin n → R),
      (∀ i, f i = 0) ∨ ∃ i, f i ≠ 0 ∧ ∀ j, ∃ c : R, f j = f i * c := by
  intro n
  induction n with
  | zero =>
    intro f
    exact Or.inl (fun i => Fin.elim0 i)
  | succ n ih =>
    intro f
    rcases ih (fun i => f i.succ) with hg | ⟨i, hi, hdiv⟩
    · by_cases h0 : f 0 = 0
      · left
        intro j
        exact Fin.cases h0 hg j
      · right
        refine ⟨0, h0, fun j => ?_⟩
        refine Fin.cases ?_ ?_ j
        · exact ⟨1, by simp⟩
        · intro j
          exact ⟨0, by rw [hg j, mul_zero]⟩
    · by_cases h0 : f 0 = 0
      · right
        refine ⟨i.succ, hi, fun j => ?_⟩
        refine Fin.cases ?_ ?_ j
        · exact ⟨0, by rw [h0, mul_zero]⟩
        · intro j
          exact hdiv j
      · rcases ValuationRing.cond (f 0) (f i.succ) with ⟨c, hc | hc⟩
        · right
          refine ⟨0, h0, fun j => ?_⟩
          refine Fin.cases ?_ ?_ j
          · exact ⟨1, by simp⟩
          · intro j
            rcases hdiv j with ⟨d, hd⟩
            exact ⟨c * d, by rw [hd, ← hc, mul_assoc]⟩
        · right
          refine ⟨i.succ, hi, fun j => ?_⟩
          refine Fin.cases ?_ ?_ j
          · exact ⟨c, hc.symm⟩
          · intro j
            exact hdiv j

/- If $R$ is a valuation ring, then an $R$-module $A$ is flat if it is torsion-free.-/
theorem flat_of_noZeroSMulDivisor {R A : Type} [CommRing R] [IsDomain R] [ValuationRing R] [AddCommGroup A]
    [Module R A] [NoZeroSMulDivisors R A] : Module.Flat R A := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation ?_
  intro l f x hrel
  rcases exists_dvd_all_or_all_zero f with hall | ⟨i, hi, hdiv⟩
  · refine ⟨l, fun r j => if r = j then (1 : R) else 0, x, ?_, ?_⟩
    · intro r
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hjr
        simp [Ne.symm hjr]
      · simp
    · intro j
      simp [hall]
  · choose c hc using hdiv
    have hzero : f i • (x i + ∑ j ∈ Finset.univ.erase i, c j • x j) = 0 := by
      have hsplit : f i • x i + ∑ j ∈ Finset.univ.erase i, f j • x j = ∑ j : Fin l, f j • x j :=
        Finset.add_sum_erase Finset.univ (fun j => f j • x j) (Finset.mem_univ i)
      rw [hrel] at hsplit
      have hrest : (∑ j ∈ Finset.univ.erase i, f j • x j) =
          f i • (∑ j ∈ Finset.univ.erase i, c j • x j) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hc j, mul_smul]
      rw [hrest, ← smul_add] at hsplit
      exact hsplit
    have hxi0 : x i + ∑ j ∈ Finset.univ.erase i, c j • x j = 0 :=
      (smul_eq_zero.mp hzero).resolve_left hi
    have hxi : x i = - ∑ j ∈ Finset.univ.erase i, c j • x j :=
      eq_neg_of_add_eq_zero_left hxi0
    let y : Fin l → A := fun j => if j = i then 0 else x j
    let a : Fin l → Fin l → R := fun r j =>
      if r = i then (if j = i then 0 else - c j)
      else (if j = r then 1 else 0)
    refine ⟨l, a, y, ?_, ?_⟩
    · intro r
      by_cases hri : r = i
      · subst hri
        have hsum : (∑ j : Fin l, a r j • y j) =
            ∑ j ∈ Finset.univ.erase r, (- c j) • x j := by
          rw [← Finset.add_sum_erase Finset.univ (fun j => a r j • y j) (Finset.mem_univ r)]
          simp only [a, y, ↓reduceIte, zero_smul, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjr : j ≠ r := Finset.ne_of_mem_erase hj
          simp [hjr]
        rw [hsum, hxi]
        simp [Finset.sum_neg_distrib]
      · have hsum : (∑ j : Fin l, a r j • y j) = x r := by
          rw [Finset.sum_eq_single r]
          · simp [a, y, hri]
          · intro j _ hjr
            simp [a, hri, hjr]
          · simp
        exact hsum.symm
    · intro j
      by_cases hji : j = i
      · subst hji
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hri : r = j
        · subst hri
          simp [a]
        · simp [a, hri, Ne.symm hri]
      · have hsum : (∑ r : Fin l, f r * a r j) = f i * (- c j) + f j * 1 := by
          rw [← Finset.add_sum_erase Finset.univ (fun r => f r * a r j) (Finset.mem_univ i)]
          congr 1
          · simp [a, hji]
          · rw [Finset.sum_eq_single j]
            · simp [a, hji]
            · intro r hr hnr
              have hri : r ≠ i := Finset.ne_of_mem_erase hr
              simp [a, hri, Ne.symm hnr]
            · intro h
              exact absurd (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) h
        rw [hsum, hc j]
        ring
