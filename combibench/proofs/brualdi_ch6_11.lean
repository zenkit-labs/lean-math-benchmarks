import Mathlib

abbrev brualdi_ch6_11_solution : ℕ := 24024

private lemma card_perm_fixing {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) :
    (Finset.univ.filter (fun σ : Equiv.Perm α => ∀ x ∈ S, σ x = x)).card =
      (Fintype.card α - S.card).factorial := by
  rw [← Fintype.card_subtype]
  have e : {σ : Equiv.Perm α // ∀ x ∈ S, σ x = x} ≃ Equiv.Perm {x // x ∉ S} :=
    { toFun := fun σ =>
        { toFun := fun x => ⟨σ.1 x.1, by
            intro hx
            have hfix := σ.2 (σ.1 x.1) hx
            have : σ.1 x.1 = x.1 := σ.1.injective (by simpa using hfix)
            exact x.2 (this ▸ hx)⟩
          invFun := fun x => ⟨σ.1.symm x.1, by
            intro hx
            have hfix := σ.2 (σ.1.symm x.1) hx
            have : σ.1.symm x.1 = x.1 := by simpa using hfix.symm
            exact x.2 (this ▸ hx)⟩
          left_inv := fun x => by apply Subtype.ext; simp
          right_inv := fun x => by apply Subtype.ext; simp }
      invFun := fun τ =>
        ⟨{ toFun := fun x => if h : x ∈ S then x else (τ ⟨x, h⟩ : α)
           invFun := fun x => if h : x ∈ S then x else (τ.symm ⟨x, h⟩ : α)
           left_inv := fun x => by
             by_cases h : x ∈ S
             · simp [h]
             · simp [h, (τ ⟨x, h⟩).2]
           right_inv := fun x => by
             by_cases h : x ∈ S
             · simp [h]
             · simp [h, (τ.symm ⟨x, h⟩).2] },
         by intro x hx; simp [hx]⟩
      left_inv := fun σ => by
        apply Subtype.ext
        ext x
        by_cases hx : x ∈ S
        · simp [hx, σ.2 x hx]
        · simp [hx]
      right_inv := fun τ => by
        ext x
        simp [x.2] }
  rw [Fintype.card_congr e, Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

private lemma card_avoid {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) :
    ((Finset.univ.filter (fun σ : Equiv.Perm α => ∀ x ∈ E, σ x ≠ x)).card : ℤ) =
      ∑ S ∈ E.powerset, (-1 : ℤ) ^ S.card * ((Fintype.card α - S.card).factorial : ℤ) := by
  have h1 : ((Finset.univ.filter (fun σ : Equiv.Perm α => ∀ x ∈ E, σ x ≠ x)).card : ℤ) =
      ∑ σ : Equiv.Perm α, if (∀ x ∈ E, σ x ≠ x) then (1 : ℤ) else 0 := by
    simp [Finset.sum_boole]
  rw [h1]
  have h2 : ∀ σ : Equiv.Perm α,
      (if (∀ x ∈ E, σ x ≠ x) then (1 : ℤ) else 0) =
        ∑ S ∈ E.powerset, if (∀ x ∈ S, σ x = x) then (-1 : ℤ) ^ S.card else 0 := by
    intro σ
    let F : Finset α := E.filter (fun x => σ x = x)
    have hpow : E.powerset.filter (fun S => ∀ x ∈ S, σ x = x) = F.powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, F, Finset.subset_iff]
      constructor
      · intro ⟨hSE, hfix⟩ x hxS
        exact ⟨hSE hxS, hfix x hxS⟩
      · intro h
        exact ⟨fun x hxS => (h hxS).1, fun x hxS => (h hxS).2⟩
    rw [← Finset.sum_filter, hpow, Finset.sum_powerset_neg_one_pow_card]
    have hF : F = ∅ ↔ ∀ x ∈ E, σ x ≠ x := by
      simp [F, Finset.filter_eq_empty_iff]
    by_cases h : ∀ x ∈ E, σ x ≠ x
    · rw [if_pos h, if_pos (hF.mpr h)]
    · rw [if_neg h, if_neg (mt hF.mp h)]
  simp_rw [h2]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, card_perm_fixing S]

/--
Determine the number of permutations of $\{1,2, \ldots, 8\}$ in which no even integer is in its natural position.
-/
theorem brualdi_ch6_11
    (sols : Finset (Equiv.Perm (Finset.Icc 1 8)))
    (h_sols : ∀ σ, σ ∈ sols ↔ (∀ i, Even i.1 → σ i ≠ i)) :
    sols.card = brualdi_ch6_11_solution := by
  let E : Finset (Finset.Icc 1 8) :=
    Finset.univ.filter (fun i => i.1 % 2 = 0)
  have h_eq : sols = Finset.univ.filter (fun σ : Equiv.Perm (Finset.Icc 1 8) => ∀ x ∈ E, σ x ≠ x) := by
    ext σ
    rw [h_sols]
    simp [E, Nat.even_iff]
  rw [h_eq]
  have hz : ((Finset.univ.filter (fun σ : Equiv.Perm (Finset.Icc 1 8) => ∀ x ∈ E, σ x ≠ x)).card : ℤ) =
      (brualdi_ch6_11_solution : ℤ) := by
    rw [card_avoid E]
    have hcard : Fintype.card (Finset.Icc 1 8) = 8 := by decide
    rw [hcard]
    decide
  exact Int.ofNat.inj hz
