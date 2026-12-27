import Mathlib

/-- Formal disproof of `combibench::brualdi_ch5_51`:
The statement omits `[Fintype X]`. Take `X = Option ℤ`, where `R` is the usual order on `some ℤ`
with `none` isolated, and `S` extends `R` by putting `none` below every `some z`.
Any pair `(p, q) ∈ S \ R` has `p = none` and `q = some z`, so adding just `(none, some z)`
violates transitivity with `(some z, some (z + 1)) ∈ R`. -/
theorem brualdi_ch5_51_disproof :
    ¬ (∀ {X : Type} [DecidableEq X] (R S : Rel X X) [IsPartialOrder X R]
      [IsPartialOrder X S], R < S →
      ∃ (p q : X), S p q ∧ ¬ R p q ∧
      IsPartialOrder X (R ⊔ fun x y ↦ if x = p ∧ y = q then true else false)) := by
  intro h
  let R : Rel (Option ℤ) (Option ℤ) := fun x y =>
    match x, y with
    | none, none => True
    | some a, some b => a ≤ b
    | _, _ => False
  let S : Rel (Option ℤ) (Option ℤ) := fun x y =>
    match x, y with
    | none, _ => True
    | some a, some b => a ≤ b
    | some _, none => False
  haveI : IsPartialOrder (Option ℤ) R :=
    { refl := fun x => by cases x <;> simp [R]
      trans := fun x y z hxy hyz => by
        cases x <;> cases y <;> cases z <;> simp [R] at hxy hyz ⊢; exact le_trans hxy hyz
      antisymm := fun x y hxy hyx => by
        cases x <;> cases y <;> simp [R] at hxy hyx ⊢; exact le_antisymm hxy hyx }
  haveI : IsPartialOrder (Option ℤ) S :=
    { refl := fun x => by cases x <;> simp [S]
      trans := fun x y z hxy hyz => by
        cases x <;> cases y <;> cases z <;> simp [S] at hxy hyz ⊢; exact le_trans hxy hyz
      antisymm := fun x y hxy hyx => by
        cases x <;> cases y <;> simp [S] at hxy hyx ⊢; exact le_antisymm hxy hyx }
  have hle : R < S := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x y hxy
      cases x <;> cases y <;> simp [R, S] at hxy ⊢; exact hxy
    · intro heq
      have hS0 : S none (some 0) := by simp [S]
      rw [← heq] at hS0
      simp [R] at hS0
  obtain ⟨p, q, hSpq, hnotR, hPO⟩ := h R S hle
  cases p with
  | some a =>
    cases q with
    | none => simp [S] at hSpq
    | some b => exact hnotR hSpq
  | none =>
    cases q with
    | none => exact hnotR (by simp [R])
    | some z =>
      let R' : Rel (Option ℤ) (Option ℤ) :=
        R ⊔ fun x y ↦ if x = none ∧ y = some z then true else false
      have h1 : R' none (some z) := Or.inr (by simp)
      have h2 : R' (some z) (some (z + 1)) := Or.inl (by simp [R])
      have h3 : R' none (some (z + 1)) := @IsTrans.trans _ R' hPO.toIsTrans _ _ _ h1 h2
      rcases h3 with h3l | h3r
      · simp [R] at h3l
      · simp at h3r

#print axioms brualdi_ch5_51_disproof
