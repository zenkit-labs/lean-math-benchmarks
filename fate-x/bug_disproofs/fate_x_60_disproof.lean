import Mathlib

/--
For a Noetherian domain \( R \), we say that an ideal \( I \subset R \) is invertible if
it is it not the zero ideal and there exists an ideal \( N \) such that \( N \cdot I \) is principal
and \( N \) is not the zero ideal.
-/
def Ideal.Invertible {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) : Prop :=
    I ≠ ⊥ ∧ ∃ (N : Ideal R), (N * I).IsPrincipal ∧ N ≠ ⊥

/--
Counterexample to `FATE-X_60` (`invertible_iff_codimension_one`):
Taking `R = ℚ` and `I = ⊥` (the zero ideal), `R` is a Noetherian domain whose localization at
every maximal ideal is a field (hence a UFD). However, `I.Invertible` is `False` (as `I = ⊥`),
whereas `associatedPrimes ℚ (⊥ : Ideal ℚ)` is empty (the module `⊥` is subsingleton), so the RHS
`∀ p : associatedPrimes ℚ (⊥ : Ideal ℚ), ringKrullDim (ℚ ⧸ p.1) = 1` holds vacuously.

Note: Even for the nonzero invertible ideal `I = ⊤` over `R = ℚ`, the statement also fails because
`associatedPrimes ℚ (⊤ : Ideal ℚ)` contains `⊥` and `ringKrullDim (ℚ ⧸ ⊥) = 0 ≠ 1`.
-/
theorem fate_x_60_is_false :
    ¬ (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
        (_h_ufd : ∀ (p : Ideal R), (h : p.IsMaximal) → UniqueFactorizationMonoid (Localization.AtPrime p))
        (I : Ideal R),
        I.Invertible ↔ ∀ (p : associatedPrimes R I), ringKrullDim (R ⧸ p.1) = 1) := by
  intro h
  have h_ufd : ∀ (p : Ideal ℚ), (hp : p.IsMaximal) → UniqueFactorizationMonoid (Localization.AtPrime p) := by
    intro p hp
    have hp_bot : p = ⊥ := (Ideal.eq_bot_or_top p).resolve_right hp.ne_top
    have hunit : p.primeCompl ≤ IsUnit.submonoid ℚ := by
      intro y hy
      change IsUnit y
      apply isUnit_iff_ne_zero.mpr
      intro h0
      apply hy
      rw [hp_bot, h0]
      exact Submodule.zero_mem _
    let e : ℚ ≃+* Localization.AtPrime p :=
      (IsLocalization.atUnits ℚ p.primeCompl (S := Localization.AtPrime p) hunit).toRingEquiv
    have hfield : IsField (Localization.AtPrime p) :=
      e.symm.toMulEquiv.isField _ (Field.toIsField ℚ)
    letI : Field (Localization.AtPrime p) := hfield.toField
    infer_instance
  have h_iff := h ℚ h_ufd (⊥ : Ideal ℚ)
  have h_rhs : ∀ (p : associatedPrimes ℚ (⊥ : Ideal ℚ)), ringKrullDim (ℚ ⧸ p.1) = 1 := by
    rintro ⟨p, hp⟩
    exact absurd hp (not_isAssociatedPrime_of_subsingleton)
  have h_inv : (⊥ : Ideal ℚ).Invertible := h_iff.mpr h_rhs
  exact h_inv.1 rfl

#print axioms fate_x_60_is_false
