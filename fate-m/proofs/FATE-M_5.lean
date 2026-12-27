import Mathlib

/--
Prove that a homomorphism $\phi: G \rightarrow G^{\prime}$ is an isomorphism
(There exists a two-sided inverse map $\phi^{-1}:G'\to G$)
if and only if it is injective and surjective.
-/
theorem has_inverse_iff_isomorphism {G G' : Type*} [Group G] [Group G'] (φ : G →* G') :
    (∃ φ₁ : G' → G, Function.LeftInverse φ₁ φ ∧ Function.RightInverse φ₁ φ) ↔
    (Function.Injective φ ∧ Function.Surjective φ) := by
  constructor
  · intro h
    rcases h with ⟨ψ, hleft, hright⟩
    exact ⟨fun x y hxy => by
      calc x = ψ (φ x) := (hleft x).symm
        _ = ψ (φ y) := by rw [hxy]
        _ = y := hleft y,
      fun y => ⟨ψ y, hright y⟩⟩
  · rintro ⟨hinj, hsurj⟩
    let ψ : G' → G := fun y => Classical.choose (hsurj y)
    have hψ : ∀ y, φ (ψ y) = y := fun y => Classical.choose_spec (hsurj y)
    refine ⟨ψ, ?_, ?_⟩
    · intro x
      apply hinj
      exact hψ (φ x)
    · intro y
      exact hψ y
