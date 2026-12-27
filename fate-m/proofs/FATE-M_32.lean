import Mathlib

/--
Let $G$ be a finite group which possesses an automorphism $\sigma$ such that $\sigma(g)=g$
if and only if $g=1$. If $\sigma^{2}$ is the identity map from $G$ to $G$, prove that $G$ is
abelian (such an automorphism $\sigma$ is called fixed point free of order 2).
-/
theorem commutative_of_idempotent_mulEquiv {G : Type*} [Group G] [Finite G] (σ : MulEquiv G G)
    (h : ∀ g, σ g = g ↔ g = 1) (ids : σ ∘ σ = id) : ∀ a b : G, a * b = b * a := by
  have hσ2 : ∀ g : G, σ (σ g) = g := fun g => by
    simpa using congrFun ids g
  let f : G → G := fun g => g * (σ g)⁻¹
  have hinj : Function.Injective f := by
    intro x y hxy
    change x * (σ x)⁻¹ = y * (σ y)⁻¹ at hxy
    have hz : y⁻¹ * x = σ (y⁻¹ * x) := by
      rw [map_mul, map_inv]
      calc
        y⁻¹ * x = y⁻¹ * (x * (σ x)⁻¹ * σ x) := by group
        _ = y⁻¹ * (y * (σ y)⁻¹ * σ x) := by rw [hxy]
        _ = (σ y)⁻¹ * σ x := by group
    have hz1 : y⁻¹ * x = 1 := (h (y⁻¹ * x)).mp hz.symm
    calc
      x = y * (y⁻¹ * x) := by group
      _ = y := by rw [hz1, mul_one]
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hinj
  have hσinv : ∀ z : G, σ z = z⁻¹ := by
    intro z
    obtain ⟨g, rfl⟩ := hsurj z
    change σ (g * (σ g)⁻¹) = (g * (σ g)⁻¹)⁻¹
    rw [map_mul, map_inv, hσ2 g]
    rw [mul_inv_rev, inv_inv]
  intro a b
  have hkey : a⁻¹ * b⁻¹ = (a * b)⁻¹ := by
    rw [← hσinv (a * b), map_mul, hσinv a, hσinv b]
  rw [mul_inv_rev] at hkey
  have hinv := congrArg Inv.inv hkey
  simpa [inv_inv, mul_inv_rev] using hinv.symm
