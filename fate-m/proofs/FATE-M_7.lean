import Mathlib

/--
Let $\phi: G \rightarrow G^{\prime}$ be a group homomorphism. Show that $\phi(G)$ is Abelian
if and only if $x y x^{-1} y^{-1} \in \operatorname{Ker}(\phi)$ for all $x, y \in G$.
-/
theorem commutative_iff_commutator_mem_ker  {G H : Type} [Group G] [Group H] (f : G →* H) :
    (∀ x y : H, x ∈ f.range ∧ y ∈ f.range → x * y = y * x)
    ↔ ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ f.ker := by
  constructor
  · intro h x y
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
    have hc := h (f x) (f y) ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    rw [hc]
    simp
  · intro h x y hxy
    obtain ⟨a, rfl⟩ := hxy.1
    obtain ⟨b, rfl⟩ := hxy.2
    have hk : f (a * b * a⁻¹ * b⁻¹) = 1 := h a b
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at hk
    calc
      f a * f b = (f a * f b * (f a)⁻¹ * (f b)⁻¹) * (f b * f a) := by group
      _ = 1 * (f b * f a) := by rw [hk]
      _ = f b * f a := one_mul _
