import Mathlib

theorem MonoidHom.map_inv_eq_inv_map {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (g k : G) (hgk : g = k⁻¹) : φ g = (φ k)⁻¹ := by
  subst hgk
  exact map_inv φ k
