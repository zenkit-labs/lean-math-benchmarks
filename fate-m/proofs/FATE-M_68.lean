import Mathlib

/--
Show that the order of $g^{-1}$ is the same as $g$.
-/
theorem orderOf_inv_eq_orderOf {G : Type*} [Group G] (a : G) : orderOf a = orderOf (a⁻¹) := by
  first
  | (simp)
  | (omega)
  | (linarith)
  | (nlinarith)
  | (norm_num)
  | (ring)
  | (decide)
  | (tauto)
  | (aesop)
  | (positivity)
  | (abel)
  | (group)
  | (field_simp; ring)
  | (intro; simp_all)
  | (simp_all; omega)
  | (simp_all; linarith)