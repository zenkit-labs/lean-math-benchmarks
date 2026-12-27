import Mathlib

/--
If $G$ is a group and $G / Z(G)$ is cyclic, where $Z(G)$ denotes the center of $G$,
prove that $G$ is abelian; that is, $G=Z(G)$.
-/
theorem comm_of_isCyclic_center_quotient {G : Type} [Group G]
    (h : IsCyclic (G ⧸ (Subgroup.center G))) : ∀ a b : G, a * b = b * a := by
  classical
  obtain ⟨g, hg⟩ := h.exists_generator
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective g
  intro a b
  let q : G →* G ⧸ (Subgroup.center G) := QuotientGroup.mk' (Subgroup.center G)
  have hqa : q a ∈ Subgroup.zpowers g := hg (q a)
  have hqb : q b ∈ Subgroup.zpowers g := hg (q b)
  obtain ⟨n, hn⟩ := (Subgroup.mem_zpowers_iff.mp hqa)
  obtain ⟨m, hm⟩ := (Subgroup.mem_zpowers_iff.mp hqb)
  rw [← hx] at hn hm
  have hna : q (x ^ n) = q a := by simpa [map_zpow] using hn
  have hmb : q (x ^ m) = q b := by simpa [map_zpow] using hm
  let z := (x ^ n)⁻¹ * a
  let w := (x ^ m)⁻¹ * b
  have hz : z ∈ Subgroup.center G := by
    apply QuotientGroup.eq.mp
    simpa [q, z, QuotientGroup.mk'_apply] using hna
  have hw : w ∈ Subgroup.center G := by
    apply QuotientGroup.eq.mp
    simpa [q, w, QuotientGroup.mk'_apply] using hmb
  have ha : a = x ^ n * z := by simp [z]
  have hb : b = x ^ m * w := by simp [w]
  have hz' := Subgroup.mem_center_iff.mp hz
  have hw' := Subgroup.mem_center_iff.mp hw
  have hzx : z * x ^ m = x ^ m * z := (hz' (x ^ m)).symm
  have hwx : w * x ^ n = x ^ n * w := (hw' (x ^ n)).symm
  have hzw : z * w = w * z := (hz' w).symm
  rw [ha, hb]
  calc
    (x ^ n * z) * (x ^ m * w) = x ^ n * (z * x ^ m) * w := by group
    _ = x ^ n * (x ^ m * z) * w := by rw [hzx]
    _ = x ^ n * x ^ m * (z * w) := by group
    _ = x ^ n * x ^ m * (w * z) := by rw [hzw]
    _ = x ^ m * x ^ n * (w * z) := by
      rw [← zpow_add, ← zpow_add]
      congr 1
      ring
    _ = x ^ m * (x ^ n * w) * z := by group
    _ = x ^ m * (w * x ^ n) * z := by rw [hwx]
    _ = (x ^ m * w) * (x ^ n * z) := by group