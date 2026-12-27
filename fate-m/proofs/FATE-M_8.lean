import Mathlib

/--
Let $G$ be a group, for $g\in G$, we set $f_g(x):=gxg^{-1}$ to be an isomorphism in
$\operatorname{Aut}(G)$, prove that the kernel of the homomorphism map
$\phi:G\to\operatorname{Aut}(G),\ g\mapsto f_g$ is the center of $G$, that is
$\operatorname{Ker}\phi=Z(G)$.
-/
theorem conj_ker_eq_center (G : Type*) [Group G] :
    MonoidHom.ker (@MulAut.conj G _) = Subgroup.center G := by
  ext g
  constructor
  · intro h
    rw [MonoidHom.mem_ker] at h
    rw [Subgroup.mem_center_iff]
    intro x
    have hx : (MulAut.conj g) x = (1 : MulAut G) x := by
      exact congr_arg (fun f : MulAut G => f x) h
    rw [MulAut.conj_apply] at hx
    have hx' : g * x * g⁻¹ = x := by simpa using hx
    have hgx : g * x = x * g := by
      calc
        g * x = (g * x * g⁻¹) * g := by group
        _ = x * g := by rw [hx']
    exact hgx.symm
  · intro h
    rw [MonoidHom.mem_ker]
    ext x
    rw [MulAut.conj_apply]
    rw [Subgroup.mem_center_iff] at h
    have hx : g * x = x * g := (h x).symm
    calc
      g * x * g⁻¹ = (x * g) * g⁻¹ := by rw [hx]
      _ = x := by group