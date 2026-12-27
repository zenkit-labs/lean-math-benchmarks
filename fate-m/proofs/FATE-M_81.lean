import Mathlib

/--
Prove, for all $i$, that $\alpha \in S_{n}$ moves $i$ if and only if $\alpha^{-1}$ moves $i$.
-/
theorem Equiv.Perm.fix_iff_inv_fix {u : Type*} (α : Equiv.Perm u) (i : u) :
    α i ≠ i ↔ α⁻¹ i ≠ i := by
  constructor
  · intro h h'
    have h1 : α (α⁻¹ i) = i := α.apply_symm_apply i
    have h2 : α (α⁻¹ i) = α i := congrArg α h'
    exact h (h2.symm.trans h1)
  · intro h h'
    have h1 : α.symm (α i) = i := α.symm_apply_apply i
    have h2 : α.symm (α i) = α.symm i := congrArg (fun x => α.symm x) h'
    exact h (h2.symm.trans h1)
