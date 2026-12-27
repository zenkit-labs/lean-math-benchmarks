import Mathlib

/--
If $H$ is a subgroup of $G$ and if $x \in H$, prove that $$C_{H}(x)=H \cap C_{G}(x).$$
-/
theorem Subgroup.centralizer_eq_self_inf_centralizer
    {G : Type*} [Group G] (H : Subgroup G) (x : H) :
    Subgroup.map H.subtype (Subgroup.centralizer {x}) = H ⊓ Subgroup.centralizer {x.1} := by
  ext y
  constructor
  · intro hy
    rw [Subgroup.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩
    refine ⟨z.2, ?_⟩
    change H.subtype z ∈ Subgroup.centralizer {x.1}
    rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
    exact congrArg Subtype.val hz
  · intro hy
    rw [Subgroup.mem_inf] at hy
    rcases hy with ⟨hyH, hyC⟩
    rw [Subgroup.mem_map]
    refine ⟨⟨y, hyH⟩, ?_, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at hyC ⊢
    exact Subtype.ext hyC
