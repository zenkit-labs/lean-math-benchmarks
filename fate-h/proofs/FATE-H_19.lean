import Mathlib

/-- Prove that any finite group is isomorphic to a subgroup of $A_n$ for some $n$. -/
theorem exists_subgroup_alternatingGroup_mulEquiv {G : Type} [Group G] [Finite G] :
    ∃ (n : ℕ) (H : Subgroup (alternatingGroup (Fin n))), Nonempty (G ≃* H) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let n : ℕ := Fintype.card (G ⊕ G)
  let e : G ⊕ G ≃ Fin n := Fintype.equivFin (G ⊕ G)
  let diag : Equiv.Perm G →* Equiv.Perm (G ⊕ G) :=
    (Equiv.Perm.sumCongrHom G G).comp (MonoidHom.prod (MonoidHom.id _) (MonoidHom.id _))
  let conjHom : Equiv.Perm (G ⊕ G) →* Equiv.Perm (Fin n) :=
    { toFun := e.permCongr
      map_one' := by ext x; simp [Equiv.permCongr_apply]
      map_mul' := fun σ τ => by ext x; simp [Equiv.permCongr_apply] }
  let φ : G →* Equiv.Perm (Fin n) :=
    conjHom.comp (diag.comp (MulAction.toPermHom G G))
  have hmem : ∀ g : G, φ g ∈ alternatingGroup (Fin n) := by
    intro g
    rw [Equiv.Perm.mem_alternatingGroup]
    change Equiv.Perm.sign (e.permCongr (Equiv.Perm.sumCongr (MulAction.toPerm g) (MulAction.toPerm g))) = 1
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    exact Int.units_mul_self _
  let ψ : G →* alternatingGroup (Fin n) :=
    φ.codRestrict (alternatingGroup (Fin n)) hmem
  have hψ_inj : Function.Injective ψ := by
    intro g₁ g₂ h
    have hφ : φ g₁ = φ g₂ := congrArg Subtype.val h
    have hdiag : diag (MulAction.toPermHom G G g₁) = diag (MulAction.toPermHom G G g₂) :=
      (Equiv.permCongr e).injective hφ
    have hpair : (MulAction.toPermHom G G g₁, MulAction.toPermHom G G g₁) =
        (MulAction.toPermHom G G g₂, MulAction.toPermHom G G g₂) :=
      Equiv.Perm.sumCongrHom_injective hdiag
    have hperm : MulAction.toPermHom G G g₁ = MulAction.toPermHom G G g₂ :=
      congrArg Prod.fst hpair
    have h1 := congrArg (fun σ : Equiv.Perm G => σ 1) hperm
    simpa [MulAction.toPermHom] using h1
  exact ⟨n, ψ.range, ⟨MulEquiv.ofBijective (ψ.rangeRestrict) ⟨
    fun a b h => hψ_inj (congrArg Subtype.val h),
    ψ.rangeRestrict_surjective⟩⟩⟩
