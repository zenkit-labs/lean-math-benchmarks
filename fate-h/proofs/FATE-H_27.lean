import Mathlib

private lemma isField_subsingleton_false {R : Type*} [Semiring R] (h : IsField R)
    [Subsingleton R] : False := by
  obtain ⟨a, b, hab⟩ := h.exists_pair_ne
  exact hab (Subsingleton.elim a b)

/-- Let $F$ be a field contained in the ring of $n \times n$ matrices over $\mathbb{Q}$.
Prove that $[F:\mathbb{Q}] \leq n$. -/
theorem rank_le_of_subalgebra_matrix {n : ℕ} (F : Subalgebra ℚ (Matrix (Fin n) (Fin n) ℚ))
    (h : IsField F) : Module.rank ℚ F ≤ n := by
  by_cases hn : n = 0
  · subst hn
    haveI : Subsingleton (Matrix (Fin 0) (Fin 0) ℚ) := inferInstance
    haveI : Subsingleton F := inferInstance
    exact (isField_subsingleton_false h).elim
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let i0 : Fin n := ⟨0, hnpos⟩
    let v : Fin n → ℚ := fun _ => 1
    have hv : v ≠ 0 := by
      intro hv0
      have := congr_fun hv0 i0
      simp [v] at this
    let f : F →ₗ[ℚ] (Fin n → ℚ) :=
      { toFun := fun x => (x : Matrix (Fin n) (Fin n) ℚ).mulVec v
        map_add' := by
          intro x y
          simp [Matrix.add_mulVec]
        map_smul' := by
          intro c x
          simp [Matrix.smul_mulVec_assoc] }
    have hf : Function.Injective f := by
      intro x y hxy
      by_contra hne
      have hz : x - y ≠ 0 := sub_ne_zero.mpr hne
      obtain ⟨b, hb⟩ := h.mul_inv_cancel hz
      have hb' : b * (x - y) = 1 := by
        rw [h.mul_comm b (x - y)]
        exact hb
      have hzero : ((x - y : F) : Matrix (Fin n) (Fin n) ℚ).mulVec v = 0 := by
        have hsub : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
        exact hsub
      have hone : ((b * (x - y) : F) : Matrix (Fin n) (Fin n) ℚ).mulVec v = v := by
        rw [hb']
        simp
      have hmul : ((b * (x - y) : F) : Matrix (Fin n) (Fin n) ℚ).mulVec v = 0 := by
        calc
          ((b * (x - y) : F) : Matrix (Fin n) (Fin n) ℚ).mulVec v
              = ((b : Matrix (Fin n) (Fin n) ℚ) * ((x - y : F) : Matrix (Fin n) (Fin n) ℚ)).mulVec v := rfl
          _ = (b : Matrix (Fin n) (Fin n) ℚ).mulVec
                (((x - y : F) : Matrix (Fin n) (Fin n) ℚ).mulVec v) := by
                rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hzero]; simp
      apply hv
      rw [← hone, hmul]
    calc
      Module.rank ℚ F ≤ Module.rank ℚ (Fin n → ℚ) :=
        LinearMap.rank_le_of_injective f hf
      _ = (n : Cardinal) := rank_fin_fun (R := ℚ) n
