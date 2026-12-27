import Mathlib

/--
A Noetherian topological ring in which the topology is defined by an ideal contained in the Jacobson radical is called a \textit{Zariski ring}.
Let \( A \) be a Noetherian ring, \( \mathfrak{a} \) an ideal of \( A \), and \( \widehat{A} \) the \( \mathfrak{a} \)-adic completion of $A$.
Prove that \( \widehat{A} \) is faithfully flat over \( A \) if and only if \( A \) is a Zariski ring for the \( \mathfrak{a} \)-topology.
-/
theorem adicCompletion_faithfullyFlat_iff (A : Type) [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) : Module.FaithfullyFlat A (AdicCompletion I A) ↔ I ≤ Ring.jacobson A := by
  constructor
  · intro hff
    rw [Ring.jacobson_eq_sInf_isMaximal, le_sInf_iff]
    intro m hm
    by_contra hnotle
    have hsup : m ⊔ I = ⊤ := by
      by_contra hne
      exact hnotle ((hm.eq_of_le hne le_sup_left).symm ▸ le_sup_right)
    have h1mem : (1 : A) ∈ m ⊔ I := hsup ▸ Submodule.mem_top
    obtain ⟨b, hb, a, ha, hba⟩ := Submodule.mem_sup.mp h1mem
    let u : AdicCompletion I A :=
      ⟨fun n => Submodule.Quotient.mk (∑ k ∈ Finset.range n, a ^ k), fun {m n} hmn => by
        change Submodule.Quotient.mk (p := (I ^ m • ⊤ : Submodule A A)) (∑ k ∈ Finset.range n, a ^ k) =
          Submodule.Quotient.mk (p := (I ^ m • ⊤ : Submodule A A)) (∑ k ∈ Finset.range m, a ^ k)
        rw [Submodule.Quotient.eq]
        simp only [smul_eq_mul, Ideal.mul_top]
        rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
        refine Ideal.sum_mem _ (fun k hk => ?_)
        have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
        have hpow : a ^ k = a ^ m * a ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hmk]
        rw [hpow]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ha m)⟩
    have hbu : b • u = 1 := by
      apply AdicCompletion.ext
      intro n
      have hval_u : u.val n = Submodule.Quotient.mk (∑ k ∈ Finset.range n, a ^ k) := rfl
      have hval_1 : (1 : AdicCompletion I A).val n = Submodule.Quotient.mk (1 : A) := rfl
      change b • u.val n = (1 : AdicCompletion I A).val n
      rw [hval_u, hval_1, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      simp only [smul_eq_mul, Ideal.mul_top]
      have hmul : b * (∑ k ∈ Finset.range n, a ^ k) - 1 = -(a ^ n) := by
        have hb' : b = 1 - a := eq_sub_of_add_eq hba
        rw [hb']
        have hgeom : (a - 1) * ∑ k ∈ Finset.range n, a ^ k = a ^ n - 1 := mul_geom_sum a n
        have h1 : (1 - a) * ∑ k ∈ Finset.range n, a ^ k = 1 - a ^ n := by
          calc (1 - a) * ∑ k ∈ Finset.range n, a ^ k
              = -((a - 1) * ∑ k ∈ Finset.range n, a ^ k) := by ring
            _ = -(a ^ n - 1) := by rw [hgeom]
            _ = 1 - a ^ n := by ring
        rw [h1]; ring
      rw [hmul]
      exact Submodule.neg_mem _ (Ideal.pow_mem_pow ha n)
    have htop : m • (⊤ : Submodule A (AdicCompletion I A)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x = b • (u * x) := by
        calc x = (1 : AdicCompletion I A) * x := (one_mul x).symm
          _ = (b • u) * x := by rw [hbu]
          _ = b • (u * x) := smul_mul_assoc b u x
      rw [hx]
      exact Submodule.smul_mem_smul hb trivial
    exact hff.submodule_ne_top hm htop
  · intro hI
    refine ⟨fun m hm htop => ?_⟩
    have hIm : I ≤ m := by
      rw [Ring.jacobson_eq_sInf_isMaximal, le_sInf_iff] at hI
      exact hI m hm
    let φ : AdicCompletion I A →+* A ⧸ m :=
      (Ideal.Quotient.factor (show I ^ 1 ≤ m by simpa using hIm)).comp
        (AdicCompletion.evalₐ I 1).toRingHom
    have hφ_smul : ∀ (r : A) (x : AdicCompletion I A), φ (r • x) = Ideal.Quotient.mk m r * φ x := by
      intro r x
      have h1 : r • x = algebraMap A (AdicCompletion I A) r * x := Algebra.smul_def r x
      rw [h1, map_mul]
      congr 1
    have hkill : ∀ x ∈ m • (⊤ : Submodule A (AdicCompletion I A)), φ x = 0 := by
      intro x hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr y _
        rw [hφ_smul, (Ideal.Quotient.eq_zero_iff_mem).mpr hr, zero_mul]
      · intro x₁ x₂ h₁ h₂
        rw [map_add, h₁, h₂, add_zero]
    have h1mem_smul : (1 : AdicCompletion I A) ∈ m • (⊤ : Submodule A (AdicCompletion I A)) := by
      rw [htop]
      trivial
    have h1zero : φ 1 = 0 := hkill 1 h1mem_smul
    rw [map_one] at h1zero
    have h1mem : (1 : A) ∈ m := (Ideal.Quotient.eq_zero_iff_mem).mp h1zero
    exact hm.ne_top (Ideal.eq_top_iff_one m |>.mpr h1mem)
