import Mathlib

open scoped TensorProduct

private lemma exists_fin_sum_tmul {k M N : Type*} [CommSemiring k]
    [AddCommMonoid M] [AddCommMonoid N] [Module k M] [Module k N]
    (z : M ⊗[k] N) :
    ∃ (m : ℕ) (f : Fin m → M) (g : Fin m → N), z = ∑ j : Fin m, f j ⊗ₜ[k] g j := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, (Finset.sum_empty).symm⟩
  | tmul a b =>
    refine ⟨1, fun _ => a, fun _ => b, ?_⟩
    rw [Fin.sum_univ_one]
  | add x y ihx ihy =>
    rcases ihx with ⟨m₁, f₁, g₁, rfl⟩
    rcases ihy with ⟨m₂, f₂, g₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.addCases f₁ f₂, Fin.addCases g₁ g₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [Fin.addCases_left, Fin.addCases_left]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [Fin.addCases_right, Fin.addCases_right]

private lemma not_exists_fin_rank_identity {k : Type*} [Field k] (m : ℕ)
    (a b : Fin m → ℕ → k)
    (h : ∀ r s : ℕ, ∑ j : Fin m, a j r * b j s = if r = s then 1 else 0) : False := by
  let S : (Fin (m + 1) → k) →ₗ[k] (Fin m → k) :=
    { toFun := fun v j => ∑ r : Fin (m + 1), v r * a j r.1
      map_add' := fun v₁ v₂ => by
        funext j
        change ∑ r : Fin (m + 1), (v₁ r + v₂ r) * a j r.1 =
          (∑ r : Fin (m + 1), v₁ r * a j r.1) + ∑ r : Fin (m + 1), v₂ r * a j r.1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => add_mul _ _ _
      map_smul' := fun c v => by
        funext j
        change ∑ r : Fin (m + 1), (c * v r) * a j r.1 =
          c * ∑ r : Fin (m + 1), v r * a j r.1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => mul_assoc _ _ _ }
  let T : (Fin m → k) →ₗ[k] (Fin (m + 1) → k) :=
    { toFun := fun α s => ∑ j : Fin m, α j * b j s.1
      map_add' := fun α₁ α₂ => by
        funext s
        change ∑ j : Fin m, (α₁ j + α₂ j) * b j s.1 =
          (∑ j : Fin m, α₁ j * b j s.1) + ∑ j : Fin m, α₂ j * b j s.1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => add_mul _ _ _
      map_smul' := fun c α => by
        funext s
        change ∑ j : Fin m, (c * α j) * b j s.1 =
          c * ∑ j : Fin m, α j * b j s.1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _ }
  have hTS : Function.LeftInverse T S := by
    intro v
    funext s
    change ∑ j : Fin m, (∑ r : Fin (m + 1), v r * a j r.1) * b j s.1 = v s
    calc
      ∑ j : Fin m, (∑ r : Fin (m + 1), v r * a j r.1) * b j s.1
          = ∑ j : Fin m, ∑ r : Fin (m + 1), v r * (a j r.1 * b j s.1) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => mul_assoc _ _ _
      _ = ∑ r : Fin (m + 1), ∑ j : Fin m, v r * (a j r.1 * b j s.1) := Finset.sum_comm
      _ = ∑ r : Fin (m + 1), v r * ∑ j : Fin m, a j r.1 * b j s.1 := by
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
      _ = ∑ r : Fin (m + 1), if r = s then v r else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [h r.1 s.1]
            by_cases hrs : r = s
            · rw [if_pos hrs, if_pos (congr_arg Fin.val hrs), mul_one]
            · have hne : r.1 ≠ s.1 := fun he => hrs (Fin.ext he)
              rw [if_neg hrs, if_neg hne, mul_zero]
      _ = v s := by rw [Finset.sum_ite_eq' Finset.univ s v, if_pos (Finset.mem_univ s)]
  have hle := LinearMap.finrank_le_finrank_of_injective hTS.injective
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
  exact Nat.not_succ_le_self m hle

private lemma not_isUnit_one_sub_X_tmul_X {k : Type} [Field k] (n : ℕ) (i0 : Fin n) :
    ¬ IsUnit (1 - (MvPowerSeries.X i0 : MvPowerSeries (Fin n) k) ⊗ₜ[k]
      (MvPowerSeries.X i0 : MvPowerSeries (Fin n) k)) := by
  intro h1u
  rcases isUnit_iff_exists_inv.mp h1u with ⟨w, hw⟩
  rcases exists_fin_sum_tmul w with ⟨m, f, g, hw_sum⟩
  let t : MvPowerSeries (Fin n) k := MvPowerSeries.X i0
  let c : ℕ → MvPowerSeries (Fin n) k →ₗ[k] k :=
    fun d => MvPowerSeries.coeff k (Finsupp.single i0 d)
  have hc0 : ∀ p, c 0 (t * p) = 0 := by
    intro p
    dsimp only [c, t]
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, if_neg]
    intro hle
    have h := hle i0
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same] at h
    exact Nat.not_succ_le_zero 0 h
  have hcs : ∀ d p, c (d + 1) (t * p) = c d p := by
    intro d p
    dsimp only [c, t]
    have hadd : Finsupp.single i0 1 + Finsupp.single i0 d = Finsupp.single i0 (d + 1) := by
      rw [← Finsupp.single_add, add_comm]
    rw [MvPowerSeries.X, ← hadd, MvPowerSeries.coeff_add_monomial_mul, one_mul]
  have hc1 : ∀ d, c d 1 = if d = 0 then 1 else 0 := by
    intro d
    dsimp only [c]
    rw [MvPowerSeries.coeff_one]
    simp only [Finsupp.single_eq_zero]
  let C : ℕ → ℕ → (MvPowerSeries (Fin n) k) ⊗[k] (MvPowerSeries (Fin n) k) →ₗ[k] k :=
    fun r s =>
      TensorProduct.lift
        { toFun := fun p => (c r p) • c s
          map_add' := fun p₁ p₂ => by
            ext q
            change (c r (p₁ + p₂)) * (c s q) = (c r p₁) * (c s q) + (c r p₂) * (c s q)
            rw [LinearMap.map_add, add_mul]
          map_smul' := fun a p => by
            ext q
            change (c r (a • p)) * (c s q) = a * ((c r p) * (c s q))
            rw [LinearMap.map_smul, smul_eq_mul, mul_assoc] }
  have hC_tmul : ∀ r s p q, C r s (p ⊗ₜ[k] q) = c r p * c s q := fun r s p q => by
    dsimp only [C]
    rw [TensorProduct.lift.tmul]
    rfl
  have hCw_sum : ∀ r s, C r s w = ∑ j : Fin m, c r (f j) * c s (g j) := by
    intro r s
    rw [hw_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => hC_tmul r s (f j) (g j)
  have huw_sum : (t ⊗ₜ[k] t) * w = ∑ j : Fin m, (t * f j) ⊗ₜ[k] (t * g j) := by
    rw [hw_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Algebra.TensorProduct.tmul_mul_tmul t (f j) t (g j)
  have hCuw_sum : ∀ r s, C r s ((t ⊗ₜ[k] t) * w) = ∑ j : Fin m, c r (t * f j) * c s (t * g j) := by
    intro r s
    rw [huw_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => hC_tmul r s (t * f j) (t * g j)
  have hCw_eq : ∀ r s,
      (∑ j : Fin m, c r (f j) * c s (g j)) - (∑ j : Fin m, c r (t * f j) * c s (t * g j)) =
      (if r = 0 then (1 : k) else 0) * (if s = 0 then (1 : k) else 0) := by
    intro r s
    have hsub : w - (t ⊗ₜ[k] t) * w =
        (1 : MvPowerSeries (Fin n) k) ⊗ₜ[k] (1 : MvPowerSeries (Fin n) k) := by
      calc
        w - (t ⊗ₜ[k] t) * w = (1 - t ⊗ₜ[k] t) * w := by rw [sub_mul, one_mul]
        _ = 1 := hw
        _ = (1 : MvPowerSeries (Fin n) k) ⊗ₜ[k] 1 := Algebra.TensorProduct.one_def
    have h1 := congr_arg (C r s) hsub
    rw [LinearMap.map_sub, hCw_sum, hCuw_sum, hC_tmul, hc1, hc1] at h1
    exact h1
  have hM : ∀ r s, ∑ j : Fin m, c r (f j) * c s (g j) = if r = s then 1 else 0 := by
    intro r
    induction r with
    | zero =>
      intro s
      have h := hCw_eq 0 s
      have hz : ∑ j : Fin m, c 0 (t * f j) * c s (t * g j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hc0, zero_mul]
      rw [hz, sub_zero, if_pos rfl, one_mul] at h
      rw [h]
      by_cases hs : s = 0
      · rw [if_pos hs, if_pos hs.symm]
      · rw [if_neg hs, if_neg (Ne.symm hs)]
    | succ r ih =>
      intro s
      cases s with
      | zero =>
        have h := hCw_eq (r + 1) 0
        have hz : ∑ j : Fin m, c (r + 1) (t * f j) * c 0 (t * g j) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hc0, mul_zero]
        rw [hz, sub_zero, if_neg (Nat.succ_ne_zero r), zero_mul] at h
        rw [h, if_neg (Nat.succ_ne_zero r)]
      | succ s =>
        have h := hCw_eq (r + 1) (s + 1)
        have hshift : ∑ j : Fin m, c (r + 1) (t * f j) * c (s + 1) (t * g j) =
            ∑ j : Fin m, c r (f j) * c s (g j) :=
          Finset.sum_congr rfl fun j _ => by rw [hcs, hcs]
        rw [hshift, if_neg (Nat.succ_ne_zero r), zero_mul, sub_eq_zero] at h
        rw [h, ih s]
        by_cases hrs : r = s
        · rw [if_pos hrs, if_pos (congr_arg Nat.succ hrs)]
        · rw [if_neg hrs, if_neg (fun heq => hrs (Nat.succ.inj heq))]
  exact not_exists_fin_rank_identity m (fun j r => c r (f j)) (fun j s => c s (g j)) hM

/--
Let $A$ be the ring $k[[x_1, \dots, x_n]]$, where $k$ is a field, $n \in \mathbb{N}$, $n \ne 0$.
Show that there is \textbf{no} isomorphism
\[
A \otimes_k A \cong k[[x_1, \dots, x_n, y_1, \dots, y_n]].
\]
-/
theorem isEmpty_mvPowerSeries_tensor_mvPowerSeries_algEquiv
    {k : Type} [Field k] (n : ℕ) (hn : n ≠ 0) :
    IsEmpty ((MvPowerSeries (Fin n) k) ⊗[k] (MvPowerSeries (Fin n) k) ≃ₐ[k]
    (MvPowerSeries (Fin (n + n)) k)) := by
  refine ⟨fun e => ?_⟩
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let t : MvPowerSeries (Fin n) k := MvPowerSeries.X i0
  let u : (MvPowerSeries (Fin n) k) ⊗[k] (MvPowerSeries (Fin n) k) := t ⊗ₜ[k] t
  by_cases h0 : MvPowerSeries.constantCoeff (Fin (n + n)) k (e u) = 0
  · have h1B : IsUnit (e (1 - u)) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, map_sub, map_one,
        map_sub, map_one, h0, sub_zero]
      exact one_ne_zero
    have h1u : IsUnit (1 - u) := by
      have h := h1B.map e.symm.toRingHom
      change IsUnit (e.symm (e (1 - u))) at h
      rwa [e.symm_apply_apply] at h
    exact not_isUnit_one_sub_X_tmul_X n i0 h1u
  · have huB : IsUnit (e u) :=
      MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)
    have hu : IsUnit u := by
      have h := huB.map e.symm.toRingHom
      change IsUnit (e.symm (e u)) at h
      rwa [e.symm_apply_apply] at h
    let ε : MvPowerSeries (Fin n) k →ₐ[k] k :=
      { MvPowerSeries.constantCoeff (Fin n) k with
        commutes' := fun a => by
          change MvPowerSeries.constantCoeff (Fin n) k (MvPowerSeries.C (Fin n) k a) = a
          exact MvPowerSeries.constantCoeff_C a }
    let Φ : (MvPowerSeries (Fin n) k) ⊗[k] (MvPowerSeries (Fin n) k) →ₐ[k] k :=
      Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _)
    have hΦu : Φ u = 0 := by
      change Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) (t ⊗ₜ[k] t) = 0
      rw [Algebra.TensorProduct.lift_tmul]
      have hεt : ε t = 0 := MvPowerSeries.constantCoeff_X i0
      rw [hεt, mul_zero]
    have h0unit : IsUnit (0 : k) := by
      rw [← hΦu]
      exact hu.map Φ.toRingHom
    exact not_isUnit_zero h0unit
