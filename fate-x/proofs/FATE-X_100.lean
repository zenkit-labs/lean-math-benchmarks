import Mathlib

open Module

section BassHelpers

private lemma finite_of_retract_tail_in_maximal {A M : Type} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [AddCommGroup M] [Module A M]
    (ιA : M →ₗ[A] (ℕ →₀ A)) (πA : (ℕ →₀ A) →ₗ[A] M) (hπAιA : ∀ y : M, πA (ιA y) = y)
    (N : ℕ) (hιA_tail : ∀ (y : M) (n : ℕ), N ≤ n → ιA y n ∈ IsLocalRing.maximalIdeal A) :
    Module.Finite A M := by
  classical
  let mA := IsLocalRing.maximalIdeal A
  let k := IsLocalRing.ResidueField A
  -- Project first N coordinates modulo mA into Fin N → k
  let q : M →ₗ[A] (Fin N → k) :=
    { toFun := fun y i => IsLocalRing.residue A (ιA y i.1)
      map_add' := fun y₁ y₂ => by
        ext i
        simp only [map_add, Finsupp.add_apply, Pi.add_apply]
      map_smul' := fun a y => by
        ext i
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
          map_mul]
        exact (Algebra.smul_def a (IsLocalRing.residue A (ιA y i.1))).symm }
  let W : Submodule k (Fin N → k) :=
    { carrier := Set.range q
      add_mem' := by
        rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
        exact ⟨y₁ + y₂, map_add q y₁ y₂⟩
      zero_mem' := ⟨0, map_zero q⟩
      smul_mem' := by
        rintro c _ ⟨y, rfl⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        refine ⟨a • y, ?_⟩
        ext i
        simp only [q, LinearMap.coe_mk, AddHom.coe_mk, map_smul, Finsupp.smul_apply, smul_eq_mul,
          map_mul, Pi.smul_apply]
        rfl }
  let d := Module.finrank k W
  let b : Basis (Fin d) k W := Module.finBasis k W
  have hz : ∀ j : Fin d, ∃ z : M, q z = (b j : Fin N → k) := fun j => (b j).2
  choose z hz_eq using hz
  let eW : W →ₗ[k] (Fin d → k) := b.equivFun.toLinearMap
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  let L : (Fin N → k) →ₗ[k] (Fin d → k) := eW.comp (Submodule.linearProjOfIsCompl W W' hW')
  have hL : ∀ w : W, L (w : Fin N → k) = eW w := fun w => by
    simp only [L, LinearMap.comp_apply, Submodule.linearProjOfIsCompl_apply_left]
  let c : Fin d → Fin N → k := fun j i => L (Pi.single i 1) j
  have hC : ∀ j i, ∃ a : A, IsLocalRing.residue A a = c j i :=
    fun j i => Ideal.Quotient.mk_surjective (c j i)
  choose C hC_eq using hC
  have hL_apply : ∀ (v : Fin N → k) (j : Fin d), L v j = ∑ i : Fin N, c j i * v i := by
    intro v j
    have hv : v = ∑ i : Fin N, v i • (Pi.single i (1 : k) : Fin N → k) := by
      ext i₀
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    calc L v j
        = L (∑ i : Fin N, v i • (Pi.single i (1 : k) : Fin N → k)) j := by rw [← hv]
      _ = (∑ i : Fin N, v i • L (Pi.single i (1 : k) : Fin N → k)) j := by
            rw [map_sum]
            exact congrFun (Finset.sum_congr rfl fun i _ => map_smul L (v i) _) j
      _ = ∑ i : Fin N, v i * L (Pi.single i (1 : k) : Fin N → k) j := by
            rw [Finset.sum_apply]
            exact Finset.sum_congr rfl fun i _ => rfl
      _ = ∑ i : Fin N, c j i * v i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  let r : M →ₗ[A] (Fin d → A) :=
    { toFun := fun y j => ∑ i : Fin N, C j i * ιA y i.1
      map_add' := fun y₁ y₂ => by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a y => by
        ext j
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum,
          RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  let u : (Fin d → A) →ₗ[A] M :=
    { toFun := fun v => ∑ j : Fin d, v j • z j
      map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [Finset.smul_sum, mul_smul] }
  let T : Matrix (Fin d) (Fin d) A := fun j' j => r (z j) j'
  have hT_res : T.map (IsLocalRing.residue A) = 1 := by
    ext j' j
    simp only [Matrix.map_apply, T, r, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, hC_eq]
    have h1 : ∑ i : Fin N, c j' i * IsLocalRing.residue A (ιA (z j) i.1) = L (q (z j)) j' :=
      (hL_apply (q (z j)) j').symm
    rw [h1, hz_eq j]
    have h2 : L (b j : Fin N → k) = eW (b j) := hL (b j)
    rw [h2]
    change b.equivFun (b j) j' = (1 : Matrix (Fin d) (Fin d) k) j' j
    rw [b.equivFun_self]
    simp [Matrix.one_apply, eq_comm]
  have hdet_unit : IsUnit T.det := by
    rw [← IsLocalRing.not_mem_maximalIdeal]
    intro hmem
    have hres0 : IsLocalRing.residue A T.det = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    have hres1 : IsLocalRing.residue A T.det = 1 := by
      calc IsLocalRing.residue A T.det
          = (T.map (IsLocalRing.residue A)).det := RingHom.map_det (IsLocalRing.residue A) T
        _ = (1 : Matrix (Fin d) (Fin d) k).det := by rw [hT_res]
        _ = 1 := Matrix.det_one
    exact zero_ne_one (hres0.symm.trans hres1)
  let Tinv : Matrix (Fin d) (Fin d) A := T⁻¹
  have hTTinv : T * Tinv = 1 := Matrix.mul_nonsing_inv T hdet_unit
  have hru : ∀ v : Fin d → A, r (u v) = T.mulVec v := by
    intro v
    ext j'
    simp only [u, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, T]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  let K : Submodule A M := LinearMap.ker r
  let projK : M →ₗ[A] M :=
    LinearMap.id - u.comp ((Matrix.toLin' Tinv).comp r)
  have hprojK_mem : ∀ y : M, projK y ∈ K := by
    intro y
    change r (y - u (Tinv.mulVec (r y))) = 0
    rw [map_sub, hru, Matrix.mulVec_mulVec, hTTinv, Matrix.one_mulVec, sub_self]
  have hprojK_eq : ∀ y ∈ K, projK y = y := by
    intro y hy
    change y - u (Tinv.mulVec (r y)) = y
    rw [LinearMap.mem_ker.mp hy, Matrix.mulVec_zero, map_zero, sub_zero]
  have hK_le : K ≤ mA • K := by
    intro y hy
    have hqy : q y = 0 := by
      have hW : q y ∈ W := ⟨y, rfl⟩
      have hLy : L (q y) = 0 := by
        ext j
        rw [hL_apply]
        have hr0 : r y j = 0 := congr_fun (LinearMap.mem_ker.mp hy) j
        have hres : IsLocalRing.residue A (r y j) = 0 := by rw [hr0, map_zero]
        simpa [r, map_sum, map_mul, hC_eq] using hres
      have heW : eW ⟨q y, hW⟩ = 0 := by
        rw [← hL ⟨q y, hW⟩]
        exact hLy
      have h0 : (⟨q y, hW⟩ : W) = 0 := b.equivFun.injective (by simpa [eW] using heW)
      exact congr_arg Subtype.val h0
    have hιA_all : ∀ n : ℕ, ιA y n ∈ mA := by
      intro n
      by_cases hn : n < N
      · have h0 : IsLocalRing.residue A (ιA y n) = 0 := congr_fun hqy ⟨n, hn⟩
        exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
      · exact hιA_tail y n (Nat.le_of_not_lt hn)
    have hy_sum : y = ∑ n ∈ (ιA y).support, (ιA y n) • πA (Finsupp.single n 1) := by
      calc y = πA (ιA y) := (hπAιA y).symm
        _ = πA (∑ n ∈ (ιA y).support, (ιA y n) • Finsupp.single n 1) := by
              congr 1
              conv_lhs => rw [← Finsupp.sum_single (ιA y)]
              simp [Finsupp.sum, Finsupp.smul_single]
        _ = ∑ n ∈ (ιA y).support, (ιA y n) • πA (Finsupp.single n 1) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun n _ => map_smul πA _ _
    have hy_proj : y = ∑ n ∈ (ιA y).support, (ιA y n) • projK (πA (Finsupp.single n 1)) := by
      calc y = projK y := (hprojK_eq y hy).symm
        _ = projK (∑ n ∈ (ιA y).support, (ιA y n) • πA (Finsupp.single n 1)) := by rw [← hy_sum]
        _ = ∑ n ∈ (ιA y).support, (ιA y n) • projK (πA (Finsupp.single n 1)) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun n _ => map_smul projK _ _
    rw [hy_proj]
    refine Submodule.sum_mem _ fun n _ => ?_
    exact Submodule.smul_mem_smul (hιA_all n) (hprojK_mem _)
  have hK_pow : ∀ n : ℕ, K ≤ mA ^ n • K := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc K ≤ mA • K := hK_le
        _ ≤ mA • (mA ^ n • K) := Submodule.smul_mono le_rfl ih
        _ = (mA * mA ^ n) • K := (Submodule.mul_smul _ _ _).symm
        _ = mA ^ (n + 1) • K := by rw [pow_succ']
  have hK_bot : K = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hι0 : ιA y = 0 := by
      ext n
      have hmem_pow : ∀ t : ℕ, ιA y n ∈ mA ^ t := by
        intro t
        have hy_t : y ∈ mA ^ t • (⊤ : Submodule A M) :=
          Submodule.smul_mono le_rfl le_top (hK_pow t hy)
        let coord : M →ₗ[A] A := (Finsupp.lapply n).comp ιA
        have hmap : coord y ∈ Submodule.map coord (mA ^ t • (⊤ : Submodule A M)) :=
          Submodule.mem_map_of_mem hy_t
        rw [Submodule.map_smul''] at hmap
        have hle : mA ^ t • Submodule.map coord ⊤ ≤ mA ^ t • (⊤ : Submodule A A) :=
          Submodule.smul_mono le_rfl le_top
        simpa [coord, Ideal.smul_top_eq_map] using hle hmap
      have hhaus : IsHausdorff mA A :=
        IsHausdorff.of_isLocalRing (R := A) (M := A) (I := mA)
          (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      have hinf : (⨅ t : ℕ, mA ^ t • (⊤ : Submodule A A)) = ⊥ := hhaus.iInf_pow_smul
      have hmem_inf : ιA y n ∈ (⨅ t : ℕ, mA ^ t • (⊤ : Submodule A A)) := by
        rw [Submodule.mem_iInf]
        intro t
        simpa [Ideal.smul_top_eq_map] using hmem_pow t
      rw [hinf] at hmem_inf
      exact (Submodule.mem_bot A).mp hmem_inf
    calc y = πA (ιA y) := (hπAιA y).symm
      _ = πA 0 := by rw [hι0]
      _ = 0 := map_zero πA
  have hu_surj : Function.Surjective u := by
    intro y
    refine ⟨Tinv.mulVec (r y), ?_⟩
    have hdiff : y - u (Tinv.mulVec (r y)) ∈ K := hprojK_mem y
    rw [hK_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
    exact hdiff.symm
  exact Module.Finite.of_surjective u hu_surj

private lemma exists_coord_not_mem_prime {R P : Type} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup P] [Module R P]
    (ι : P →ₗ[R] (ℕ →₀ R)) (π : (ℕ →₀ R) →ₗ[R] P) (hπι : π.comp ι = LinearMap.id)
    (hm : ∀ m : Ideal R, (_ : m.IsMaximal) →
      ¬ Module.Finite (Localization.AtPrime m) (LocalizedModule.AtPrime m P))
    (N : ℕ) (p : Ideal R) [hp : p.IsPrime] :
    ∃ x : P, ∃ k ≥ N, ι x k ∉ p := by
  classical
  obtain ⟨m, hm_max, hp_le⟩ := Ideal.exists_le_maximal p hp.ne_top
  by_contra h_all
  push_neg at h_all
  have h_in_m : ∀ x : P, ∀ k ≥ N, ι x k ∈ m := fun x k hk => hp_le (h_all x k hk)
  apply hm m hm_max
  let A := Localization.AtPrime m
  let M := LocalizedModule.AtPrime m P
  let mA := IsLocalRing.maximalIdeal A
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing m.primeCompl A inferInstance
  -- Lift ι to ιA : M →ₗ[A] (ℕ →₀ A)
  let ι₀ : P →ₗ[R] (ℕ →₀ A) := (Finsupp.mapRange.linearMap (Algebra.linearMap R A)).comp ι
  have hunit : ∀ s : m.primeCompl, IsUnit ((algebraMap R (Module.End R (ℕ →₀ A))) s) := by
    intro s
    have hs : IsUnit (algebraMap R A s) := IsLocalization.map_units A s
    obtain ⟨u, hu⟩ := hs
    refine ⟨⟨(u : A) • LinearMap.id, (↑u⁻¹ : A) • LinearMap.id, ?_, ?_⟩, ?_⟩
    · refine LinearMap.ext fun f => Finsupp.ext fun n => ?_
      change (u : A) * ((↑u⁻¹ : A) * f n) = f n
      rw [← mul_assoc, Units.mul_inv, one_mul]
    · refine LinearMap.ext fun f => Finsupp.ext fun n => ?_
      change (↑u⁻¹ : A) * ((u : A) * f n) = f n
      rw [← mul_assoc, Units.inv_mul, one_mul]
    · refine LinearMap.ext fun f => Finsupp.ext fun n => ?_
      simp only [Units.val_mk, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_apply,
        Module.algebraMap_end_apply, Algebra.smul_def, Algebra.id.map_eq_id, RingHom.id_apply,
        smul_eq_mul, hu]
  let ιA_R : M →ₗ[R] (ℕ →₀ A) :=
    IsLocalizedModule.lift m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl P) ι₀ hunit
  have hιA_mk : ∀ (x : P) (s : m.primeCompl),
      ιA_R (LocalizedModule.mk x s) =
        (↑(IsLocalization.map_units A s).unit⁻¹ : A) •
          Finsupp.mapRange (algebraMap R A) (map_zero _) (ι x) := by
    intro x s
    have h1 : (s : R) • LocalizedModule.mk x s = LocalizedModule.mk x (1 : m.primeCompl) := by
      rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      exact ⟨1, by simp; rfl⟩
    have h2 : (s : R) • ιA_R (LocalizedModule.mk x s) = ι₀ x := by
      rw [← map_smul, h1]
      exact IsLocalizedModule.lift_apply m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl P) ι₀ hunit x
    have h3 : (algebraMap R A s) • ιA_R (LocalizedModule.mk x s) = ι₀ x := by
      rwa [algebraMap_smul]
    have hinv : (↑(IsLocalization.map_units A s).unit⁻¹ : A) * algebraMap R A s = 1 := by
      have hu := (IsLocalization.map_units A s).unit_spec
      calc (↑(IsLocalization.map_units A s).unit⁻¹ : A) * algebraMap R A s
          = (↑(IsLocalization.map_units A s).unit⁻¹ : A) * (IsLocalization.map_units A s).unit := by rw [hu]
        _ = 1 := Units.inv_mul _
    calc ιA_R (LocalizedModule.mk x s)
        = ((↑(IsLocalization.map_units A s).unit⁻¹ : A) * algebraMap R A s) •
            ιA_R (LocalizedModule.mk x s) := by rw [hinv, one_smul]
      _ = (↑(IsLocalization.map_units A s).unit⁻¹ : A) •
            ((algebraMap R A s) • ιA_R (LocalizedModule.mk x s)) := by rw [mul_smul]
      _ = (↑(IsLocalization.map_units A s).unit⁻¹ : A) • ι₀ x := by rw [h3]
      _ = _ := rfl
  let ιA : M →ₗ[A] (ℕ →₀ A) :=
    { toFun := ιA_R
      map_add' := ιA_R.map_add
      map_smul' := fun a y => by
        induction a using Localization.induction_on with
        | H rs =>
          rcases rs with ⟨r, s⟩
          have hs : IsUnit (algebraMap R A s) := IsLocalization.map_units A s
          have hmul : algebraMap R A s * Localization.mk r s = algebraMap R A r := by
            rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
              Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp [mul_comm]⟩
          have hsmul_eq : (algebraMap R A s) • ιA_R (Localization.mk r s • y) =
              (algebraMap R A s) • (Localization.mk r s • ιA_R y) := by
            have h1 : algebraMap R A s • ιA_R (Localization.mk r s • y) =
                ιA_R (algebraMap R A s • (Localization.mk r s • y)) := by
              rw [IsScalarTower.algebraMap_smul A (s : R) (ιA_R _),
                IsScalarTower.algebraMap_smul A (s : R) (Localization.mk r s • y),
                ← map_smul]
            have h2 : ιA_R (algebraMap R A r • y) = algebraMap R A r • ιA_R y := by
              rw [IsScalarTower.algebraMap_smul A r y,
                IsScalarTower.algebraMap_smul A r (ιA_R y),
                map_smul]
            rw [h1, ← mul_smul, hmul, h2, ← mul_smul, hmul]
          have hinv : (↑hs.unit⁻¹ : A) * algebraMap R A s = 1 := by
            calc (↑hs.unit⁻¹ : A) * algebraMap R A s
                = (↑hs.unit⁻¹ : A) * hs.unit := by rw [hs.unit_spec]
              _ = 1 := Units.inv_mul _
          calc ιA_R (Localization.mk r s • y)
              = ((↑hs.unit⁻¹ : A) * algebraMap R A s) • ιA_R (Localization.mk r s • y) := by
                  rw [hinv, one_smul]
            _ = (↑hs.unit⁻¹ : A) • ((algebraMap R A s) • ιA_R (Localization.mk r s • y)) := by
                  rw [mul_smul]
            _ = (↑hs.unit⁻¹ : A) • ((algebraMap R A s) • (Localization.mk r s • ιA_R y)) := by
                  rw [hsmul_eq]
            _ = ((↑hs.unit⁻¹ : A) * algebraMap R A s) • (Localization.mk r s • ιA_R y) := by
                  rw [← mul_smul]
            _ = Localization.mk r s • ιA_R y := by
                  rw [hinv, one_smul] }
  let πA : (ℕ →₀ A) →ₗ[A] M :=
    Finsupp.linearCombination A (fun n => LocalizedModule.mk (π (Finsupp.single n 1)) 1)
  have hπAιA : ∀ y : M, πA (ιA y) = y := by
    intro y
    induction y using LocalizedModule.induction_on with
    | h x s =>
      have hmk : LocalizedModule.mk x s =
          (↑(IsLocalization.map_units A s).unit⁻¹ : A) • LocalizedModule.mk x 1 := by
        have hs : IsUnit (algebraMap R A s) := IsLocalization.map_units A s
        have hinv : (↑hs.unit⁻¹ : A) * algebraMap R A s = 1 := by
          calc (↑hs.unit⁻¹ : A) * algebraMap R A s
              = (↑hs.unit⁻¹ : A) * hs.unit := by rw [hs.unit_spec]
            _ = 1 := Units.inv_mul _
        have h1 : (algebraMap R A s) • LocalizedModule.mk x s = LocalizedModule.mk x 1 := by
          rw [algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
          exact ⟨1, by simp; rfl⟩
        calc LocalizedModule.mk x s
            = ((↑hs.unit⁻¹ : A) * algebraMap R A s) • LocalizedModule.mk x s := by
                rw [hinv, one_smul]
          _ = (↑hs.unit⁻¹ : A) • ((algebraMap R A s) • LocalizedModule.mk x s) := by rw [mul_smul]
          _ = (↑hs.unit⁻¹ : A) • LocalizedModule.mk x 1 := by rw [h1]
      rw [hmk, map_smul, map_smul]
      congr 1
      have hι1 : ιA (LocalizedModule.mk x 1) = Finsupp.mapRange (algebraMap R A) (map_zero _) (ι x) := by
        change ιA_R (LocalizedModule.mk x 1) = _
        rw [hιA_mk]
        have hu : ((IsLocalization.map_units A (1 : m.primeCompl)).unit : A) = 1 := by
          have h0 := (IsLocalization.map_units A (1 : m.primeCompl)).unit_spec
          exact h0.trans (by simp)
        have hu1 : (IsLocalization.map_units A (1 : m.primeCompl)).unit = 1 := Units.ext hu
        rw [hu1, inv_one, Units.val_one, one_smul]
      rw [hι1]
      change Finsupp.linearCombination A (fun n => LocalizedModule.mk (π (Finsupp.single n 1)) 1)
        (Finsupp.mapRange (algebraMap R A) (map_zero _) (ι x)) = LocalizedModule.mk x 1
      rw [Finsupp.linearCombination_apply]
      have hsum : (Finsupp.mapRange (algebraMap R A) (map_zero _) (ι x)).sum
          (fun n a => a • LocalizedModule.mk (π (Finsupp.single n 1)) (1 : m.primeCompl)) =
          (ι x).sum (fun n (r : R) => LocalizedModule.mk (r • π (Finsupp.single n 1)) (1 : m.primeCompl)) := by
        refine (Finsupp.sum_of_support_subset _ Finsupp.support_mapRange
          (fun n (a : A) => a • LocalizedModule.mk (π (Finsupp.single n 1)) (1 : m.primeCompl))
          (fun n _ => zero_smul A _)).trans ?_
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finsupp.mapRange_apply, algebraMap_smul, LocalizedModule.smul'_mk]
      rw [hsum]
      have hmk_sum : ∀ (s : Finset ℕ) (f : ℕ → P),
          ∑ n ∈ s, LocalizedModule.mk (f n) (1 : m.primeCompl) =
          LocalizedModule.mk (∑ n ∈ s, f n) (1 : m.primeCompl) := fun s f =>
        (map_sum (LocalizedModule.mkLinearMap m.primeCompl P) f s).symm
      rw [Finsupp.sum, hmk_sum]
      congr 1
      calc ∑ n ∈ (ι x).support, ι x n • π (Finsupp.single n 1)
          = ∑ n ∈ (ι x).support, π (ι x n • Finsupp.single n 1) := by
              refine Finset.sum_congr rfl fun n _ => (map_smul π _ _).symm
        _ = π (∑ n ∈ (ι x).support, ι x n • Finsupp.single n 1) := (map_sum π _ _).symm
        _ = π (ι x) := by
              congr 1
              conv_rhs => rw [← Finsupp.sum_single (ι x)]
              simp [Finsupp.sum, Finsupp.smul_single]
        _ = x := LinearMap.congr_fun hπι x
  have hιA_tail : ∀ (y : M) (n : ℕ), N ≤ n → ιA y n ∈ mA := by
    intro y n hn
    induction y using LocalizedModule.induction_on with
    | h x s =>
      change ιA_R (LocalizedModule.mk x s) n ∈ mA
      rw [hιA_mk, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      refine mA.mul_mem_left _ ?_
      have hcomap : mA.comap (algebraMap R A) = m :=
        IsLocalization.AtPrime.comap_maximalIdeal A m
      rw [← Ideal.mem_comap, hcomap]
      exact h_in_m x n hn
  exact finite_of_retract_tail_in_maximal ιA πA hπAιA N hιA_tail

private lemma exists_coordIdeal_sup_eq_top {R P : Type} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup P] [Module R P]
    (ι : P →ₗ[R] (ℕ →₀ R)) (π : (ℕ →₀ R) →ₗ[R] P) (hπι : π.comp ι = LinearMap.id)
    (hm : ∀ m : Ideal R, (_ : m.IsMaximal) →
      ¬ Module.Finite (Localization.AtPrime m) (LocalizedModule.AtPrime m P)) :
    ∀ (I : Ideal R) (N : ℕ), ∃ x : P, Ideal.span {r : R | ∃ k ≥ N, ι x k = r} ⊔ I = ⊤ := by
  classical
  let O : ℕ → P → Ideal R := fun N x => Ideal.span {r : R | ∃ k ≥ N, ι x k = r}
  have hwf : WellFounded (fun J I : Ideal R => I < J) := wellFounded_gt
  intro I
  induction I using hwf.induction with
  | h I ih =>
    intro N
    by_cases hI : I = ⊤
    · exact ⟨0, by rw [hI, sup_top_eq]⟩
    have hfin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
    let S : Finset (Ideal R) := hfin.toFinset
    have h_avoid : ∀ T : Finset (Ideal R), (∀ q ∈ T, q ∈ I.minimalPrimes) →
        ∃ x : P, ∀ q ∈ T, ¬ (O N x ≤ q) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨0, fun _ h => absurd h (Finset.not_mem_empty _)⟩
      | insert p T hpT ihT =>
        intro hT
        have hp_min : p ∈ I.minimalPrimes := hT p (Finset.mem_insert_self p T)
        have hp_prime : p.IsPrime := hp_min.1.1
        obtain ⟨x, hx⟩ := ihT (fun q hq => hT q (Finset.mem_insert_of_mem hq))
        by_cases hxp : ¬ (O N x ≤ p)
        · refine ⟨x, fun q hq => ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hqT
          · exact hxp
          · exact hx q hqT
        · push_neg at hxp
          have hq_not_le : ∀ q ∈ T, ∃ a : R, a ∈ q ∧ a ∉ p := by
            intro q hqT
            have hq_min : q ∈ I.minimalPrimes := hT q (Finset.mem_insert_of_mem hqT)
            have hne : q ≠ p := fun h => hpT (h ▸ hqT)
            have hnotle : ¬ (q ≤ p) := fun hle => hne (le_antisymm hle (hp_min.2 hq_min.1 hle))
            exact SetLike.not_le_iff_exists.mp hnotle
          choose f hf_mem hf_not using fun q : T => hq_not_le q.1 q.2
          let a : R := ∏ q ∈ T.attach, f q
          have ha_mem : ∀ q ∈ T, a ∈ q := by
            intro q hqT
            have hmem : (⟨q, hqT⟩ : T) ∈ T.attach := Finset.mem_attach T ⟨q, hqT⟩
            show (∏ q' ∈ T.attach, f q') ∈ q
            rw [← Finset.mul_prod_erase T.attach f hmem]
            exact Ideal.mul_mem_right _ _ (hf_mem ⟨q, hqT⟩)
          have ha_not : a ∉ p := by
            intro hmem
            have : ∃ q ∈ T.attach, f q ∈ p := (hp_prime.prod_mem_iff).mp hmem
            rcases this with ⟨q, _, hfq⟩
            exact hf_not q hfq
          haveI : p.IsPrime := hp_prime
          obtain ⟨y, k, hk, hyk⟩ := exists_coord_not_mem_prime ι π hπι hm N p
          refine ⟨x + a • y, fun q hq => ?_⟩
          rcases Finset.mem_insert.mp hq with hqp | hqT
          · subst hqp
            intro hle
            have hmem : ι (x + a • y) k ∈ q :=
              hle (Ideal.subset_span ⟨k, hk, rfl⟩)
            rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hmem
            have hxk : ι x k ∈ q := hxp (Ideal.subset_span ⟨k, hk, rfl⟩)
            have hayk : a * ι y k ∈ q := (q.add_mem_iff_right hxk).mp hmem
            rcases hp_prime.mem_or_mem hayk with ha | hy
            · exact ha_not ha
            · exact hyk hy
          · intro hle
            apply hx q hqT
            rw [Ideal.span_le]
            rintro _ ⟨k', hk', rfl⟩
            have hmem : ι (x + a • y) k' ∈ q :=
              hle (Ideal.subset_span ⟨k', hk', rfl⟩)
            rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hmem
            have hayk' : a * ι y k' ∈ q := q.mul_mem_right _ (ha_mem q hqT)
            exact (q.add_mem_iff_left hayk').mp hmem
    obtain ⟨x₀, hx₀⟩ := h_avoid S (fun q hq => hfin.mem_toFinset.mp hq)
    let J : Ideal R := O N x₀ ⊔ I
    have hIJ : I < J := by
      refine lt_of_le_of_ne le_sup_right ?_
      intro heq
      obtain ⟨⟨p₀, hp₀⟩⟩ := Ideal.nonempty_minimalPrimes hI
      have hle : O N x₀ ≤ p₀ := le_trans (le_sup_left.trans heq.symm.le) hp₀.1.2
      exact hx₀ p₀ (hfin.mem_toFinset.mpr hp₀) hle
    let M : ℕ := max N ((ι x₀).support.sup id + 1)
    have hM_ge : N ≤ M := le_max_left _ _
    have hx₀_zero : ∀ k ≥ M, ι x₀ k = 0 := by
      intro k hk
      refine Classical.byContradiction fun hne => ?_
      have hmem : k ∈ (ι x₀).support := Finsupp.mem_support_iff.mpr hne
      have hle : k ≤ (ι x₀).support.sup id := Finset.le_sup (f := id) hmem
      have : (ι x₀).support.sup id + 1 ≤ k := le_trans (le_max_right _ _) hk
      omega
    obtain ⟨y, hy⟩ := ih J hIJ M
    have h1 : (1 : R) ∈ O M y ⊔ (O N x₀ ⊔ I) := by rw [hy]; trivial
    rw [Submodule.mem_sup] at h1
    rcases h1 with ⟨u, hu, vw, hvw, huvw⟩
    rw [Submodule.mem_sup] at hvw
    rcases hvw with ⟨v, hv, w, hw, rfl⟩
    refine ⟨x₀ + u • y, ?_⟩
    refine Classical.byContradiction fun hne_top => ?_
    obtain ⟨m, hm_max, hle_m⟩ := Ideal.exists_le_maximal _ hne_top
    have hO_le : O N (x₀ + u • y) ≤ m := le_sup_left.trans hle_m
    have hI_le : I ≤ m := le_sup_right.trans hle_m
    have huOM : ∀ r ∈ O M y, u * r ∈ m := by
      intro r hr
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
      · rintro _ ⟨k, hk, rfl⟩
        have hmem : ι (x₀ + u • y) k ∈ m :=
          hO_le (Ideal.subset_span ⟨k, le_trans hM_ge hk, rfl⟩)
        rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          hx₀_zero k hk, zero_add] at hmem
        exact hmem
      · rw [mul_zero]; exact m.zero_mem
      · intro r₁ r₂ _ _ h₁ h₂
        rw [mul_add]; exact m.add_mem h₁ h₂
      · intro c r₁ _ h₁
        rw [smul_eq_mul, ← mul_assoc, mul_comm u c, mul_assoc]
        exact m.mul_mem_left c h₁
    have hu_mem : u ∈ m := by
      have huu : u * u ∈ m := huOM u hu
      exact (hm_max.isPrime.mem_or_mem huu).elim id id
    have hOx₀_le : O N x₀ ≤ m := by
      rw [Ideal.span_le]
      rintro _ ⟨k, hk, rfl⟩
      have hmem : ι (x₀ + u • y) k ∈ m := hO_le (Ideal.subset_span ⟨k, hk, rfl⟩)
      rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hmem
      have huy : u * ι y k ∈ m := m.mul_mem_right _ hu_mem
      exact (m.add_mem_iff_left huy).mp hmem
    have h1_mem : (1 : R) ∈ m := by
      rw [← huvw]
      exact m.add_mem hu_mem (m.add_mem (hOx₀_le hv) (hI_le hw))
    exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m h1_mem isUnit_one)

private lemma exists_split_surj_finsupp {R P : Type} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup P] [Module R P]
    (ι : P →ₗ[R] (ℕ →₀ R)) (π : (ℕ →₀ R) →ₗ[R] P) (hπι : π.comp ι = LinearMap.id)
    (hm : ∀ m : Ideal R, (_ : m.IsMaximal) →
      ¬ Module.Finite (Localization.AtPrime m) (LocalizedModule.AtPrime m P)) :
    ∃ (Φ : P →ₗ[R] (ℕ →₀ R)) (Ψ : (ℕ →₀ R) →ₗ[R] P), Φ.comp Ψ = LinearMap.id := by
  classical
  have hstep : ∀ N : ℕ, ∃ (x : P) (g : (ℕ →₀ R) →ₗ[R] R),
      (∀ n < N, g (Finsupp.single n 1) = 0) ∧ g (ι x) = 1 := by
    intro N
    obtain ⟨x, hx⟩ := exists_coordIdeal_sup_eq_top ι π hπι hm ⊥ N
    rw [sup_bot_eq] at hx
    have h1 : (1 : R) ∈ Submodule.span R {r : R | ∃ k ≥ N, ι x k = r} := by
      change (1 : R) ∈ Ideal.span {r : R | ∃ k ≥ N, ι x k = r}
      rw [hx]
      trivial
    rw [Submodule.mem_span_set] at h1
    rcases h1 with ⟨c, hc_supp, hc_sum⟩
    have hk : ∀ r : c.support, ∃ k ≥ N, ι x k = r.1 := fun r => hc_supp r.2
    choose idx hidx_ge hidx_eq using hk
    let g : (ℕ →₀ R) →ₗ[R] R :=
      ∑ r ∈ c.support.attach, (c r.1) • Finsupp.lapply (idx r)
    refine ⟨x, g, ?_, ?_⟩
    · intro n hn
      simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : n ≠ idx r := by have := hidx_ge r; omega
      rw [Finsupp.single_eq_of_ne hne, mul_zero]
    · simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
      calc ∑ r ∈ c.support.attach, c r.1 * ι x (idx r)
          = ∑ r ∈ c.support.attach, c r.1 * r.1 := by
              refine Finset.sum_congr rfl fun r _ => by rw [hidx_eq r]
        _ = ∑ r ∈ c.support, c r • r := by
              rw [Finset.sum_attach (f := fun r => c r * r)]
              rfl
        _ = c.sum (fun r a => a • r) := rfl
        _ = 1 := hc_sum
  choose xOf gOf hg_kill hg_one using hstep
  let Nseq : ℕ → ℕ := Nat.rec 0 (fun _ Nk => max (Nk + 1) ((ι (xOf Nk)).support.sup id + 1))
  have hN_mono : StrictMono Nseq := strictMono_nat_of_lt_succ fun k => by
    change Nseq k < max (Nseq k + 1) ((ι (xOf (Nseq k))).support.sup id + 1)
    omega
  have hN_ge : ∀ k : ℕ, k ≤ Nseq k := hN_mono.id_le
  let x : ℕ → P := fun k => xOf (Nseq k)
  let g : ℕ → ((ℕ →₀ R) →ₗ[R] R) := fun k => gOf (Nseq k)
  have hg_vanish : ∀ (k : ℕ) (f : ℕ →₀ R), (∀ n ∈ f.support, n < Nseq k) → g k f = 0 := by
    intro k f hf
    rw [← Finsupp.sum_single f, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun n hn => ?_
    have h1 : Finsupp.single n (f n) = f n • Finsupp.single n (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, hg_kill (Nseq k) n (hf n hn), smul_zero]
  have hg_diag : ∀ k : ℕ, g k (ι (x k)) = 1 := fun k => hg_one (Nseq k)
  have hg_below : ∀ j k : ℕ, j < k → g k (ι (x j)) = 0 := by
    intro j k hjk
    refine hg_vanish k (ι (x j)) fun n hn => ?_
    have hle1 : n ≤ (ι (x j)).support.sup id := Finset.le_sup (f := id) hn
    have hle2 : (ι (x j)).support.sup id + 1 ≤ Nseq (j + 1) := le_max_right _ _
    have hle3 : Nseq (j + 1) ≤ Nseq k := hN_mono.monotone hjk
    omega
  have hfin_supp : ∀ y : P, (Function.support (fun k => g k (ι y))).Finite := by
    intro y
    refine (Set.finite_lt_nat ((ι y).support.sup id + 1)).subset ?_
    intro k hk
    change g k (ι y) ≠ 0 at hk
    change k < (ι y).support.sup id + 1
    refine Classical.byContradiction fun hnot => ?_
    have hge : (ι y).support.sup id + 1 ≤ k := Nat.le_of_not_lt hnot
    apply hk
    refine hg_vanish k (ι y) fun n hn => ?_
    have hle1 : n ≤ (ι y).support.sup id := Finset.le_sup (f := id) hn
    have hle2 : k ≤ Nseq k := hN_ge k
    omega
  let Φ : P →ₗ[R] (ℕ →₀ R) :=
    { toFun := fun y => Finsupp.ofSupportFinite (fun k => g k (ι y)) (hfin_supp y)
      map_add' := fun y₁ y₂ => by
        ext k
        change g k (ι (y₁ + y₂)) = g k (ι y₁) + g k (ι y₂)
        rw [map_add, map_add]
      map_smul' := fun r y => by
        ext k
        change g k (ι (r • y)) = r * g k (ι y)
        rw [map_smul, map_smul, smul_eq_mul] }
  let x' : ℕ → P := WellFounded.fix Nat.lt_wfRel.wf (fun j ih =>
    x j - ∑ i : Fin j, (g i.1 (ι (x j))) • ih i.1 i.2)
  have hx'_def : ∀ j : ℕ, x' j = x j - ∑ i : Fin j, (g i.1 (ι (x j))) • x' i.1 := by
    intro j
    exact WellFounded.fix_eq Nat.lt_wfRel.wf (fun j ih =>
      x j - ∑ i : Fin j, (g i.1 (ι (x j))) • ih i.1 i.2) j
  have hΦx' : ∀ j k : ℕ, g k (ι (x' j)) = if k = j then 1 else 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro k
      rw [hx'_def j, map_sub, map_sub, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul]
      have hsum : ∑ i : Fin j, g i.1 (ι (x j)) * g k (ι (x' i.1)) =
          ∑ i : Fin j, g i.1 (ι (x j)) * (if k = i.1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => by rw [ih i.1 i.2 k]
      rw [hsum]
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl, hg_diag k]
        have h0 : ∑ i : Fin k, g i.1 (ι (x k)) * (if k = i.1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [if_neg (Nat.ne_of_gt i.2), mul_zero]
        rw [h0, sub_zero]
      · rw [if_neg hkj]
        by_cases hlt : k < j
        · have hpick : ∑ i : Fin j, g i.1 (ι (x j)) * (if k = i.1 then 1 else 0) =
              g k (ι (x j)) := by
            rw [Finset.sum_eq_single ⟨k, hlt⟩]
            · simp
            · intro i _ hine
              have : k ≠ i.1 := fun h => hine (Fin.ext h.symm)
              rw [if_neg this, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hpick, sub_self]
        · have hgt : j < k := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hkj)
          rw [hg_below j k hgt]
          have h0 : ∑ i : Fin j, g i.1 (ι (x j)) * (if k = i.1 then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have : k ≠ i.1 := by have := i.2; omega
              rw [if_neg this, mul_zero]
          rw [h0, sub_zero]
  let Ψ : (ℕ →₀ R) →ₗ[R] P := Finsupp.linearCombination R x'
  refine ⟨Φ, Ψ, ?_⟩
  refine LinearMap.ext fun f => Finsupp.ext fun k => ?_
  rw [← Finsupp.sum_single f, Finsupp.sum, map_sum, LinearMap.id_apply]
  change (∑ j ∈ f.support, Φ (Ψ (Finsupp.single j (f j)))) k =
    (∑ j ∈ f.support, Finsupp.single j (f j)) k
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change g k (ι (Ψ (Finsupp.single j (f j)))) = Finsupp.single j (f j) k
  rw [show Ψ (Finsupp.single j (f j)) = f j • x' j from
    Finsupp.linearCombination_single R (v := x') (f j) j]
  rw [map_smul, map_smul, smul_eq_mul, hΦx' j k, Finsupp.single_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hjk : j ≠ k := Ne.symm hkj
    simp [hkj, hjk]

private def splitEquiv {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (f : B →ₗ[R] A) (g : A →ₗ[R] B) (hfg : f.comp g = LinearMap.id) :
    (A × LinearMap.ker f) ≃ₗ[R] B where
  toFun := fun p => g p.1 + p.2.1
  map_add' := fun p q => by simp [map_add]; abel
  map_smul' := fun r p => by simp [map_smul, smul_add]
  invFun := fun b => (f b, ⟨b - g (f b), by
    have hfg' : ∀ a, f (g a) = a := LinearMap.congr_fun hfg
    rw [LinearMap.mem_ker, map_sub, hfg' (f b), sub_self]⟩)
  left_inv := fun ⟨a, ⟨k, hk⟩⟩ => by
    have hfg' : ∀ x, f (g x) = x := LinearMap.congr_fun hfg
    ext
    · change f (g a + k) = a
      rw [map_add, hfg' a, LinearMap.mem_ker.mp hk, add_zero]
    · change (g a + k) - g (f (g a + k)) = k
      rw [map_add, hfg' a, LinearMap.mem_ker.mp hk, add_zero, add_sub_cancel_left]
  right_inv := fun b => by
    change g (f b) + (b - g (f b)) = b
    abel

private noncomputable def finsuppProdEquiv {R : Type} [CommRing R] :
    ((ℕ →₀ R) × (ℕ →₀ R)) ≃ₗ[R] (ℕ →₀ R) :=
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun n => 2 * n) (fun n => 2 * n + 1)
      invFun := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := fun x => by
        cases x with
        | inl n => simp [Nat.mul_div_right _ (by decide : 0 < 2)]
        | inr n =>
          have hmod : (2 * n + 1) % 2 = 1 := by omega
          have hdiv : (2 * n + 1) / 2 = n := by omega
          simp [hmod, hdiv]
      right_inv := fun n => by
        by_cases h : n % 2 = 0
        · simp [h]; omega
        · simp [h]; omega }
  (Finsupp.sumFinsuppLEquivProdFinsupp R).symm.trans (Finsupp.domLCongr (R := R) e)

private noncomputable def eilenbergSwindle {R P Q : Type} [CommRing R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (ePQ : (P × Q) ≃ₗ[R] (ℕ →₀ R)) :
    (P × (ℕ →₀ R)) ≃ₗ[R] (ℕ →₀ R) := by
  let eF_inf : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ (ℕ →₀ R)) :=
    (Finsupp.domLCongr (R := R) Nat.pairEquiv.symm).trans (Finsupp.finsuppProdLEquiv R)
  let e1 : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ (P × Q)) :=
    eF_inf.trans (Finsupp.mapRange.linearEquiv (R := R) ePQ.symm)
  let e2 : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ (Q × P)) :=
    e1.trans (Finsupp.mapRange.linearEquiv (R := R) (LinearEquiv.prodComm R P Q))
  let shiftFun : P × (ℕ →₀ (Q × P)) → ℕ →₀ (P × Q) := fun ⟨p, g⟩ =>
    Finsupp.ofSupportFinite
      (fun n => match n with
        | 0 => (p, (g 0).1)
        | k + 1 => ((g k).2, (g (k + 1)).1))
      (by
        refine ((g.support.image (· + 1) ∪ g.support ∪ {0}).finite_toSet).subset ?_
        intro n hn
        change _ ≠ 0 at hn
        cases n with
        | zero => simp
        | succ k =>
          by_contra hnot
          simp only [Finset.coe_union, Finset.coe_image, Finset.coe_singleton, Set.mem_union,
            Set.mem_image, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_singleton_iff,
            not_or, not_exists, not_and] at hnot
          have hk1 : g (k + 1) = 0 := by
            by_contra hne
            exact hnot.1.2 hne
          have hk0 : g k = 0 := by
            by_contra hne
            exact hnot.1.1 k hne rfl
          apply hn
          simp [hk0, hk1])
  let unshiftFun : (ℕ →₀ (P × Q)) → P × (ℕ →₀ (Q × P)) := fun h =>
    ((h 0).1,
      Finsupp.ofSupportFinite
        (fun k => ((h k).2, (h (k + 1)).1))
        (by
          refine ((h.support.image (· - 1) ∪ h.support).finite_toSet).subset ?_
          intro k hk
          change _ ≠ 0 at hk
          by_contra hnot
          simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
            Finset.mem_coe, Finsupp.mem_support_iff, not_or, not_exists, not_and] at hnot
          have hk0 : h k = 0 := by
            by_contra hne
            exact hnot.2 hne
          have hk1 : h (k + 1) = 0 := by
            by_contra hne
            exact hnot.1 (k + 1) hne (by omega)
          apply hk
          simp [hk0, hk1]))
  have hshift_zero : ∀ p g, shiftFun (p, g) 0 = (p, (g 0).1) := fun _ _ => rfl
  have hshift_succ : ∀ p g k, shiftFun (p, g) (k + 1) = ((g k).2, (g (k + 1)).1) := fun _ _ _ => rfl
  have hunshift_fst : ∀ h, (unshiftFun h).1 = (h 0).1 := fun _ => rfl
  have hunshift_snd : ∀ h k, (unshiftFun h).2 k = ((h k).2, (h (k + 1)).1) := fun _ _ => rfl
  let eShift : (P × (ℕ →₀ (Q × P))) ≃ₗ[R] (ℕ →₀ (P × Q)) :=
    { toFun := shiftFun
      map_add' := fun ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ => by
        refine Finsupp.ext fun n => ?_
        cases n with
        | zero => exact Prod.ext rfl rfl
        | succ k => exact Prod.ext rfl rfl
      map_smul' := fun r ⟨p, g⟩ => by
        refine Finsupp.ext fun n => ?_
        cases n with
        | zero => exact Prod.ext rfl rfl
        | succ k => exact Prod.ext rfl rfl
      invFun := unshiftFun
      left_inv := fun ⟨p, g⟩ => by
        refine Prod.ext rfl (Finsupp.ext fun k => Prod.ext ?_ ?_)
        · cases k with
          | zero => rfl
          | succ j => rfl
        · rfl
      right_inv := fun h => by
        refine Finsupp.ext fun n => ?_
        cases n with
        | zero => exact Prod.ext rfl rfl
        | succ k => exact Prod.ext rfl rfl }
  exact ((LinearEquiv.refl R P).prodCongr e2).trans (eShift.trans e1.symm)

end BassHelpers

/--
Let $R$ be a Noetherian ring, $P$ be a countably generated projective $R$-module
such that $P_{\mathfrak{m}}$ has infinite rank for all maximal ideals $\mathfrak{m}$ of $R$.
Then $P$ is free.
-/
theorem free_of_countably_generated_projective_of_local_infinite_rank {R : Type} [CommRing R]
    [IsNoetherianRing R] (P : Type) [AddCommGroup P] [Module R P] [Projective R P]
    (hcg : ∃ s : Set P, s.Countable ∧ Submodule.span R s = ⊤)
    (hm : ∀ m : Ideal R, (_ : m.IsMaximal) →
      ¬ Module.Finite (Localization.AtPrime m) (LocalizedModule.AtPrime m P)) : Free R P := by
  classical
  by_cases hsub : Subsingleton R
  · haveI : Subsingleton P := Module.subsingleton R P
    exact Module.Free.of_subsingleton R P
  haveI : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
  rcases hcg with ⟨s, hs_count, hs_span⟩
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Submodule.span_empty] at hs_span
    haveI : Subsingleton P := ⟨fun a b => by
      have ha : a ∈ (⊥ : Submodule R P) := by rw [hs_span]; trivial
      have hb : b ∈ (⊥ : Submodule R P) := by rw [hs_span]; trivial
      rw [Submodule.mem_bot] at ha hb
      rw [ha, hb]⟩
    obtain ⟨m, hm_max⟩ := Ideal.exists_maximal R
    apply hm m hm_max
    haveI : Subsingleton (LocalizedModule.AtPrime m P) := by
      refine ⟨fun a b => ?_⟩
      induction a using LocalizedModule.induction_on with
      | h x₁ s₁ =>
        induction b using LocalizedModule.induction_on with
        | h x₂ s₂ =>
          rw [Subsingleton.elim x₁ 0, Subsingleton.elim x₂ 0]
          rw [LocalizedModule.mk_eq]
          exact ⟨1, by simp⟩
    exact Module.Finite.of_surjective
      (0 : (Fin 0 → Localization.AtPrime m) →ₗ[Localization.AtPrime m] LocalizedModule.AtPrime m P)
      (fun x => ⟨0, Subsingleton.elim 0 x⟩)
  obtain ⟨f, hf⟩ := hs_count.exists_eq_range hs_ne
  let π : (ℕ →₀ R) →ₗ[R] P := Finsupp.linearCombination R f
  have hπ_surj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, ← hf, hs_span]
  obtain ⟨ι, hπι⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  obtain ⟨Φ, Ψ, hΦΨ⟩ := exists_split_surj_finsupp ι π hπι hm
  let ePQ : (P × LinearMap.ker π) ≃ₗ[R] (ℕ →₀ R) := splitEquiv π ι hπι
  let eFP' : ((ℕ →₀ R) × LinearMap.ker Φ) ≃ₗ[R] P := splitEquiv Φ Ψ hΦΨ
  let eSwindle : (P × (ℕ →₀ R)) ≃ₗ[R] (ℕ →₀ R) := eilenbergSwindle ePQ
  let eFinal : P ≃ₗ[R] (ℕ →₀ R) :=
    eFP'.symm.trans <|
      ((finsuppProdEquiv.symm).prodCongr (LinearEquiv.refl R (LinearMap.ker Φ))).trans <|
        (LinearEquiv.prodAssoc R (ℕ →₀ R) (ℕ →₀ R) (LinearMap.ker Φ)).trans <|
          ((LinearEquiv.refl R (ℕ →₀ R)).prodCongr eFP').trans <|
            (LinearEquiv.prodComm R (ℕ →₀ R) P).trans eSwindle
  exact Module.Free.of_equiv eFinal.symm
