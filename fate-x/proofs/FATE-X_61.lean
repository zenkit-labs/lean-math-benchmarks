import Mathlib

section FATE_X_61_Helpers

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

private lemma ring_derivation_id {A : Type} [CommRing A] {a b c d : A}
    (h : (a - c) * (b - d) = 0) : a * (b - d) + b * (a - c) = a * b - c * d := by
  linear_combination h

private lemma ring_mul_sub_zero {A : Type} [CommRing A] {a b c d : A}
    (h : c * d = 0) : a * b - (a * d + b * c) = (a - c) * (b - d) := by
  linear_combination -h

/-- Flatness equational criterion gives `K ⊓ I·P ≤ I·K` for any surjective `R`-alg hom `π : P → S`
with kernel `K`. -/
private lemma ker_inf_map_le_map_mul_ker [Module.Flat R S] {P : Type} [CommRing P] [Algebra R P]
    (π : P →ₐ[R] S) (hπ : Function.Surjective π) (I : Ideal R) :
    RingHom.ker π.toRingHom ⊓ I.map (algebraMap R P) ≤
      I.map (algebraMap R P) * RingHom.ker π.toRingHom := by
  intro x ⟨hxK, hxI⟩
  change x ∈ Submodule.span P (algebraMap R P '' ↑I) at hxI
  rw [mem_span_set] at hxI
  rcases hxI with ⟨c, hcsub, hcsum⟩
  have hg : ∀ i : c.support, ∃ r ∈ I, algebraMap R P r = (i : P) := fun i => hcsub i.2
  choose r hrI hr_eq using hg
  have hsum_eq : ∑ i : c.support, algebraMap R P (r i) * c i = x := by
    rw [← hcsum, Finsupp.sum, ← Finset.sum_coe_sort c.support]
    refine Finset.sum_congr rfl fun i _ => by rw [hr_eq i, smul_eq_mul, mul_comm]
  have hrel : ∑ i : c.support, r i • π (c i) = 0 := by
    have h1 : π x = 0 := hxK
    rw [← hsum_eq, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, AlgHom.commutes, Algebra.smul_def]
  obtain ⟨k, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := S) (ι := c.support) hrel
  have hlift : ∀ j : Fin k, ∃ q : P, π q = y j := fun j => hπ (y j)
  choose q hq using hlift
  have hdecomp : x = ∑ i : c.support,
      algebraMap R P (r i) * (c i - ∑ j : Fin k, algebraMap R P (a i j) * q j) := by
    calc x = ∑ i : c.support, algebraMap R P (r i) * c i := hsum_eq.symm
      _ = (∑ i : c.support, algebraMap R P (r i) * c i) -
          ∑ j : Fin k, algebraMap R P (∑ i : c.support, r i * a i j) * q j := by
          simp only [ha, map_zero, zero_mul, Finset.sum_const_zero, sub_zero]
      _ = (∑ i : c.support, algebraMap R P (r i) * c i) -
          ∑ i : c.support, ∑ j : Fin k, algebraMap R P (r i) * (algebraMap R P (a i j) * q j) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
      _ = ∑ i : c.support,
          algebraMap R P (r i) * (c i - ∑ j : Fin k, algebraMap R P (a i j) * q j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [mul_sub, Finset.mul_sum]
  rw [hdecomp]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (hrI i)) ?_
  change π (c i - ∑ j : Fin k, algebraMap R P (a i j) * q j) = 0
  rw [map_sub, map_sum, sub_eq_zero, show π (c i) = ∑ j : Fin k, a i j • y j from hy i]
  refine Finset.sum_congr rfl fun j _ => by
    rw [map_mul, AlgHom.commutes, hq j, Algebra.smul_def]

/-- Lifting an `R`-algebra map `S →ₐ[R] B ⧸ J` when `J ≤ I·B`, `J ^ 2 = ⊥`, and `I ^ 2 = 0`. -/
private lemma exists_lift_of_le_map [Module.Flat R S] (I : Ideal R) (hI : I ^ 2 = 0)
    [Algebra.FormallySmooth (R ⧸ I) (S ⧸ (I.map (algebraMap R S)))]
    {B : Type} [CommRing B] [Algebra R B] (J : Ideal B) (hJ : J ^ 2 = ⊥)
    (hJle : J ≤ I.map (algebraMap R B)) (h : S →ₐ[R] B ⧸ J) :
    ∃ f' : S →ₐ[R] B, (Ideal.Quotient.mkₐ R J).comp f' = h := by
  let P := MvPolynomial S R
  let π : P →ₐ[R] S := MvPolynomial.aeval id
  have hπ : Function.Surjective π := fun s => ⟨MvPolynomial.X s, MvPolynomial.aeval_X id s⟩
  let K : Ideal P := RingHom.ker π.toRingHom
  let IP : Ideal P := I.map (algebraMap R P)
  let IS : Ideal S := I.map (algebraMap R S)
  let IB : Ideal B := I.map (algebraMap R B)
  have hIB2 : IB ^ 2 = ⊥ := by
    dsimp [IB]; rw [← Ideal.map_pow, hI, Ideal.zero_eq_bot, Ideal.map_bot]
  have hIBJ : IB * J = ⊥ := by
    rw [eq_bot_iff, ← hIB2, pow_two]
    exact Ideal.mul_mono le_rfl hJle
  -- Lift `h ∘ π : P →ₐ[R] B ⧸ J` to `ht : P →ₐ[R] B`
  haveI : Algebra.FormallySmooth R P := inferInstance
  obtain ⟨ht, hht⟩ := Algebra.FormallySmooth.comp_surjective (A := P) J hJ (h.comp π)
  have hht_apply : ∀ p : P, Ideal.Quotient.mk J (ht p) = h (π p) := fun p =>
    AlgHom.congr_fun hht p
  have ht_K_mem : ∀ k ∈ K, ht k ∈ J := fun k hk => by
    have : Ideal.Quotient.mk J (ht k) = 0 := by
      rw [hht_apply k]; change h (π k) = 0; rw [show π k = 0 from hk, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  have ht_IP_mem : ∀ a ∈ IP, ht a ∈ IB := by
    intro a ha
    have hle : IP ≤ IB.comap ht.toRingHom := by
      dsimp [IP, IB]
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change ht (algebraMap R P r) ∈ I.map (algebraMap R B)
      rw [AlgHom.commutes]
      exact Ideal.mem_map_of_mem _ hr
    exact hle ha
  have ht_K2_zero : ∀ x ∈ K ^ 2, ht x = 0 := by
    intro x hx
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro k₁ hk₁ k₂ hk₂
      have : ht (k₁ * k₂) ∈ J ^ 2 := by
        rw [map_mul, pow_two]; exact Ideal.mul_mem_mul (ht_K_mem k₁ hk₁) (ht_K_mem k₂ hk₂)
      rwa [hJ, Ideal.mem_bot] at this
    · intro x₁ x₂ h1 h2; rw [map_add, h1, h2, add_zero]
  have ht_IPK_zero : ∀ x ∈ IP * K, ht x = 0 := by
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha k hk
      have : ht (a * k) ∈ IB * J := by
        rw [map_mul]; exact Ideal.mul_mem_mul (ht_IP_mem a ha) (ht_K_mem k hk)
      rwa [hIBJ, Ideal.mem_bot] at this
    · intro x₁ x₂ h1 h2; rw [map_add, h1, h2, add_zero]
  -- Form `C = P ⧸ (K ^ 2 ⊔ IP)` as an `(R ⧸ I)`-algebra
  let L : Ideal P := K ^ 2 ⊔ IP
  let C := P ⧸ L
  have hI_le_L : I ≤ L.comap (algebraMap R P) :=
    le_trans Ideal.le_comap_map (Ideal.comap_mono le_sup_right)
  letI : Algebra (R ⧸ I) C := Ideal.Quotient.algebraQuotientOfLEComap hI_le_L
  -- Surjective `(R ⧸ I)`-algebra map `qC : C →ₐ[R ⧸ I] S ⧸ IS`
  have hL_le : L ≤ RingHom.ker ((Ideal.Quotient.mk IS).comp π.toRingHom) := by
    refine sup_le ?_ ?_
    · intro x hx
      have hxK : x ∈ K := Ideal.pow_le_self (by norm_num) hx
      simp only [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, show π x = 0 from hxK, map_zero]
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.commutes, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hr
  let qC_ring : C →+* S ⧸ IS := Ideal.Quotient.lift L ((Ideal.Quotient.mk IS).comp π.toRingHom) hL_le
  let qC : C →ₐ[R ⧸ I] S ⧸ IS :=
    { qC_ring with
      commutes' := fun rbar => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
        change Ideal.Quotient.mk IS (π (algebraMap R P r)) =
          Ideal.Quotient.mk IS (algebraMap R S r)
        rw [AlgHom.commutes] }
  have hqC_surj : Function.Surjective qC := fun sbar => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective sbar
    obtain ⟨p, rfl⟩ := hπ s
    exact ⟨Ideal.Quotient.mk L p, rfl⟩
  have hqC_ker_mk : ∀ p : P, qC (Ideal.Quotient.mk L p) = 0 ↔
      ∃ k ∈ K, Ideal.Quotient.mk L k = Ideal.Quotient.mk L p := by
    intro p
    constructor
    · intro hp
      have hp' : π p ∈ IS := Ideal.Quotient.eq_zero_iff_mem.mp hp
      change π p ∈ Submodule.span S (algebraMap R S '' ↑I) at hp'
      rw [mem_span_set] at hp'
      rcases hp' with ⟨c, hcsub, hcsum⟩
      have hgs : ∀ i : c.support, ∃ r ∈ I, algebraMap R S r = (i : S) := fun i => hcsub i.2
      choose r hrI hr_eq using hgs
      have hcs : ∀ i : c.support, ∃ b : P, π b = c i := fun i => hπ (c i)
      choose b hb_eq using hcs
      let u : P := ∑ i : c.support, b i * algebraMap R P (r i)
      have huIP : u ∈ IP :=
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hrI i))
      have hπu : π u = π p := by
        rw [← hcsum, Finsupp.sum, ← Finset.sum_coe_sort c.support, map_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [map_mul, hb_eq i, AlgHom.commutes, hr_eq i, smul_eq_mul]
      refine ⟨p - u, ?_, ?_⟩
      · change π (p - u) = 0; rw [map_sub, hπu, sub_self]
      · rw [Ideal.Quotient.eq]; simp only [sub_sub_cancel_left, Ideal.neg_mem_iff]
        exact Ideal.mem_sup_right huIP
    · rintro ⟨k, hk, hmk⟩
      rw [← hmk]
      change Ideal.Quotient.mk IS (π k) = 0
      rw [show π k = 0 from hk, map_zero]
  have hqC_ker_sq : (RingHom.ker qC.toRingHom) ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro c₁ hc₁ c₂ hc₂
    obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
    obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
    obtain ⟨k₁, hk₁, hmk₁⟩ := (hqC_ker_mk p₁).mp hc₁
    obtain ⟨k₂, hk₂, hmk₂⟩ := (hqC_ker_mk p₂).mp hc₂
    rw [← hmk₁, ← hmk₂, ← map_mul, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (by rw [pow_two]; exact Ideal.mul_mem_mul hk₁ hk₂)
  -- Obtain section `σ : S ⧸ IS →ₐ[R ⧸ I] C`
  let σ : S ⧸ IS →ₐ[R ⧸ I] C :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (R ⧸ I) (S ⧸ IS)) qC hqC_surj ⟨2, hqC_ker_sq⟩
  have hqC_σ : ∀ x, qC (σ x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (R ⧸ I) (S ⧸ IS)) qC hqC_surj ⟨2, hqC_ker_sq⟩
  -- Define `τ : P →+* C` directly as a RingHom to avoid Algebra diamond overhead
  let τ : P →+* C := σ.toRingHom.comp ((Ideal.Quotient.mk IS).comp π.toRingHom)
  have hτ_algebraMap : ∀ r : R, τ (algebraMap R P r) = Ideal.Quotient.mk L (algebraMap R P r) := by
    intro r
    change σ (Ideal.Quotient.mk IS (π (algebraMap R P r))) = _
    rw [AlgHom.commutes]
    change σ (algebraMap (R ⧸ I) (S ⧸ IS) (Ideal.Quotient.mk I r)) = _
    rw [AlgHom.commutes]
    rfl
  -- `δ p = mk L p - τ p ∈ ker qC`
  have hδ_mem : ∀ p : P, Ideal.Quotient.mk L p - τ p ∈ RingHom.ker qC.toRingHom := fun p => by
    change qC (Ideal.Quotient.mk L p - τ p) = 0
    rw [map_sub, sub_eq_zero]
    change qC (Ideal.Quotient.mk L p) = qC (σ (Ideal.Quotient.mk IS (π p)))
    rw [hqC_σ]
    rfl
  have hker_rep : ∀ c ∈ RingHom.ker qC.toRingHom, ∃ k ∈ K, Ideal.Quotient.mk L k = c := by
    intro c hc
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact (hqC_ker_mk p).mp hc
  have hflat : K ⊓ IP ≤ IP * K := ker_inf_map_le_map_mul_ker π hπ I
  have hψ_wd : ∀ k₁ ∈ K, ∀ k₂ ∈ K, Ideal.Quotient.mk L k₁ = Ideal.Quotient.mk L k₂ →
      ht k₁ = ht k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hdiffL : k₁ - k₂ ∈ L := Ideal.Quotient.eq.mp heq
    rw [Submodule.mem_sup] at hdiffL
    rcases hdiffL with ⟨a, ha, b, hb, hab⟩
    have hbK : b ∈ K := by
      have haK : a ∈ K := Ideal.pow_le_self (by norm_num) ha
      have h12 : k₁ - k₂ ∈ K := Ideal.sub_mem _ hk₁ hk₂
      have : b = (k₁ - k₂) - a := by rw [← hab]; ring
      rw [this]
      exact Ideal.sub_mem _ h12 haK
    have hbIPK : b ∈ IP * K := hflat ⟨hbK, hb⟩
    rw [← sub_eq_zero, ← map_sub, ← hab, map_add, ht_K2_zero a ha, ht_IPK_zero b hbIPK, add_zero]
  -- Define `D : P → B` by choosing `k ∈ K` with `mk L k = mk L p - τ p` and applying `ht`
  have hD_exists : ∀ p : P, ∃ k ∈ K, Ideal.Quotient.mk L k = Ideal.Quotient.mk L p - τ p :=
    fun p => hker_rep _ (hδ_mem p)
  choose kD hkD_mem hkD_eq using hD_exists
  let D : P → B := fun p => ht (kD p)
  have hD_spec : ∀ (p : P) (k : P), k ∈ K →
      Ideal.Quotient.mk L k = Ideal.Quotient.mk L p - τ p → D p = ht k :=
    fun p k hk heq => hψ_wd (kD p) (hkD_mem p) k hk ((hkD_eq p).trans heq.symm)
  have hD_mem_J : ∀ p : P, D p ∈ J := fun p => ht_K_mem (kD p) (hkD_mem p)
  have hD_zero : D 0 = 0 := by
    rw [hD_spec 0 0 (Ideal.zero_mem K) (by simp), map_zero]
  have hD_one : D 1 = 0 := by
    rw [hD_spec 1 0 (Ideal.zero_mem K) (by simp), map_zero]
  have hD_algebraMap : ∀ r : R, D (algebraMap R P r) = 0 := fun r => by
    rw [hD_spec (algebraMap R P r) 0 (Ideal.zero_mem K) (by rw [map_zero, hτ_algebraMap, sub_self]),
      map_zero]
  have hD_add : ∀ p₁ p₂ : P, D (p₁ + p₂) = D p₁ + D p₂ := fun p₁ p₂ => by
    rw [hD_spec (p₁ + p₂) (kD p₁ + kD p₂) (Ideal.add_mem _ (hkD_mem p₁) (hkD_mem p₂)) ?_, map_add]
    rw [RingHom.map_add, hkD_eq p₁, hkD_eq p₂, RingHom.map_add, RingHom.map_add, add_sub_add_comm]
  have hD_mul : ∀ p₁ p₂ : P, D (p₁ * p₂) = ht p₁ * D p₂ + ht p₂ * D p₁ := fun p₁ p₂ => by
    have hmul_zero : (Ideal.Quotient.mk L p₁ - τ p₁) * (Ideal.Quotient.mk L p₂ - τ p₂) = 0 := by
      have : (Ideal.Quotient.mk L p₁ - τ p₁) * (Ideal.Quotient.mk L p₂ - τ p₂) ∈
          (RingHom.ker qC.toRingHom) ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul (hδ_mem p₁) (hδ_mem p₂)
      rwa [hqC_ker_sq, Ideal.mem_bot] at this
    rw [hD_spec (p₁ * p₂) (p₁ * kD p₂ + p₂ * kD p₁)
      (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hkD_mem p₂)) (Ideal.mul_mem_left _ _ (hkD_mem p₁))) ?_]
    · simp only [map_add, map_mul, D]
    · rw [RingHom.map_add, RingHom.map_mul, RingHom.map_mul, hkD_eq p₁, hkD_eq p₂,
        RingHom.map_mul, RingHom.map_mul]
      exact @ring_derivation_id (P ⧸ L) _ _ _ _ _ hmul_zero
  have hD_ker : ∀ k ∈ K, D k = ht k := fun k hk => by
    have hτk : τ k = 0 := by
      change σ (Ideal.Quotient.mk IS (π k)) = 0
      rw [show π k = 0 from hk, map_zero, map_zero]
    exact hD_spec k k hk (by rw [hτk, sub_zero])
  -- Define `h' : P →ₐ[R] B` by `p ↦ ht p - D p`
  let h' : P →ₐ[R] B :=
    { toFun := fun p => ht p - D p
      map_one' := by simp [hD_one]
      map_mul' := fun p₁ p₂ => by
        have hDD : D p₁ * D p₂ = 0 := by
          have : D p₁ * D p₂ ∈ J ^ 2 := by
            rw [pow_two]; exact Ideal.mul_mem_mul (hD_mem_J p₁) (hD_mem_J p₂)
          rwa [hJ, Ideal.mem_bot] at this
        simp only [map_mul, hD_mul]
        exact ring_mul_sub_zero hDD
      map_zero' := by simp [hD_zero]
      map_add' := fun p₁ p₂ => by simp only [map_add, hD_add, add_sub_add_comm]
      commutes' := fun r => by simp [hD_algebraMap] }
  have hh'_ker : ∀ k ∈ K, h' k = 0 := fun k hk => by
    change ht k - D k = 0
    rw [hD_ker k hk, sub_self]
  have hh'_eq_of_π : ∀ p₁ p₂ : P, π p₁ = π p₂ → h' p₁ = h' p₂ := fun p₁ p₂ hpeq => by
    rw [← sub_eq_zero, ← map_sub]
    exact hh'_ker (p₁ - p₂) (by change π (p₁ - p₂) = 0; rw [map_sub, hpeq, sub_self])
  -- Factor `h'` through `π : P → S` via `f' s := h' (X s)`
  have hπX : ∀ s : S, π (MvPolynomial.X s) = s := fun s => MvPolynomial.aeval_X id s
  let f' : S →ₐ[R] B :=
    { toFun := fun s => h' (MvPolynomial.X s)
      map_one' := (hh'_eq_of_π (MvPolynomial.X 1) 1 (by simp [hπX])).trans
        (map_one h')
      map_mul' := fun s₁ s₂ =>
        (hh'_eq_of_π (MvPolynomial.X (s₁ * s₂)) (MvPolynomial.X s₁ * MvPolynomial.X s₂)
          (by simp [hπX])).trans (map_mul h' _ _)
      map_zero' := (hh'_eq_of_π (MvPolynomial.X 0) 0 (by simp [hπX])).trans
        (map_zero h')
      map_add' := fun s₁ s₂ =>
        (hh'_eq_of_π (MvPolynomial.X (s₁ + s₂)) (MvPolynomial.X s₁ + MvPolynomial.X s₂)
          (by simp [hπX])).trans (map_add h' _ _)
      commutes' := fun r =>
        (hh'_eq_of_π (MvPolynomial.X (algebraMap R S r)) (algebraMap R P r)
          (by simp [hπX])).trans (AlgHom.commutes h' r) }
  refine ⟨f', ?_⟩
  ext s
  change Ideal.Quotient.mk J (ht (MvPolynomial.X s) - D (MvPolynomial.X s)) = h s
  rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (hD_mem_J _), sub_zero, hht_apply]
  change h (MvPolynomial.aeval id (MvPolynomial.X s)) = h s
  rw [MvPolynomial.aeval_X]
  rfl

end FATE_X_61_Helpers

/--
Let \( R \to S \) be a ring map. Let \( I \subset R \) be an ideal. Assume
\begin{enumerate}
    \item \( I^{2} = 0 \),
    \item \( R \to S \) is flat, and
    \item \( R/I \to S/IS \) is formally smooth.
\end{enumerate}
Show \( R \to S \) is formally smooth.
-/
theorem formallySmooth_of_formallySmooth_quotient (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (I : Ideal R) (h : I ^ 2 = 0)
    [Algebra.FormallySmooth (R ⧸ I) (S ⧸ (I.map (algebraMap R S)))] :
    Algebra.FormallySmooth R S := by
  constructor
  intro B _ _ J hJ f
  let IB : Ideal B := I.map (algebraMap R B)
  let IS : Ideal S := I.map (algebraMap R S)
  let K : Ideal B := J ⊔ IB
  -- Make `B ⧸ IB` and `B ⧸ K` into `(R ⧸ I)`-algebras
  have hI_IB : I ≤ IB.comap (algebraMap R B) := Ideal.le_comap_map
  have hI_K : I ≤ K.comap (algebraMap R B) := le_trans Ideal.le_comap_map (Ideal.comap_mono le_sup_right)
  letI : Algebra (R ⧸ I) (B ⧸ IB) := Ideal.Quotient.algebraQuotientOfLEComap hI_IB
  letI : Algebra (R ⧸ I) (B ⧸ K) := Ideal.Quotient.algebraQuotientOfLEComap hI_K
  -- Map `f : S →ₐ[R] B ⧸ J` down to `fbar : S ⧸ IS →ₐ[R ⧸ I] B ⧸ K`
  let factorJK : B ⧸ J →+* B ⧸ K := Ideal.Quotient.factor J K le_sup_left
  have hIS_ker : IS ≤ RingHom.ker (factorJK.comp f.toRingHom) := by
    dsimp [IS]
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes]
    change factorJK (Ideal.Quotient.mk J (algebraMap R B r)) = 0
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr)
  let fbar_ring : S ⧸ IS →+* B ⧸ K := Ideal.Quotient.lift IS (factorJK.comp f.toRingHom) hIS_ker
  let fbar : S ⧸ IS →ₐ[R ⧸ I] B ⧸ K :=
    { fbar_ring with
      commutes' := fun rbar => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
        change factorJK (f (algebraMap R S r)) = Ideal.Quotient.mk K (algebraMap R B r)
        rw [AlgHom.commutes]
        rfl }
  -- Surjection `q : B ⧸ IB →ₐ[R ⧸ I] B ⧸ K` with square-zero kernel
  let q_ring : B ⧸ IB →+* B ⧸ K := Ideal.Quotient.factor IB K le_sup_right
  let q : B ⧸ IB →ₐ[R ⧸ I] B ⧸ K :=
    { q_ring with
      commutes' := fun rbar => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
        rfl }
  have hq_surj : Function.Surjective q := fun bbar => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective bbar
    exact ⟨Ideal.Quotient.mk IB b, rfl⟩
  have hq_ker_sq : (RingHom.ker q.toRingHom) ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have haK : a ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hbK : b ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp hy
    rw [Submodule.mem_sup] at haK hbK
    rcases haK with ⟨ja, hja, ia, hia, rfl⟩
    rcases hbK with ⟨jb, hjb, ib, hib, rfl⟩
    rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have hjj : ja * jb = 0 := by
      have : ja * jb ∈ J ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hja hjb
      rwa [hJ, Ideal.mem_bot] at this
    have hexp : (ja + ia) * (jb + ib) = ja * jb + (ja * ib + ia * jb + ia * ib) := by ring
    rw [hexp, hjj, zero_add]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hib)
      (Ideal.mul_mem_right _ _ hia)) (Ideal.mul_mem_left _ _ hib)
  -- Lift `fbar` along `q` to `gbar : S ⧸ IS →ₐ[R ⧸ I] B ⧸ IB`
  let gbar : S ⧸ IS →ₐ[R ⧸ I] B ⧸ IB :=
    Algebra.FormallySmooth.liftOfSurjective fbar q hq_surj ⟨2, hq_ker_sq⟩
  have hq_gbar : ∀ x, q (gbar x) = fbar x :=
    Algebra.FormallySmooth.liftOfSurjective_apply fbar q hq_surj ⟨2, hq_ker_sq⟩
  let g : S →ₐ[R] B ⧸ IB :=
    { toRingHom := gbar.toRingHom.comp (Ideal.Quotient.mk IS)
      commutes' := fun r => by
        change gbar (Ideal.Quotient.mk IS (algebraMap R S r)) =
          Ideal.Quotient.mk IB (algebraMap R B r)
        have : Ideal.Quotient.mk IS (algebraMap R S r) = algebraMap (R ⧸ I) (S ⧸ IS) (Ideal.Quotient.mk I r) := rfl
        rw [this, AlgHom.commutes]
        rfl }
  -- Glue `f : S →ₐ[R] B ⧸ J` and `g : S →ₐ[R] B ⧸ IB` into `h_glued : S →ₐ[R] B ⧸ (J ⊓ IB)`
  have hglue_exists : ∀ s : S, ∃ b : B,
      Ideal.Quotient.mk J b = f s ∧ Ideal.Quotient.mk IB b = g s := by
    intro s
    obtain ⟨b₁, hb₁⟩ := Ideal.Quotient.mk_surjective (f s)
    obtain ⟨b₂, hb₂⟩ := Ideal.Quotient.mk_surjective (g s)
    have hKeq : Ideal.Quotient.mk K b₁ = Ideal.Quotient.mk K b₂ := by
      have h1 : factorJK (f s) = q (g s) := (hq_gbar (Ideal.Quotient.mk IS s)).symm
      rw [← hb₁, ← hb₂] at h1
      exact h1
    have hdiff : b₁ - b₂ ∈ K := Ideal.Quotient.eq.mp hKeq
    rw [Submodule.mem_sup] at hdiff
    rcases hdiff with ⟨j, hj, k, hk, hjk⟩
    refine ⟨b₁ - j, ?_, ?_⟩
    · rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hj, sub_zero, hb₁]
    · have : b₁ - j = b₂ + k := by linear_combination -hjk
      rw [this, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hk, add_zero, hb₂]
  choose bG hbGJ hbGIB using hglue_exists
  have hglue_uniq : ∀ (s : S) (b : B),
      Ideal.Quotient.mk J b = f s → Ideal.Quotient.mk IB b = g s →
      Ideal.Quotient.mk (J ⊓ IB) b = Ideal.Quotient.mk (J ⊓ IB) (bG s) := by
    intro s b h1 h2
    rw [Ideal.Quotient.eq]
    exact ⟨Ideal.Quotient.eq.mp (h1.trans (hbGJ s).symm),
      Ideal.Quotient.eq.mp (h2.trans (hbGIB s).symm)⟩
  let h_glued : S →ₐ[R] B ⧸ (J ⊓ IB) :=
    { toFun := fun s => Ideal.Quotient.mk (J ⊓ IB) (bG s)
      map_one' := (hglue_uniq 1 1 (by simp) (by simp)).symm
      map_mul' := fun s₁ s₂ => by
        rw [← map_mul]
        exact (hglue_uniq (s₁ * s₂) (bG s₁ * bG s₂)
          (by rw [map_mul, hbGJ, hbGJ, map_mul])
          (by rw [map_mul, hbGIB, hbGIB, map_mul])).symm
      map_zero' := (hglue_uniq 0 0 (by simp) (by simp)).symm
      map_add' := fun s₁ s₂ => by
        rw [← map_add]
        exact (hglue_uniq (s₁ + s₂) (bG s₁ + bG s₂)
          (by rw [map_add, hbGJ, hbGJ, map_add])
          (by rw [map_add, hbGIB, hbGIB, map_add])).symm
      commutes' := fun r =>
        (hglue_uniq (algebraMap R S r) (algebraMap R B r) (by simp) (by simp)).symm }
  -- Apply `exists_lift_of_le_map` to `J ⊓ IB`
  have hJIB2 : (J ⊓ IB) ^ 2 = ⊥ := by
    rw [eq_bot_iff, ← hJ]
    exact Ideal.pow_right_mono inf_le_left 2
  obtain ⟨f', hf'⟩ := exists_lift_of_le_map I h (J ⊓ IB) hJIB2 inf_le_right h_glued
  refine ⟨f', ?_⟩
  ext s
  have h1 : Ideal.Quotient.mk (J ⊓ IB) (f' s) = Ideal.Quotient.mk (J ⊓ IB) (bG s) :=
    AlgHom.congr_fun hf' s
  have h2 : f' s - bG s ∈ J := (Ideal.Quotient.eq.mp h1).1
  exact (Ideal.Quotient.eq.mpr h2).trans (hbGJ s)
