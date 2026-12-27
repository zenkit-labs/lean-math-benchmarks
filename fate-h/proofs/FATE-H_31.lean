import Mathlib

private lemma squarefree_pnat_iff (n : ℕ+) : Squarefree n ↔ Squarefree (n : ℕ) := by
  constructor
  · intro h x hx
    by_cases hx0 : x = 0
    · subst hx0
      simp only [mul_zero, zero_dvd_iff] at hx
      exact absurd hx n.ne_zero
    · let x' : ℕ+ := ⟨x, Nat.pos_of_ne_zero hx0⟩
      have hx' : x' * x' ∣ n := by
        rw [PNat.dvd_iff]
        simpa [x'] using hx
      have hu : IsUnit x' := h x' hx'
      rcases hu with ⟨u, hu⟩
      have h1 : (x' : ℕ) = 1 := by
        have hmul : (u.val : ℕ) * (u.inv : ℕ) = 1 := by
          rw [← PNat.mul_coe, u.val_inv]
          rfl
        have hval1 : (u.val : ℕ) = 1 := Nat.eq_one_of_mul_eq_one_right hmul
        rw [← hu]
        exact hval1
      have hx1 : x = 1 := h1
      rw [hx1]
      exact isUnit_one
  · intro h x hx
    have hxn : (x : ℕ) * (x : ℕ) ∣ (n : ℕ) := by
      rwa [← PNat.mul_coe, ← PNat.dvd_iff]
    have hu : IsUnit (x : ℕ) := h (x : ℕ) hxn
    have hx1 : x = 1 := PNat.eq (Nat.isUnit_iff.mp hu)
    rw [hx1]
    exact isUnit_one

private lemma isPrimitiveRoot_mul_of_coprime {K : Type*} [CommRing K] [IsDomain K]
    {a b : K} {p d : ℕ} (ha : IsPrimitiveRoot a p) (hb : IsPrimitiveRoot b d)
    (hcop : Nat.Coprime p d) : IsPrimitiveRoot (a * b) (p * d) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, ?_⟩
  · rw [mul_pow, pow_mul, ha.pow_eq_one, one_pow, one_mul, mul_comm, pow_mul, hb.pow_eq_one,
      one_pow]
  · intro l hl
    have h1 : b ^ (p * l) = 1 := by
      have hpl : (a * b) ^ (p * l) = 1 := by rw [pow_mul', hl, one_pow]
      rw [mul_pow, pow_mul, ha.pow_eq_one, one_pow, one_mul] at hpl
      exact hpl
    have hdl : d ∣ l := hcop.symm.dvd_of_dvd_mul_left (hb.dvd_of_pow_eq_one (p * l) h1)
    have h2 : a ^ (d * l) = 1 := by
      have hdl' : (a * b) ^ (d * l) = 1 := by rw [pow_mul', hl, one_pow]
      rw [mul_pow, pow_mul b, hb.pow_eq_one, one_pow, mul_one] at hdl'
      exact hdl'
    have hpl : p ∣ l := hcop.dvd_of_dvd_mul_left (ha.dvd_of_pow_eq_one (d * l) h2)
    exact hcop.mul_dvd_of_dvd_of_dvd hpl hdl

/- Prove that the primitive $n^{\textrm{th}}$ roots of unity form a basis over $\mathbb{Q}$ for
the cyclotomic field of $n^{\textrm{th}}$ roots of unity if and only if $n$ is squarefree.-/
theorem exists_basis_primitiveRoots_iff_squarefree {n : ℕ+} :
    (∃ b : Basis (primitiveRoots n (CyclotomicField n ℚ)) ℚ (CyclotomicField n ℚ),
    (b : _ → _) = (↑)) ↔ Squarefree n := by
  classical
  let K := CyclotomicField n ℚ
  haveI : IsCyclotomicExtension {n} ℚ K := inferInstanceAs (IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ))
  let ζ : K := IsCyclotomicExtension.zeta n ℚ K
  have hζ : IsPrimitiveRoot ζ (n : ℕ) := IsCyclotomicExtension.zeta_spec n ℚ K
  rw [squarefree_pnat_iff]
  constructor
  · rintro ⟨b, hb⟩
    have hli : LinearIndependent ℚ ((↑) : primitiveRoots n K → K) := by
      simpa [hb] using b.linearIndependent
    by_contra hnsq
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push_neg at hnsq
    rcases hnsq with ⟨p, hp, hpp⟩
    let m : ℕ := (n : ℕ) / p
    have hpm_eq : p * m = (n : ℕ) := Nat.mul_div_cancel' (dvd_trans (dvd_mul_left p p) hpp)
    have hpm_dvd : p ∣ m := by
      rcases hpp with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have : p * m = p * (p * k) := by linarith [hpm_eq, hk]
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hm_pos : 0 < m :=
      Nat.div_pos (Nat.le_of_dvd n.pos (dvd_trans (dvd_mul_left p p) hpp)) hp.pos
    let ω : K := ζ ^ m
    have hω : IsPrimitiveRoot ω p := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨?_, ?_⟩
      · change (ζ ^ m) ^ p = 1
        rw [← pow_mul, mul_comm, hpm_eq, hζ.pow_eq_one]
      · intro l hl
        change (ζ ^ m) ^ l = 1 at hl
        rw [← pow_mul] at hl
        have hd : (n : ℕ) ∣ m * l := hζ.dvd_of_pow_eq_one _ hl
        rw [← hpm_eq, mul_comm p m] at hd
        exact (Nat.mul_dvd_mul_iff_left hm_pos).mp hd
    have hω_ne_one : ω ≠ 1 := hω.ne_one hp.one_lt
    have hsum_ω : ∑ i ∈ Finset.range p, ω ^ i = 0 := by
      have hmul : (∑ i ∈ Finset.range p, ω ^ i) * (ω - 1) = 0 := by
        rw [geom_sum_mul, hω.pow_eq_one, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω_ne_one)
    have hcop : ∀ i : ℕ, Nat.Coprime (1 + i * m) (n : ℕ) := by
      intro i
      by_contra hnc
      obtain ⟨q, hq, hq1, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hqm : q ∣ m := by
        rw [← hpm_eq] at hqn
        rcases hq.dvd_mul.mp hqn with hqp | hqm
        · have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          exact hqe ▸ hpm_dvd
        · exact hqm
      have hqim : q ∣ i * m := dvd_mul_of_dvd_right hqm i
      have hqone : q ∣ 1 := (Nat.dvd_add_left hqim).mp hq1
      exact hq.not_dvd_one hqone
    have hmem : ∀ i : ℕ, ζ ^ (1 + i * m) ∈ primitiveRoots n K := by
      intro i
      rw [mem_primitiveRoots n.pos]
      exact hζ.pow_of_coprime (1 + i * m) (hcop i)
    let f : Fin p → primitiveRoots n K := fun i => ⟨ζ ^ (1 + i.val * m), hmem i.val⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval : ζ ^ (1 + i.val * m) = ζ ^ (1 + j.val * m) := congrArg Subtype.val hij
      have hval' : ζ * ω ^ i.val = ζ * ω ^ j.val := by
        simpa [ω, pow_add, pow_one, mul_comm _ m, pow_mul] using hval
      have hζ0 : ζ ≠ 0 := hζ.ne_zero n.ne_zero
      have hpow : ω ^ i.val = ω ^ j.val := mul_left_cancel₀ hζ0 hval'
      exact Fin.ext (hω.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt)) hpow)
    have hli_f : LinearIndependent ℚ (fun i : Fin p => (f i : K)) := hli.comp f hf_inj
    have hsum0 : ∑ i : Fin p, (1 : ℚ) • (f i : K) = 0 := by
      have h1 : (∑ i : Fin p, (1 : ℚ) • (f i : K)) = ∑ i ∈ Finset.range p, ζ * ω ^ i := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl ?_
        intro i _
        simp [f, ω, pow_add, pow_one, mul_comm _ m, pow_mul]
      rw [h1, ← Finset.mul_sum, hsum_ω, mul_zero]
    have hzero := Fintype.linearIndependent_iff.mp hli_f (fun _ => (1 : ℚ)) hsum0 ⟨0, hp.pos⟩
    norm_num at hzero
  · intro hsq
    have hspan_div : ∀ m : ℕ, m ∣ (n : ℕ) → ∀ x : K, x ^ m = 1 →
        x ∈ Submodule.span ℚ {y : K | IsPrimitiveRoot y m} := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hmn x hxm
        have hm0 : m ≠ 0 := fun h => n.ne_zero (zero_dvd_iff.mp (h ▸ hmn))
        have hsqm : Squarefree m := hsq.squarefree_of_dvd hmn
        by_cases hm1 : m = 1
        · subst hm1
          rw [pow_one] at hxm
          subst hxm
          exact Submodule.subset_span IsPrimitiveRoot.one
        · let p := m.minFac
          have hp : Nat.Prime p := Nat.minFac_prime hm1
          have hpm : p ∣ m := Nat.minFac_dvd m
          let d := m / p
          have hpd_eq : p * d = m := Nat.mul_div_cancel' hpm
          have hd_lt : d < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp.one_lt
          have hdn : d ∣ (n : ℕ) := dvd_trans ⟨p, by rw [mul_comm, hpd_eq]⟩ hmn
          have hcop : Nat.Coprime p d := by
            refine hp.coprime_iff_not_dvd.mpr ?_
            intro hpd
            have hpp : p * p ∣ m := by
              rw [← hpd_eq]
              exact mul_dvd_mul_left p hpd
            exact hp.not_unit (hsqm p hpp)
          have hx0 : x ≠ 0 := by
            intro hx
            rw [hx, zero_pow hm0] at hxm
            exact zero_ne_one hxm
          let u : ℤ := Nat.gcdA p d
          let v : ℤ := Nat.gcdB p d
          have huv : (1 : ℤ) = (p : ℤ) * u + (d : ℤ) * v := by
            have h := Nat.gcd_eq_gcd_ab p d
            rw [hcop.gcd_eq_one, Nat.cast_one] at h
            exact h
          let xp : K := x ^ ((d : ℤ) * v)
          let xd : K := x ^ ((p : ℤ) * u)
          have hxx : xp * xd = x := by
            dsimp only [xp, xd]
            rw [← zpow_add₀ hx0, add_comm, ← huv, zpow_one]
          have hxp_pow : xp ^ p = 1 := by
            dsimp only [xp]
            have hpdZ : (p : ℤ) * (d : ℤ) = (m : ℤ) := by exact_mod_cast hpd_eq
            rw [← zpow_natCast, ← zpow_mul,
              show (d : ℤ) * v * (p : ℤ) = (m : ℤ) * v by
                calc (d : ℤ) * v * (p : ℤ) = (p : ℤ) * (d : ℤ) * v := by ring
                _ = (m : ℤ) * v := by rw [hpdZ],
              zpow_mul, zpow_natCast, hxm, one_zpow]
          have hxd_pow : xd ^ d = 1 := by
            dsimp only [xd]
            have hpdZ : (p : ℤ) * (d : ℤ) = (m : ℤ) := by exact_mod_cast hpd_eq
            rw [← zpow_natCast, ← zpow_mul,
              show (p : ℤ) * u * (d : ℤ) = (m : ℤ) * u by
                calc (p : ℤ) * u * (d : ℤ) = (p : ℤ) * (d : ℤ) * u := by ring
                _ = (m : ℤ) * u := by rw [hpdZ],
              zpow_mul, zpow_natCast, hxm, one_zpow]
          have hxd_mem : xd ∈ Submodule.span ℚ {y : K | IsPrimitiveRoot y d} :=
            ih d hd_lt hdn xd hxd_pow
          have hxp_mem : xp ∈ Submodule.span ℚ {y : K | IsPrimitiveRoot y p} := by
            by_cases hxp1 : xp = 1
            · rw [hxp1]
              have hpn : p ∣ (n : ℕ) := dvd_trans hpm hmn
              let ω : K := ζ ^ ((n : ℕ) / p)
              have hω : IsPrimitiveRoot ω p := by
                rw [IsPrimitiveRoot.iff_def]
                have hmul : (n : ℕ) / p * p = (n : ℕ) := Nat.div_mul_cancel hpn
                have hdiv_pos : 0 < (n : ℕ) / p := Nat.div_pos (Nat.le_of_dvd n.pos hpn) hp.pos
                refine ⟨?_, ?_⟩
                · change (ζ ^ ((n : ℕ) / p)) ^ p = 1
                  rw [← pow_mul, hmul, hζ.pow_eq_one]
                · intro l hl
                  change (ζ ^ ((n : ℕ) / p)) ^ l = 1 at hl
                  rw [← pow_mul] at hl
                  have hd' : (n : ℕ) / p * p ∣ (n : ℕ) / p * l := by
                    rw [hmul]
                    exact hζ.dvd_of_pow_eq_one _ hl
                  exact (Nat.mul_dvd_mul_iff_left hdiv_pos).mp hd'
              have hω_ne_one : ω ≠ 1 := hω.ne_one hp.one_lt
              have hsum_ω : ∑ i ∈ Finset.range p, ω ^ i = 0 := by
                have hmul : (∑ i ∈ Finset.range p, ω ^ i) * (ω - 1) = 0 := by
                  rw [geom_sum_mul, hω.pow_eq_one, sub_self]
                exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω_ne_one)
              have h1_eq : (1 : K) = -(∑ i ∈ Finset.Ico 1 p, ω ^ i) := by
                have hsplit : ∑ i ∈ Finset.range p, ω ^ i =
                    ω ^ 0 + ∑ i ∈ Finset.Ico 1 p, ω ^ i := by
                  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
                rw [pow_zero] at hsplit
                rw [hsplit] at hsum_ω
                exact eq_neg_of_add_eq_zero_left hsum_ω
              rw [h1_eq]
              refine Submodule.neg_mem _ (Submodule.sum_mem _ ?_)
              intro i hi
              rw [Finset.mem_Ico] at hi
              have hcop_ip : Nat.Coprime i p := by
                refine (hp.coprime_iff_not_dvd.mpr ?_).symm
                intro hpi
                exact Nat.not_lt.mpr (Nat.le_of_dvd hi.1 hpi) hi.2
              exact Submodule.subset_span (hω.pow_of_coprime i hcop_ip)
            · refine Submodule.subset_span ?_
              show IsPrimitiveRoot xp p
              rw [IsPrimitiveRoot.iff_def]
              refine ⟨hxp_pow, ?_⟩
              intro l hl
              by_contra hndvd
              have hcopl : Nat.Coprime p l := hp.coprime_iff_not_dvd.mpr hndvd
              have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p l + (l : ℤ) * Nat.gcdB p l := by
                have h := Nat.gcd_eq_gcd_ab p l
                rw [hcopl.gcd_eq_one, Nat.cast_one] at h
                exact h
              have hxp0 : xp ≠ 0 := by
                intro h0
                rw [h0, zero_pow hp.ne_zero] at hxp_pow
                exact zero_ne_one hxp_pow
              have hxp_eq1 : xp = 1 := by
                calc
                  xp = xp ^ (1 : ℤ) := (zpow_one xp).symm
                  _ = xp ^ ((p : ℤ) * Nat.gcdA p l + (l : ℤ) * Nat.gcdB p l) := by rw [hbez]
                  _ = xp ^ ((p : ℤ) * Nat.gcdA p l) * xp ^ ((l : ℤ) * Nat.gcdB p l) :=
                    zpow_add₀ hxp0 _ _
                  _ = (xp ^ p) ^ Nat.gcdA p l * (xp ^ l) ^ Nat.gcdB p l := by
                    simp only [zpow_mul, zpow_natCast]
                  _ = 1 := by rw [hxp_pow, hl, one_zpow, one_zpow, mul_one]
              exact hxp1 hxp_eq1
          rw [← hxx]
          refine Submodule.span_induction (p := fun a _ =>
              a * xd ∈ Submodule.span ℚ {y : K | IsPrimitiveRoot y m}) ?_ ?_ ?_ ?_ hxp_mem
          · intro a ha
            refine Submodule.span_induction (p := fun b _ =>
                a * b ∈ Submodule.span ℚ {y : K | IsPrimitiveRoot y m}) ?_ ?_ ?_ ?_ hxd_mem
            · intro b hb
              refine Submodule.subset_span ?_
              rw [← hpd_eq]
              exact isPrimitiveRoot_mul_of_coprime ha hb hcop
            · simp
            · intro b₁ b₂ _ _ hb₁ hb₂
              rw [mul_add]
              exact Submodule.add_mem _ hb₁ hb₂
            · intro c b _ hb
              rw [mul_smul_comm]
              exact Submodule.smul_mem _ c hb
          · simp
          · intro a₁ a₂ _ _ ha₁ ha₂
            rw [add_mul]
            exact Submodule.add_mem _ ha₁ ha₂
          · intro c a _ ha
            rw [smul_mul_assoc]
            exact Submodule.smul_mem _ c ha
    let W : Submodule ℚ K := Submodule.span ℚ (Set.range ((↑) : primitiveRoots n K → K))
    have hset_eq : {y : K | IsPrimitiveRoot y (n : ℕ)} =
        Set.range ((↑) : primitiveRoots n K → K) := by
      ext y
      simp [mem_primitiveRoots n.pos]
    have hroot_mem : ∀ x : K, x ^ (n : ℕ) = 1 → x ∈ W := by
      intro x hx
      have h := hspan_div n dvd_rfl x hx
      rw [hset_eq] at h
      exact h
    have hone_mem : (1 : K) ∈ W := hroot_mem 1 (one_pow _)
    have hmul_mem : ∀ u ∈ W, ∀ v ∈ W, u * v ∈ W := by
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ∀ v ∈ W, u * v ∈ W) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨⟨y₁, hy₁⟩, rfl⟩ v hv
        have hy₁p : IsPrimitiveRoot y₁ (n : ℕ) := (mem_primitiveRoots n.pos).mp hy₁
        refine Submodule.span_induction (p := fun v _ => y₁ * v ∈ W) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨⟨y₂, hy₂⟩, rfl⟩
          have hy₂p : IsPrimitiveRoot y₂ (n : ℕ) := (mem_primitiveRoots n.pos).mp hy₂
          exact hroot_mem (y₁ * y₂) (by rw [mul_pow, hy₁p.pow_eq_one, hy₂p.pow_eq_one, one_mul])
        · simp
        · intro v₁ v₂ _ _ hv₁ hv₂
          rw [mul_add]
          exact W.add_mem hv₁ hv₂
        · intro c v _ hv
          rw [mul_smul_comm]
          exact W.smul_mem c hv
      · intro v _
        simp
      · intro u₁ u₂ _ _ hu₁ hu₂ v hv
        rw [add_mul]
        exact W.add_mem (hu₁ v hv) (hu₂ v hv)
      · intro c u _ hu v hv
        rw [smul_mul_assoc]
        exact W.smul_mem c (hu v hv)
    let A : Subalgebra ℚ K :=
      { carrier := W
        mul_mem' := fun {a b} ha hb => hmul_mem a ha b hb
        one_mem' := hone_mem
        add_mem' := fun ha hb => W.add_mem ha hb
        zero_mem' := W.zero_mem
        algebraMap_mem' := fun q => by
          rw [Algebra.algebraMap_eq_smul_one]
          exact W.smul_mem q hone_mem }
    have hle : Algebra.adjoin ℚ {b : K | ∃ m ∈ ({n} : Set ℕ+), b ^ (m : ℕ) = 1} ≤ A := by
      refine Algebra.adjoin_le ?_
      rintro b ⟨m, hm, hbm⟩
      rw [Set.mem_singleton_iff] at hm
      subst hm
      exact hroot_mem b hbm
    have htop : (⊤ : Submodule ℚ K) ≤ W := by
      intro x _
      have hx : x ∈ Algebra.adjoin ℚ {b : K | ∃ m ∈ ({n} : Set ℕ+), b ^ (m : ℕ) = 1} :=
        IsCyclotomicExtension.adjoin_roots x
      exact hle hx
    have hcard : Fintype.card (primitiveRoots n K) = Module.finrank ℚ K := by
      rw [Fintype.card_coe, hζ.card_primitiveRoots,
        IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat n.pos)]
    refine ⟨basisOfTopLeSpanOfCardEqFinrank ((↑) : primitiveRoots n K → K) htop hcard, ?_⟩
    exact coe_basisOfTopLeSpanOfCardEqFinrank _ htop hcard
