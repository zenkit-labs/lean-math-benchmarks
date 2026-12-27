import Mathlib

private def totalDeg {d : ℕ} (m : Fin d →₀ ℕ) : ℕ :=
  m.sum (fun _ k => k)

private lemma totalDeg_zero {d : ℕ} : totalDeg (0 : Fin d →₀ ℕ) = 0 := by
  simp [totalDeg]

private lemma totalDeg_single {d : ℕ} (i : Fin d) (k : ℕ) :
    totalDeg (Finsupp.single i k) = k := by
  simp [totalDeg]

private lemma totalDeg_add {d : ℕ} (m₁ m₂ : Fin d →₀ ℕ) :
    totalDeg (m₁ + m₂) = totalDeg m₁ + totalDeg m₂ := by
  classical
  simp only [totalDeg]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma totalDeg_eq_zero_iff {d : ℕ} (m : Fin d →₀ ℕ) :
    totalDeg m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hne
    have hmem : i ∈ m.support := Finsupp.mem_support_iff.mpr hne
    have hle : m i ≤ totalDeg m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    omega
  · rintro rfl; exact totalDeg_zero

private lemma apply_le_totalDeg {d : ℕ} (m : Fin d →₀ ℕ) (i : Fin d) :
    m i ≤ totalDeg m := by
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.not_mem_support_iff.mp hi]; exact Nat.zero_le _

private lemma totalDeg_eq_one_iff {d : ℕ} (m : Fin d →₀ ℕ) :
    totalDeg m = 1 ↔ ∃ i : Fin d, m = Finsupp.single i 1 := by
  constructor
  · intro h
    have hne : m ≠ 0 := fun h0 => by rw [h0, totalDeg_zero] at h; omega
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
    have hi_mem : i ∈ m.support := Finsupp.mem_support_iff.mpr hi
    have hmi_pos : 0 < m i := Nat.pos_of_ne_zero (by simpa using hi)
    have hle : m i ≤ 1 := h ▸ apply_le_totalDeg m i
    have hmi : m i = 1 := by omega
    refine ⟨i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp [hmi]
    · simp only [Finsupp.single_eq_of_ne (Ne.symm hji)]
      by_contra hne'
      have hmj_pos : 0 < m j := Nat.pos_of_ne_zero hne'
      have hj_mem : j ∈ m.support := Finsupp.mem_support_iff.mpr hne'
      have hsub : ({i, j} : Finset (Fin d)) ⊆ m.support := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_le : ∑ x ∈ ({i, j} : Finset (Fin d)), m x ≤ totalDeg m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hji)] at hsum_le
      omega
  · rintro ⟨i, rfl⟩; exact totalDeg_single i 1

private def varIdeal (R : Type) [CommRing R] (d : ℕ) : Ideal (MvPolynomial (Fin d) R) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R))

private lemma coeff_zero_of_mem_varIdeal {R : Type} [CommRing R] {d : ℕ}
    {q : MvPolynomial (Fin d) R} (hq : q ∈ varIdeal R d) :
    MvPolynomial.coeff 0 q = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨i, rfl⟩
    rw [MvPolynomial.coeff_X']
    split_ifs with h
    · exfalso
      have := congrArg (fun f : Fin d →₀ ℕ => f i) h
      simp at this
    · rfl
  · simp
  · intro x y _ _ hx hy; rw [MvPolynomial.coeff_add, hx, hy, add_zero]
  · intro r x _ hx
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero (fun p hp => ?_)
    have h0 : p.1 + p.2 = 0 := Finset.mem_antidiagonal.mp hp
    have hp2 : p.2 = 0 := (add_eq_zero.mp h0).2
    rw [hp2, hx, mul_zero]

private lemma mem_varIdeal_pow_iff {R : Type} [CommRing R] {d : ℕ} (n : ℕ)
    (p : MvPolynomial (Fin d) R) :
    p ∈ (varIdeal R d) ^ n ↔ ∀ m : Fin d →₀ ℕ, totalDeg m < n → MvPolynomial.coeff m p = 0 := by
  constructor
  · intro hp
    induction n generalizing p with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
    | succ n ih =>
      rw [pow_succ] at hp
      refine Submodule.mul_induction_on hp ?_ ?_
      · intro a ha b hb m hm
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
        have hdeg : totalDeg x.1 + totalDeg x.2 = totalDeg m := by
          rw [← totalDeg_add, hsum]
        by_cases hx2 : x.2 = 0
        · rw [hx2, coeff_zero_of_mem_varIdeal hb, mul_zero]
        · have hx2_pos : 0 < totalDeg x.2 :=
            Nat.pos_of_ne_zero (fun h0 => hx2 ((totalDeg_eq_zero_iff x.2).mp h0))
          have hx1_lt : totalDeg x.1 < n := by omega
          rw [ih a ha x.1 hx1_lt, zero_mul]
      · intro a b ha hb m hm
        rw [MvPolynomial.coeff_add, ha m hm, hb m hm, add_zero]
  · intro h
    rw [MvPolynomial.as_sum p]
    refine Ideal.sum_mem _ (fun m hm => ?_)
    have hdeg_ge : n ≤ totalDeg m := by
      by_contra hlt
      push_neg at hlt
      exact (MvPolynomial.mem_support_iff.mp hm) (h m hlt)
    rw [MvPolynomial.monomial_eq]
    refine Ideal.mul_mem_left _ _ ?_
    have hprod_mem : ∀ (t : Finset (Fin d)),
        (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ (m i)) ∈
          (varIdeal R d) ^ (∑ i ∈ t, m i) := by
      intro t
      classical
      refine Finset.induction_on t ?_ ?_
      · simp
      · intro i t hit ih
        rw [Finset.prod_insert hit, Finset.sum_insert hit, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range.mpr ⟨i, rfl⟩)) (m i)) ih
    have hpow_le : (varIdeal R d) ^ totalDeg m ≤ (varIdeal R d) ^ n :=
      Ideal.pow_le_pow_right hdeg_ge
    exact hpow_le (hprod_mem m.support)

private noncomputable def degLtFinset (d n : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Fintype.piFinset (fun _ : Fin d => Finset.range n)).image
    (fun f => Finsupp.equivFunOnFinite.symm f)).filter (fun m => totalDeg m < n)

private lemma mem_degLtFinset {d n : ℕ} (m : Fin d →₀ ℕ) :
    m ∈ degLtFinset d n ↔ totalDeg m < n := by
  classical
  simp only [degLtFinset, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hlt
  refine ⟨fun i => m i, fun i => lt_of_le_of_lt (apply_le_totalDeg m i) hlt, ?_⟩
  ext i
  simp

private noncomputable def truncDeg {R : Type} [CommRing R] {d : ℕ} (n : ℕ)
    (F : MvPowerSeries (Fin d) R) : MvPolynomial (Fin d) R :=
  ∑ m ∈ degLtFinset d n, MvPolynomial.monomial m (MvPowerSeries.coeff R m F)

private lemma coeff_truncDeg {R : Type} [CommRing R] {d : ℕ} (n : ℕ)
    (F : MvPowerSeries (Fin d) R) (m : Fin d →₀ ℕ) :
    MvPolynomial.coeff m (truncDeg n F) =
      if totalDeg m < n then MvPowerSeries.coeff R m F else 0 := by
  classical
  simp only [truncDeg, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((mem_degLtFinset m).mp h1) h2
  · exact absurd ((mem_degLtFinset m).mpr h2) h1
  · rfl

private noncomputable def adicCompletionVarIdealEquiv (R : Type) [CommRing R] (d : ℕ) :
    MvPowerSeries (Fin d) R ≃ₐ[R] AdicCompletion (varIdeal R d) (MvPolynomial (Fin d) R) := by
  classical
  let J := varIdeal R d
  let P := MvPolynomial (Fin d) R
  have hcompat : ∀ (F : MvPowerSeries (Fin d) R) {m n : ℕ} (hmn : m ≤ n),
      AdicCompletion.transitionMap J P hmn
        (Ideal.Quotient.mk (J ^ n • ⊤ : Ideal P) (truncDeg n F)) =
      Ideal.Quotient.mk (J ^ m • ⊤ : Ideal P) (truncDeg m F) := by
    intro F m n hmn
    change Ideal.Quotient.mk (J ^ m • ⊤ : Ideal P) (truncDeg n F) =
      Ideal.Quotient.mk (J ^ m • ⊤ : Ideal P) (truncDeg m F)
    rw [Ideal.Quotient.eq]
    simp only [smul_eq_mul, Ideal.mul_top]
    rw [mem_varIdeal_pow_iff]
    intro k hk
    rw [MvPolynomial.coeff_sub, coeff_truncDeg, coeff_truncDeg,
      if_pos (lt_of_lt_of_le hk hmn), if_pos hk, sub_self]
  let fromPS : MvPowerSeries (Fin d) R → AdicCompletion J P :=
    fun F => ⟨fun n => Ideal.Quotient.mk (J ^ n • ⊤ : Ideal P) (truncDeg n F),
      fun {m n} hmn => hcompat F hmn⟩
  let toPS : AdicCompletion J P → MvPowerSeries (Fin d) R :=
    fun a m => MvPolynomial.coeff m
      (Classical.choose (Ideal.Quotient.mk_surjective (a.val (totalDeg m + 1))))
  have htoPS_eq : ∀ (a : AdicCompletion J P) (m : Fin d →₀ ℕ) (p : P),
      Ideal.Quotient.mk (J ^ (totalDeg m + 1) • ⊤ : Ideal P) p = a.val (totalDeg m + 1) →
      MvPowerSeries.coeff R m (toPS a) = MvPolynomial.coeff m p := by
    intro a m p hp
    change MvPolynomial.coeff m (Classical.choose (Ideal.Quotient.mk_surjective (a.val (totalDeg m + 1)))) =
      MvPolynomial.coeff m p
    have hspec := Classical.choose_spec (Ideal.Quotient.mk_surjective (a.val (totalDeg m + 1)))
    have hsub : Classical.choose (Ideal.Quotient.mk_surjective (a.val (totalDeg m + 1))) - p ∈ J ^ (totalDeg m + 1) := by
      have heq : Ideal.Quotient.mk (J ^ (totalDeg m + 1) • ⊤ : Ideal P)
          (Classical.choose (Ideal.Quotient.mk_surjective (a.val (totalDeg m + 1)))) =
          Ideal.Quotient.mk (J ^ (totalDeg m + 1) • ⊤ : Ideal P) p := hspec.trans hp.symm
      rw [Ideal.Quotient.eq] at heq
      simpa [smul_eq_mul, Ideal.mul_top] using heq
    have h0 := (mem_varIdeal_pow_iff (totalDeg m + 1) _).mp hsub m (Nat.lt_succ_self _)
    rw [MvPolynomial.coeff_sub, sub_eq_zero] at h0
    exact h0
  refine
    { toFun := fromPS
      invFun := toPS
      left_inv := fun F => by
        apply MvPowerSeries.ext
        intro m
        rw [htoPS_eq (fromPS F) m (truncDeg (totalDeg m + 1) F) rfl, coeff_truncDeg,
          if_pos (Nat.lt_succ_self _)]
      right_inv := fun a => by
        apply AdicCompletion.ext
        intro n
        obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (a.val n)
        change Ideal.Quotient.mk (J ^ n • ⊤ : Ideal P) (truncDeg n (toPS a)) = a.val n
        rw [← hp, Ideal.Quotient.eq]
        simp only [smul_eq_mul, Ideal.mul_top]
        rw [mem_varIdeal_pow_iff]
        intro m hm
        rw [MvPolynomial.coeff_sub, coeff_truncDeg, if_pos hm]
        have hle : totalDeg m + 1 ≤ n := hm
        have htr : Ideal.Quotient.mk (J ^ (totalDeg m + 1) • ⊤ : Ideal P) p = a.val (totalDeg m + 1) := by
          have := a.property hle
          rw [← hp] at this
          exact this
        rw [htoPS_eq a m p htr, sub_self]
      map_mul' := fun F G => by
        apply AdicCompletion.ext
        intro n
        change Ideal.Quotient.mk (J ^ n • ⊤ : Ideal P) (truncDeg n (F * G)) =
          Ideal.Quotient.mk (J ^ n • ⊤ : Ideal P) (truncDeg n F) *
          Ideal.Quotient.mk (J ^ n • ⊤ : Ideal P) (truncDeg n G)
        rw [← map_mul, Ideal.Quotient.eq]
        simp only [smul_eq_mul, Ideal.mul_top]
        rw [mem_varIdeal_pow_iff]
        intro m hm
        rw [MvPolynomial.coeff_sub, coeff_truncDeg, if_pos hm,
          MvPowerSeries.coeff_mul, MvPolynomial.coeff_mul, sub_eq_zero]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
        have hdeg : totalDeg x.1 + totalDeg x.2 = totalDeg m := by rw [← totalDeg_add, hsum]
        rw [coeff_truncDeg, coeff_truncDeg, if_pos (by omega), if_pos (by omega)]
      map_add' := fun F G => by
        apply AdicCompletion.ext
        intro n
        change Ideal.Quotient.mk (J ^ n • ⊤ : Ideal P) (truncDeg n (F + G)) =
          Ideal.Quotient.mk (J ^ n • ⊤ : Ideal P) (truncDeg n F) +
          Ideal.Quotient.mk (J ^ n • ⊤ : Ideal P) (truncDeg n G)
        rw [← map_add, Ideal.Quotient.eq]
        simp only [smul_eq_mul, Ideal.mul_top]
        rw [mem_varIdeal_pow_iff]
        intro m hm
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
          coeff_truncDeg, coeff_truncDeg, coeff_truncDeg, if_pos hm, if_pos hm, if_pos hm,
          map_add, sub_self]
      commutes' := fun r => by
        apply AdicCompletion.ext
        intro n
        change Ideal.Quotient.mk (J ^ n • ⊤ : Ideal P) (truncDeg n (MvPowerSeries.C (Fin d) R r)) =
          Ideal.Quotient.mk (J ^ n • ⊤ : Ideal P) (MvPolynomial.C r)
        rw [Ideal.Quotient.eq]
        simp only [smul_eq_mul, Ideal.mul_top]
        rw [mem_varIdeal_pow_iff]
        intro m hm
        rw [MvPolynomial.coeff_sub, coeff_truncDeg, if_pos hm, MvPowerSeries.coeff_C,
          MvPolynomial.coeff_C]
        by_cases h0 : m = 0
        · subst h0; simp
        · simp [h0, Ne.symm h0] }

private lemma fg_cotangent_of_finiteType {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] (σ : S →+* R)
    (h : Function.LeftInverse σ (algebraMap R S)) :
    Module.Finite R σ.ker.Cotangent := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := S)
  let s' : Finset S := s.image (fun x => x - algebraMap R S (σ x))
  let J0 : Ideal S := Ideal.span (s' : Set S)
  have hsub_all : ∀ a : S, a - algebraMap R S (σ a) ∈ J0 := by
    let A0 : Subalgebra R S :=
      { carrier := {a : S | a - algebraMap R S (σ a) ∈ J0}
        mul_mem' := fun {a b} ha hb => by
          have hid : a * b - algebraMap R S (σ (a * b)) =
              (a - algebraMap R S (σ a)) * b + algebraMap R S (σ a) * (b - algebraMap R S (σ b)) := by
            rw [map_mul, map_mul]; ring
          rw [Set.mem_setOf_eq, hid]
          exact J0.add_mem (J0.mul_mem_right b ha) (J0.mul_mem_left _ hb)
        one_mem' := by simp [Set.mem_setOf_eq]
        add_mem' := fun {a b} ha hb => by
          have hid : (a + b) - algebraMap R S (σ (a + b)) =
              (a - algebraMap R S (σ a)) + (b - algebraMap R S (σ b)) := by
            rw [map_add, map_add]; ring
          rw [Set.mem_setOf_eq, hid]
          exact J0.add_mem ha hb
        zero_mem' := by simp [Set.mem_setOf_eq]
        algebraMap_mem' := fun r => by simp [Set.mem_setOf_eq, h r] }
    have htop : A0 = ⊤ := by
      rw [eq_top_iff, ← hs, Algebra.adjoin_le_iff]
      intro x hx
      exact Ideal.subset_span (Finset.mem_image_of_mem _ hx)
    intro a
    exact show a ∈ A0 from htop ▸ trivial
  have hmem_ker : ∀ y ∈ s', y ∈ RingHom.ker σ := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    rw [RingHom.mem_ker, map_sub, h (σ x), sub_self]
  have hker_eq : RingHom.ker σ = J0 := by
    refine le_antisymm (fun a ha => ?_) (Ideal.span_le.mpr (fun y hy => hmem_ker y hy))
    have h0 : σ a = 0 := ha
    simpa [h0] using hsub_all a
  let gens : Finset (RingHom.ker σ).Cotangent :=
    s'.attach.image (fun y => (RingHom.ker σ).toCotangent ⟨y.1, hmem_ker y.1 y.2⟩)
  refine ⟨⟨gens, ?_⟩⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨a, ha⟩, rfl⟩ := (RingHom.ker σ).toCotangent_surjective z
  have haJ0 : a ∈ J0 := hker_eq ▸ ha
  have hspan : ∀ b (hb : b ∈ J0), (RingHom.ker σ).toCotangent ⟨b, hker_eq.symm ▸ hb⟩ ∈
      Submodule.span R (gens : Set (RingHom.ker σ).Cotangent) := by
    intro b hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · intro y hy
      exact Submodule.subset_span (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
    · exact Submodule.zero_mem _
    · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂
      have hadd : (RingHom.ker σ).toCotangent ⟨x₁ + x₂, hker_eq.symm ▸ J0.add_mem hx₁ hx₂⟩ =
          (RingHom.ker σ).toCotangent ⟨x₁, hker_eq.symm ▸ hx₁⟩ +
          (RingHom.ker σ).toCotangent ⟨x₂, hker_eq.symm ▸ hx₂⟩ :=
        map_add (RingHom.ker σ).toCotangent ⟨x₁, hker_eq.symm ▸ hx₁⟩ ⟨x₂, hker_eq.symm ▸ hx₂⟩
      rw [hadd]
      exact Submodule.add_mem _ ih₁ ih₂
    · intro c x hx ih
      have hdecomp : (RingHom.ker σ).toCotangent ⟨c • x, hker_eq.symm ▸ J0.smul_mem c hx⟩ =
          σ c • (RingHom.ker σ).toCotangent ⟨x, hker_eq.symm ▸ hx⟩ := by
        have hsmul : σ c • (RingHom.ker σ).toCotangent ⟨x, hker_eq.symm ▸ hx⟩ =
            (RingHom.ker σ).toCotangent ⟨algebraMap R S (σ c) * x,
              (RingHom.ker σ).mul_mem_left _ (hker_eq.symm ▸ hx)⟩ := by
          rw [← IsScalarTower.algebraMap_smul S (σ c), ← map_smul]
          rfl
        rw [hsmul, Ideal.toCotangent_eq]
        change c * x - algebraMap R S (σ c) * x ∈ (RingHom.ker σ) ^ 2
        have hid : c * x - algebraMap R S (σ c) * x = (c - algebraMap R S (σ c)) * x := by ring
        rw [hid, pow_two]
        have hker_c : c - algebraMap R S (σ c) ∈ RingHom.ker σ := by
          rw [RingHom.mem_ker, map_sub, h (σ c), sub_self]
        exact Ideal.mul_mem_mul hker_c (hker_eq.symm ▸ hx)
      rw [hdecomp]
      exact Submodule.smul_mem _ _ ih
  exact hspan a haJ0

private lemma ker_factor_isNilpotent {A : Type} [CommRing A] (J : Ideal A) {n : ℕ} (hn : 2 ≤ n)
    (π : (A ⧸ J ^ n) →+* (A ⧸ J ^ 2))
    (hπ : ∀ p : A, π (Ideal.Quotient.mk (J ^ n) p) = Ideal.Quotient.mk (J ^ 2) p) :
    IsNilpotent (RingHom.ker π) := by
  refine ⟨n, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  have hpow_ker : ∀ k : ℕ, ∀ z ∈ (RingHom.ker π) ^ k,
      z ∈ (J ^ (2 * k)).map (Ideal.Quotient.mk (J ^ n)) := by
    intro k
    induction k with
    | zero =>
      intro z _
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [mul_zero, pow_zero, Ideal.one_eq_top]
      exact Ideal.mem_map_of_mem _ trivial
    | succ k ih =>
      intro z hz
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro a ha b hb
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
        have hq2 : q ∈ J ^ 2 := by
          have hb0 : π (Ideal.Quotient.mk (J ^ n) q) = 0 := hb
          rw [hπ q] at hb0
          exact (Ideal.Quotient.eq_zero_iff_mem).mp hb0
        have hprod : a * Ideal.Quotient.mk (J ^ n) q ∈
            (J ^ (2 * k)).map (Ideal.Quotient.mk (J ^ n)) *
            (J ^ 2).map (Ideal.Quotient.mk (J ^ n)) :=
          Ideal.mul_mem_mul (ih a ha) (Ideal.mem_map_of_mem _ hq2)
        rw [← Ideal.map_mul, ← pow_add] at hprod
        have hmul : 2 * k + 2 = 2 * (k + 1) := by omega
        rwa [hmul] at hprod
      · intro a b ha hb; exact Ideal.add_mem _ ha hb
  intro z hz
  rw [Ideal.mem_bot]
  have hmemn : z ∈ (J ^ n).map (Ideal.Quotient.mk (J ^ n)) :=
    Ideal.map_mono (Ideal.pow_le_pow_right (by omega : n ≤ 2 * n)) (hpow_ker n z hz)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmemn
  · rintro _ ⟨p, hp, rfl⟩; exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp
  · rfl
  · intro a b _ _ ha hb; rw [ha, hb, add_zero]
  · intro r a _ ha; rw [smul_eq_mul, ha, mul_zero]

private lemma endomorphism_injective_of_mod_sq {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (J : Ideal A) {n : ℕ}
    (hdecomp : ∀ p : A, ∃ r : R, p - algebraMap R A r ∈ J)
    (π : (A ⧸ J ^ n) →ₐ[R] (A ⧸ J ^ 2))
    (hπ : ∀ p : A, π (Ideal.Quotient.mk (J ^ n) p) = Ideal.Quotient.mk (J ^ 2) p)
    (h_n : (A ⧸ J ^ n) →ₐ[R] (A ⧸ J ^ n))
    (hmod : ∀ a ∈ J, π (h_n (Ideal.Quotient.mk (J ^ n) a)) = Ideal.Quotient.mk (J ^ 2) a) :
    Function.Injective h_n := by
  let mkN : A →+* (A ⧸ J ^ n) := Ideal.Quotient.mk (J ^ n)
  let K : ℕ → Ideal (A ⧸ J ^ n) := fun k => (J ^ k).map mkN
  have hK_mul : ∀ a b : ℕ, K a * K b = K (a + b) := fun a b => by
    simp only [K, pow_add, Ideal.map_mul]
  have hK_mono : ∀ {a b : ℕ}, a ≤ b → K b ≤ K a := fun hab =>
    Ideal.map_mono (Ideal.pow_le_pow_right hab)
  have hJ_diff : ∀ a ∈ J, h_n (mkN a) - mkN a ∈ K 2 := by
    intro a ha
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (h_n (mkN a))
    have hfac := hmod a ha
    rw [← hq, hπ q] at hfac
    have hqsub : q - a ∈ J ^ 2 := (Ideal.Quotient.eq).mp hfac
    rw [← hq, ← map_sub]
    exact Ideal.mem_map_of_mem mkN hqsub
  have h_maps_K1 : ∀ z ∈ K 1, h_n z ∈ K 1 := by
    intro z hz
    rw [show K 1 = J.map mkN by simp [K]] at hz ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, ha, rfl⟩
      have h1 : h_n (mkN a) = (h_n (mkN a) - mkN a) + mkN a := (sub_add_cancel _ _).symm
      rw [h1]
      have hmem2 : h_n (mkN a) - mkN a ∈ K 1 := hK_mono (by omega : 1 ≤ 2) (hJ_diff a ha)
      rw [show K 1 = J.map mkN by simp [K]] at hmem2
      exact Ideal.add_mem _ hmem2 (Ideal.mem_map_of_mem mkN ha)
    · rw [map_zero]; exact Ideal.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
    · intro r x _ hx; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
  have hstep0 : ∀ z : A ⧸ J ^ n, h_n z - z ∈ K 1 := by
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r, hr⟩ := hdecomp p
    let w := mkN (p - algebraMap R A r)
    have hw : w ∈ K 1 := by
      rw [show K 1 = J.map mkN by simp [K]]
      exact Ideal.mem_map_of_mem mkN hr
    have hz_eq : mkN p = algebraMap R (A ⧸ J ^ n) r + w := by
      change mkN p = mkN (algebraMap R A r) + mkN (p - algebraMap R A r)
      rw [← map_add, add_sub_cancel]
    rw [hz_eq, map_add, h_n.commutes, add_sub_add_left_eq_sub]
    exact Ideal.sub_mem _ (h_maps_K1 w hw) hw
  have hstep1 : ∀ z ∈ K 1, h_n z - z ∈ K 2 := by
    intro z hz
    rw [show K 1 = J.map mkN by simp [K]] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, ha, rfl⟩; exact hJ_diff a ha
    · rw [map_zero, sub_self]; exact Ideal.zero_mem _
    · intro x y _ _ hx hy
      have hid : h_n (x + y) - (x + y) = (h_n x - x) + (h_n y - y) := by
        rw [map_add]; abel
      rw [hid]; exact Ideal.add_mem _ hx hy
    · intro c x hx ih
      have hx1 : x ∈ K 1 := by rw [show K 1 = J.map mkN by simp [K]]; exact hx
      have hid : h_n (c * x) - c * x = (h_n c - c) * h_n x + c * (h_n x - x) := by
        rw [map_mul, sub_mul, mul_sub, sub_add_sub_cancel]
      rw [smul_eq_mul, hid]
      refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ c ih)
      have hprod : (h_n c - c) * h_n x ∈ K 1 * K 1 := Ideal.mul_mem_mul (hstep0 c) (h_maps_K1 x hx1)
      rw [hK_mul] at hprod
      exact hprod
  have hstep : ∀ (k : ℕ), ∀ z ∈ K k, h_n z - z ∈ K (k + 1) := by
    intro k
    induction k with
    | zero => intro z _; exact hstep0 z
    | succ k ih =>
      intro z hz
      rw [← hK_mul k 1] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro a ha b hb
        have hid : h_n (a * b) - a * b = (h_n a - a) * h_n b + a * (h_n b - b) := by
          rw [map_mul, sub_mul, mul_sub, sub_add_sub_cancel]
        rw [hid]
        have h1 : (h_n a - a) * h_n b ∈ K (k + 1) * K 1 :=
          Ideal.mul_mem_mul (ih a ha) (h_maps_K1 b hb)
        have h2 : a * (h_n b - b) ∈ K k * K 2 :=
          Ideal.mul_mem_mul ha (hstep1 b hb)
        rw [hK_mul] at h1 h2
        have hadd2 : k + 2 = k + 1 + 1 := by omega
        rw [hadd2] at h2
        exact Ideal.add_mem _ h1 h2
      · intro a b ha hb
        have hid : h_n (a + b) - (a + b) = (h_n a - a) + (h_n b - b) := by
          rw [map_add]; abel
        rw [hid]; exact Ideal.add_mem _ ha hb
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hmem_all : ∀ k : ℕ, z ∈ K k := by
    intro k
    induction k with
    | zero =>
      simp only [K, pow_zero, Ideal.one_eq_top]
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.mem_map_of_mem mkN trivial
    | succ k ih =>
      have hdiff := hstep k z ih
      rw [hz, zero_sub] at hdiff
      exact (Submodule.neg_mem_iff (K (k + 1))).mp hdiff
  have hzn : z ∈ K n := hmem_all n
  have hKn_bot : K n = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Ideal.mem_bot]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨p, hp, rfl⟩
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp
    · rfl
    · intro x y _ _ hx hy; rw [hx, hy, add_zero]
    · intro r x _ hx; rw [smul_eq_mul, hx, mul_zero]
  rw [hKn_bot] at hzn
  exact hzn

private lemma map_pow_eq_zero_of_maps_ideal {S A : Type} [CommRing S] [CommRing A]
    (I : Ideal S) (J : Ideal A) (n : ℕ) (gn : S →+* A ⧸ J ^ n)
    (hgn : ∀ a ∈ I, gn a ∈ J.map (Ideal.Quotient.mk (J ^ n))) :
    ∀ a ∈ I ^ n, gn a = 0 := by
  have hgn_pow : ∀ k : ℕ, ∀ a ∈ I ^ k, gn a ∈ (J ^ k).map (Ideal.Quotient.mk (J ^ n)) := by
    intro k
    induction k with
    | zero =>
      intro a _
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (gn a)
      rw [← hp, pow_zero, Ideal.one_eq_top]
      exact Ideal.mem_map_of_mem _ trivial
    | succ k ih =>
      intro a ha
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro u hu v hv
        rw [map_mul]
        have hprod := Ideal.mul_mem_mul (ih u hu) (hgn v hv)
        rwa [← Ideal.map_mul, ← pow_succ] at hprod
      · intro u v hu hv
        rw [map_add]
        exact Ideal.add_mem _ hu hv
  intro a ha
  have hmem := hgn_pow n a ha
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨p, hp, rfl⟩; exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp
  · rfl
  · intro x y _ _ hx hy; rw [hx, hy, add_zero]
  · intro r x _ hx; rw [smul_eq_mul, hx, mul_zero]

private noncomputable def adicCompletionEquivOfQuotientEquiv
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (J : Ideal A) (I : Ideal B) (f : A →ₐ[R] B)
    (hf_pow : ∀ (n : ℕ) (p : A), p ∈ J ^ n → f p ∈ I ^ n)
    (hf_bij : ∀ n : ℕ, Function.Bijective
      (Ideal.Quotient.liftₐ (J ^ n) ((Ideal.Quotient.mkₐ R (I ^ n)).comp f) (fun p hp => by
        change Ideal.Quotient.mk (I ^ n) (f p) = 0
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hf_pow n p hp)))) :
    AdicCompletion J A ≃ₐ[R] AdicCompletion I B := by
  let f_n : ∀ n : ℕ, (A ⧸ J ^ n) →ₐ[R] (B ⧸ I ^ n) := fun n =>
    Ideal.Quotient.liftₐ (J ^ n) ((Ideal.Quotient.mkₐ R (I ^ n)).comp f) (fun p hp => by
      change Ideal.Quotient.mk (I ^ n) (f p) = 0
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hf_pow n p hp))
  let eqA : ∀ n : ℕ, (A ⧸ (J ^ n • ⊤ : Ideal A)) ≃ₐ[R] (A ⧸ J ^ n) := fun n =>
    Ideal.quotientEquivAlgOfEq R (by rw [smul_eq_mul, Ideal.mul_top])
  let eqB : ∀ n : ℕ, (B ⧸ (I ^ n • ⊤ : Ideal B)) ≃ₐ[R] (B ⧸ I ^ n) := fun n =>
    Ideal.quotientEquivAlgOfEq R (by rw [smul_eq_mul, Ideal.mul_top])
  let e_n : ∀ n : ℕ, (A ⧸ (J ^ n • ⊤ : Ideal A)) ≃ₐ[R] (B ⧸ (I ^ n • ⊤ : Ideal B)) := fun n =>
    (eqA n).trans ((AlgEquiv.ofBijective (f_n n) (hf_bij n)).trans (eqB n).symm)
  have he_compat : ∀ {m n : ℕ} (hmn : m ≤ n) (x : A ⧸ (J ^ n • ⊤ : Ideal A)),
      AdicCompletion.transitionMap I B hmn (e_n n x) =
      e_n m (AdicCompletion.transitionMap J A hmn x) := by
    intro m n hmn x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have he_symm_compat : ∀ {m n : ℕ} (hmn : m ≤ n) (y : B ⧸ (I ^ n • ⊤ : Ideal B)),
      AdicCompletion.transitionMap J A hmn ((e_n n).symm y) =
      (e_n m).symm (AdicCompletion.transitionMap I B hmn y) := by
    intro m n hmn y
    apply (e_n m).injective
    rw [AlgEquiv.apply_symm_apply, ← he_compat hmn, AlgEquiv.apply_symm_apply]
  exact
    { toFun := fun a => ⟨fun n => e_n n (a.val n), fun {m n} hmn => by
        rw [he_compat hmn, a.property hmn]⟩
      invFun := fun b => ⟨fun n => (e_n n).symm (b.val n), fun {m n} hmn => by
        rw [he_symm_compat hmn, b.property hmn]⟩
      left_inv := fun a => AdicCompletion.ext (fun n => (e_n n).symm_apply_apply (a.val n))
      right_inv := fun b => AdicCompletion.ext (fun n => (e_n n).apply_symm_apply (b.val n))
      map_mul' := fun a₁ a₂ => AdicCompletion.ext (fun n => map_mul (e_n n) (a₁.val n) (a₂.val n))
      map_add' := fun a₁ a₂ => AdicCompletion.ext (fun n => map_add (e_n n) (a₁.val n) (a₂.val n))
      commutes' := fun r => AdicCompletion.ext (fun n => (e_n n).commutes r) }

private lemma aeval_maps_pow (R : Type) {S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal S) {d : ℕ} (x : Fin d → I) :
    ∀ (n : ℕ) (p : MvPolynomial (Fin d) R),
      p ∈ (varIdeal R d) ^ n → MvPolynomial.aeval (fun i => (x i : S)) p ∈ I ^ n := by
  let f : MvPolynomial (Fin d) R →ₐ[R] S := MvPolynomial.aeval (fun i => (x i : S))
  have hf_J : ∀ p ∈ varIdeal R d, f p ∈ I := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, rfl⟩; rw [MvPolynomial.aeval_X]; exact (x i).2
    · rw [map_zero]; exact I.zero_mem
    · intro a b _ _ ha hb; rw [map_add]; exact I.add_mem ha hb
    · intro r a _ ha; rw [smul_eq_mul, map_mul]; exact I.mul_mem_left _ ha
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp ⊢
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb; rw [map_mul]; exact Ideal.mul_mem_mul (ih a ha) (hf_J b hb)
    · intro a b ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb

private lemma sigma_comp_aeval {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (σ : S →+* R) (h : Function.LeftInverse σ (algebraMap R S))
    {d : ℕ} (x : Fin d → RingHom.ker σ) (p : MvPolynomial (Fin d) R) :
    σ (MvPolynomial.aeval (fun i => (x i : S)) p) = MvPolynomial.coeff 0 p := by
  let f : MvPolynomial (Fin d) R →ₐ[R] S := MvPolynomial.aeval (fun i => (x i : S))
  induction p using MvPolynomial.induction_on with
  | h_C r =>
    have hfC : f (MvPolynomial.C r) = algebraMap R S r := f.commutes r
    change σ (f (MvPolynomial.C r)) = MvPolynomial.coeff 0 (MvPolynomial.C r)
    rw [hfC, h r, MvPolynomial.coeff_C]
    simp
  | h_add p q hp hq =>
    change σ (f (p + q)) = MvPolynomial.coeff 0 (p + q)
    rw [map_add, map_add, MvPolynomial.coeff_add]
    exact congrArg₂ (· + ·) hp hq
  | h_X p i _ =>
    change σ (f (p * MvPolynomial.X i)) = MvPolynomial.coeff 0 (p * MvPolynomial.X i)
    rw [map_mul, map_mul, MvPolynomial.aeval_X, show σ (x i : S) = 0 from (x i).2, mul_zero]
    symm
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero (fun pair hpair => ?_)
    have h0 : pair.1 + pair.2 = 0 := Finset.mem_antidiagonal.mp hpair
    have hp2 : pair.2 = 0 := (add_eq_zero.mp h0).2
    rw [hp2, MvPolynomial.coeff_X']
    split_ifs with heq
    · exfalso
      have := congrArg (fun g : Fin d →₀ ℕ => g i) heq
      simp at this
    · rw [mul_zero]

private lemma aeval_quotient_surjective {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (σ : S →+* R) (h : Function.LeftInverse σ (algebraMap R S))
    {d : ℕ} (b : Basis (Fin d) R (RingHom.ker σ).Cotangent)
    (x : Fin d → RingHom.ker σ) (hx : ∀ i : Fin d, (RingHom.ker σ).toCotangent (x i) = b i)
    (n : ℕ) :
    Function.Surjective
      (Ideal.Quotient.liftₐ ((varIdeal R d) ^ n)
        ((Ideal.Quotient.mkₐ R ((RingHom.ker σ) ^ n)).comp
          (MvPolynomial.aeval (fun i => (x i : S))))
        (fun p hp => by
          change Ideal.Quotient.mk ((RingHom.ker σ) ^ n) (MvPolynomial.aeval (fun i => (x i : S)) p) = 0
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr (aeval_maps_pow R (RingHom.ker σ) x n p hp))) := by
  classical
  let I : Ideal S := RingHom.ker σ
  let P := MvPolynomial (Fin d) R
  let J : Ideal P := varIdeal R d
  let f : P →ₐ[R] S := MvPolynomial.aeval (fun i => (x i : S))
  have hf_maps_pow := aeval_maps_pow R I x
  have hf_maps_J : ∀ p ∈ J, f p ∈ I := fun p hp => by
    simpa [pow_one] using hf_maps_pow 1 p (by simpa [pow_one] using hp)
  have hf_step1 : ∀ a ∈ I, ∃ p ∈ J, a - f p ∈ I ^ 2 := by
    intro a ha
    let c : Fin d → R := fun i => b.repr (I.toCotangent ⟨a, ha⟩) i
    let p : P := ∑ i : Fin d, MvPolynomial.C (c i) * MvPolynomial.X i
    refine ⟨p, Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)), ?_⟩
    have hfp : f p = ∑ i : Fin d, algebraMap R S (c i) * (x i : S) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_mul, MvPolynomial.aeval_X]
      congr 1
      exact f.commutes (c i)
    have hcot : I.toCotangent ⟨a, ha⟩ =
        I.toCotangent ⟨f p, hf_maps_J p (Ideal.sum_mem _ (fun i _ =>
          Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)))⟩ := by
      have hdecomp : I.toCotangent ⟨a, ha⟩ = ∑ i : Fin d, c i • b i := by
        simpa [c, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using
          (b.linearCombination_repr (I.toCotangent ⟨a, ha⟩)).symm
      rw [hdecomp]
      have hsum_cot : ∑ i : Fin d, c i • b i =
          I.toCotangent (∑ i : Fin d, algebraMap R S (c i) • x i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul, IsScalarTower.algebraMap_smul, hx i]
      rw [hsum_cot]
      congr 1
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      exact hfp.symm
    exact (I.toCotangent_eq).mp hcot
  have hf_stepn : ∀ (k : ℕ), ∀ a ∈ I ^ k, ∃ p ∈ J ^ k, a - f p ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro a _
      refine ⟨MvPolynomial.C (σ a), by simp, ?_⟩
      rw [pow_one]
      have hfC : f (MvPolynomial.C (σ a)) = algebraMap R S (σ a) := f.commutes (σ a)
      rw [hfC]
      change σ (a - algebraMap R S (σ a)) = 0
      rw [map_sub, h (σ a), sub_self]
    | succ k ih =>
      intro a ha
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro u hu v hv
        obtain ⟨p, hp, hup⟩ := ih u hu
        obtain ⟨q, hq, hvq⟩ := hf_step1 v hv
        refine ⟨p * q, by rw [pow_succ]; exact Ideal.mul_mem_mul hp hq, ?_⟩
        have hid : u * v - f (p * q) = (u - f p) * v + f p * (v - f q) := by
          rw [map_mul]; ring
        rw [hid]
        have h1 : (u - f p) * v ∈ I ^ (k + 1 + 1) := by
          rw [pow_succ]; exact Ideal.mul_mem_mul hup hv
        have h2 : f p * (v - f q) ∈ I ^ (k + 1 + 1) := by
          have : I ^ k * I ^ 2 = I ^ (k + 2) := by rw [← pow_add]
          rw [show k + 1 + 1 = k + 2 by omega, ← this]
          exact Ideal.mul_mem_mul (hf_maps_pow k p hp) hvq
        exact Ideal.add_mem _ h1 h2
      · rintro u₁ u₂ ⟨p₁, hp₁, hu₁⟩ ⟨p₂, hp₂, hu₂⟩
        refine ⟨p₁ + p₂, Ideal.add_mem _ hp₁ hp₂, ?_⟩
        have hid : (u₁ + u₂) - f (p₁ + p₂) = (u₁ - f p₁) + (u₂ - f p₂) := by rw [map_add]; ring
        rw [hid]; exact Ideal.add_mem _ hu₁ hu₂
  intro y
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hex : ∀ k : ℕ, ∃ p : P, s - f p ∈ I ^ k := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨q, _, hq⟩ := hf_stepn k (s - f p) hp
      refine ⟨p + q, ?_⟩
      have hid : s - f (p + q) = (s - f p) - f q := by rw [map_add]; ring
      rw [hid]; exact hq
  obtain ⟨p, hp⟩ := hex n
  refine ⟨Ideal.Quotient.mk (J ^ n) p, ?_⟩
  change Ideal.Quotient.mk (I ^ n) (f p) = Ideal.Quotient.mk (I ^ n) s
  rw [Ideal.Quotient.eq]
  simpa using (Submodule.neg_mem_iff (I ^ n)).mpr hp

private lemma aeval_quotient_two_injective {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (σ : S →+* R) (h : Function.LeftInverse σ (algebraMap R S))
    {d : ℕ} (b : Basis (Fin d) R (RingHom.ker σ).Cotangent)
    (x : Fin d → RingHom.ker σ) (hx : ∀ i : Fin d, (RingHom.ker σ).toCotangent (x i) = b i) :
    Function.Injective
      (Ideal.Quotient.liftₐ ((varIdeal R d) ^ 2)
        ((Ideal.Quotient.mkₐ R ((RingHom.ker σ) ^ 2)).comp
          (MvPolynomial.aeval (fun i => (x i : S))))
        (fun p hp => by
          change Ideal.Quotient.mk ((RingHom.ker σ) ^ 2) (MvPolynomial.aeval (fun i => (x i : S)) p) = 0
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr (aeval_maps_pow R (RingHom.ker σ) x 2 p hp))) := by
  classical
  let I : Ideal S := RingHom.ker σ
  let P := MvPolynomial (Fin d) R
  let J : Ideal P := varIdeal R d
  let f : P →ₐ[R] S := MvPolynomial.aeval (fun i => (x i : S))
  have hf_maps_pow := aeval_maps_pow R I x
  have hσf := sigma_comp_aeval σ h x
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hfp2 : f p ∈ I ^ 2 := (Ideal.Quotient.eq_zero_iff_mem).mp hz
  have hfp1 : f p ∈ I := Ideal.pow_le_self two_ne_zero hfp2
  have hcoeff0 : MvPolynomial.coeff 0 p = 0 := by rw [← hσf p]; exact hfp1
  let c : Fin d → R := fun i => MvPolynomial.coeff (Finsupp.single i 1) p
  let p_lin : P := ∑ i : Fin d, MvPolynomial.C (c i) * MvPolynomial.X i
  have hr : p - p_lin ∈ J ^ 2 := by
    rw [mem_varIdeal_pow_iff]
    intro m hm
    rw [MvPolynomial.coeff_sub]
    have hdeg01 : totalDeg m = 0 ∨ totalDeg m = 1 := by omega
    rcases hdeg01 with h0 | h1
    · have hm0 : m = 0 := (totalDeg_eq_zero_iff m).mp h0
      subst hm0
      rw [hcoeff0, zero_sub, neg_eq_zero]
      exact coeff_zero_of_mem_varIdeal (Ideal.sum_mem _ (fun i _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)))
    · obtain ⟨i, rfl⟩ := (totalDeg_eq_one_iff m).mp h1
      have hlin_coeff : MvPolynomial.coeff (Finsupp.single i 1) p_lin = c i := by
        dsimp only [p_lin]
        rw [← MvPolynomial.lcoeff_apply, map_sum]
        simp only [MvPolynomial.lcoeff_apply]
        rw [Finset.sum_eq_single i]
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_pos rfl, mul_one]
        · intro j _ hji
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
          have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
            intro heq
            have := congrArg (fun g : Fin d →₀ ℕ => g j) heq
            simp [Finsupp.single_eq_of_ne (Ne.symm hji)] at this
          rw [if_neg hne, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hlin_coeff]; exact sub_self _
  have hf_lin : f p_lin ∈ I ^ 2 := by
    have hid : f p_lin = f p - f (p - p_lin) := by rw [map_sub]; ring
    rw [hid]
    exact Ideal.sub_mem _ hfp2 (hf_maps_pow 2 _ hr)
  have hsum0 : ∑ i : Fin d, c i • b i = 0 := by
    have hsum_eq : ∑ i : Fin d, c i • b i =
        I.toCotangent ⟨f p_lin, Ideal.pow_le_self two_ne_zero hf_lin⟩ := by
      have h1 : ∑ i : Fin d, c i • b i =
          I.toCotangent (∑ i : Fin d, algebraMap R S (c i) • x i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i _ => by
          rw [map_smul, IsScalarTower.algebraMap_smul, hx i])
      rw [h1]
      congr 1
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      dsimp only [p_lin]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_mul, MvPolynomial.aeval_X]
      change algebraMap R S (c i) * (x i : S) = f (MvPolynomial.C (c i)) * (x i : S)
      rw [← MvPolynomial.algebraMap_eq, f.commutes (c i)]
    rw [hsum_eq, Ideal.toCotangent_eq_zero]
    exact hf_lin
  have hc0 : ∀ i : Fin d, c i = 0 := by
    have hlin := b.linearIndependent
    have hrepr : (Finsupp.equivFunOnFinite.symm c) = 0 := by
      rw [linearIndependent_iff] at hlin
      apply hlin
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hsum0
    intro i
    have := congrArg (fun g : Fin d →₀ R => g i) hrepr
    simpa using this
  have hp_lin0 : p_lin = 0 := by simp [p_lin, hc0]
  rw [hp_lin0, sub_zero] at hr
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr hr

private lemma aeval_quotient_injective {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FormallySmooth R S]
    (σ : S →+* R) (h : Function.LeftInverse σ (algebraMap R S))
    {d : ℕ} (b : Basis (Fin d) R (RingHom.ker σ).Cotangent)
    (x : Fin d → RingHom.ker σ) (hx : ∀ i : Fin d, (RingHom.ker σ).toCotangent (x i) = b i)
    (n : ℕ) :
    Function.Injective
      (Ideal.Quotient.liftₐ ((varIdeal R d) ^ n)
        ((Ideal.Quotient.mkₐ R ((RingHom.ker σ) ^ n)).comp
          (MvPolynomial.aeval (fun i => (x i : S))))
        (fun p hp => by
          change Ideal.Quotient.mk ((RingHom.ker σ) ^ n) (MvPolynomial.aeval (fun i => (x i : S)) p) = 0
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr (aeval_maps_pow R (RingHom.ker σ) x n p hp))) := by
  let I : Ideal S := RingHom.ker σ
  let P := MvPolynomial (Fin d) R
  let J : Ideal P := varIdeal R d
  let f : P →ₐ[R] S := MvPolynomial.aeval (fun i => (x i : S))
  let f_n : ∀ k : ℕ, (P ⧸ J ^ k) →ₐ[R] (S ⧸ I ^ k) := fun k =>
    Ideal.Quotient.liftₐ (J ^ k) ((Ideal.Quotient.mkₐ R (I ^ k)).comp f) (fun p hp => by
      change Ideal.Quotient.mk (I ^ k) (f p) = 0
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (aeval_maps_pow R I x k p hp))
  have hσf := sigma_comp_aeval σ h x
  have hf2_bij : Function.Bijective (f_n 2) :=
    ⟨aeval_quotient_two_injective σ h b x hx, aeval_quotient_surjective σ h b x hx 2⟩
  let e2 : (S ⧸ I ^ 2) ≃ₐ[R] (P ⧸ J ^ 2) := (AlgEquiv.ofBijective (f_n 2) hf2_bij).symm
  by_cases hn2 : 2 ≤ n
  · let π : (P ⧸ J ^ n) →ₐ[R] (P ⧸ J ^ 2) :=
      Ideal.Quotient.liftₐ (J ^ n) (Ideal.Quotient.mkₐ R (J ^ 2)) (fun p hp =>
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.pow_le_pow_right hn2 hp))
    have hπ_mk : ∀ p : P, π (Ideal.Quotient.mk (J ^ n) p) = Ideal.Quotient.mk (J ^ 2) p :=
      fun _ => rfl
    have hπ_surj : Function.Surjective π := by
      intro y
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk (J ^ n) p, rfl⟩
    have hπ_nilp : IsNilpotent (RingHom.ker (π : (P ⧸ J ^ n) →+* (P ⧸ J ^ 2))) :=
      ker_factor_isNilpotent J hn2 π.toRingHom hπ_mk
    let g2 : S →ₐ[R] (P ⧸ J ^ 2) := e2.toAlgHom.comp (Ideal.Quotient.mkₐ R (I ^ 2))
    let gn : S →ₐ[R] (P ⧸ J ^ n) :=
      Algebra.FormallySmooth.liftOfSurjective g2 π hπ_surj hπ_nilp
    have hπgn : ∀ s : S, π (gn s) = g2 s := fun s =>
      Algebra.FormallySmooth.liftOfSurjective_apply g2 π hπ_surj hπ_nilp s
    have hgn_I : ∀ a ∈ I, gn a ∈ J.map (Ideal.Quotient.mk (J ^ n)) := by
      intro a ha
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (gn a)
      have hfac : Ideal.Quotient.mk (J ^ 2) p = e2 (Ideal.Quotient.mk (I ^ 2) a) := by
        have := hπgn a
        rw [← hp, hπ_mk p] at this
        exact this
      have hfp : f_n 2 (Ideal.Quotient.mk (J ^ 2) p) = Ideal.Quotient.mk (I ^ 2) a := by
        rw [hfac]
        exact (AlgEquiv.ofBijective (f_n 2) hf2_bij).apply_symm_apply _
      have hsub : f p - a ∈ I ^ 2 := (Ideal.Quotient.eq).mp hfp
      have hfpmem : f p ∈ I := by
        have := I.add_mem (Ideal.pow_le_self two_ne_zero hsub) ha
        simpa using this
      have hpJ : p ∈ J := by
        rw [← pow_one J, mem_varIdeal_pow_iff]
        intro m hm
        have hm0 : m = 0 := (totalDeg_eq_zero_iff m).mp (by omega)
        subst hm0
        rw [← hσf p]; exact hfpmem
      rw [← hp]
      exact Ideal.mem_map_of_mem _ hpJ
    have hgn_In : ∀ a ∈ I ^ n, gn a = 0 :=
      map_pow_eq_zero_of_maps_ideal I J n gn.toRingHom hgn_I
    let gbar : (S ⧸ I ^ n) →ₐ[R] (P ⧸ J ^ n) := Ideal.Quotient.liftₐ (I ^ n) gn hgn_In
    let h_n : (P ⧸ J ^ n) →ₐ[R] (P ⧸ J ^ n) := gbar.comp (f_n n)
    have hh_inj : Function.Injective h_n := by
      have hdecompP : ∀ p : P, ∃ r : R, p - algebraMap R P r ∈ J := fun p => by
        refine ⟨MvPolynomial.coeff 0 p, ?_⟩
        rw [← pow_one J, mem_varIdeal_pow_iff]
        intro m hm
        have hm0 : m = 0 := (totalDeg_eq_zero_iff m).mp (by omega)
        subst hm0
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_sub, MvPolynomial.coeff_C,
          if_pos rfl, sub_self]
      refine endomorphism_injective_of_mod_sq J hdecompP π hπ_mk h_n (fun a _ => ?_)
      change π (gn (f a)) = Ideal.Quotient.mk (J ^ 2) a
      rw [hπgn]
      change e2 (f_n 2 (Ideal.Quotient.mk (J ^ 2) a)) = Ideal.Quotient.mk (J ^ 2) a
      exact e2.apply_eq_iff_eq_symm_apply.mpr rfl
    exact Function.Injective.of_comp hh_inj
  · interval_cases n
    · intro x y _
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq.mpr (by rw [pow_zero, Ideal.one_eq_top]; trivial)
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hfp : f p ∈ I ^ 1 := (Ideal.Quotient.eq_zero_iff_mem).mp hz
      rw [pow_one] at hfp
      have hpJ : p ∈ J ^ 1 := by
        rw [mem_varIdeal_pow_iff]
        intro m hm
        have hm0 : m = 0 := (totalDeg_eq_zero_iff m).mp (by omega)
        subst hm0
        rw [← hσf p]; exact hfp
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hpJ

/--
Let \( \varphi: R \to S \) be a smooth ring map. Let \( \sigma: S \to R \) be a left inverse to \( \varphi \).
Set \( I = \operatorname{Ker}(\sigma) \). If \( I / I^{2} \) is free,
show \( S^{\wedge} \cong R[[t_{1}, \ldots, t_{d}]] \) as \( R \)-algebras,
where \( S^{\wedge} \) is the \( I \)-adic completion of \( S \).
-/
theorem adicCompletion_equiv_of_smooth (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.Smooth R S] (σ : S →+* R)
    (h : Function.LeftInverse σ (algebraMap R S)) (hf : Module.Free R σ.ker.Cotangent) :
    ∃ d : ℕ, Nonempty (AdicCompletion (RingHom.ker σ) S ≃ₐ[R] MvPowerSeries (Fin d) R) := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · haveI : Subsingleton S := by
      refine ⟨fun x y => ?_⟩
      have h10 : (1 : S) = 0 := by
        rw [← map_one (algebraMap R S), ← map_zero (algebraMap R S), Subsingleton.elim (1 : R) 0]
      calc x = x * 1 := (mul_one x).symm
        _ = x * 0 := by rw [h10]
        _ = 0 := mul_zero x
        _ = y * 0 := (mul_zero y).symm
        _ = y * 1 := by rw [h10]
        _ = y := mul_one y
    haveI : Subsingleton (AdicCompletion (RingHom.ker σ) S) :=
      ⟨fun a b => AdicCompletion.ext fun n =>
        Quotient.inductionOn₂' (a.val n) (b.val n) (fun x y => congrArg _ (Subsingleton.elim x y))⟩
    haveI : Subsingleton (MvPowerSeries (Fin 0) R) :=
      ⟨fun a b => MvPowerSeries.ext fun m => Subsingleton.elim _ _⟩
    refine ⟨0, ⟨{
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
      commutes' := fun _ => Subsingleton.elim _ _ }⟩⟩
  haveI : Nontrivial R := hnt
  let I : Ideal S := RingHom.ker σ
  haveI hfinCot : Module.Finite R I.Cotangent := fg_cotangent_of_finiteType σ h
  let κ := Module.Free.ChooseBasisIndex R I.Cotangent
  let b0 : Basis κ R I.Cotangent := Module.Free.chooseBasis R I.Cotangent
  haveI hfinκ : Finite κ := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := I.Cotangent)
    let T : Finset κ := s.biUnion (fun z => (b0.repr z).support)
    have hT : ∀ j : κ, j ∈ T := by
      intro j
      have hmem : b0 j ∈ Submodule.span R (s : Set I.Cotangent) := by rw [hs]; trivial
      have hsupp : ∀ y ∈ Submodule.span R (s : Set I.Cotangent), ∀ i ∈ (b0.repr y).support, i ∈ T := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · intro x hx i hi; exact Finset.mem_biUnion.mpr ⟨x, hx, hi⟩
        · intro i hi; simp at hi
        · intro x y _ _ hx hy i hi
          rw [map_add] at hi
          rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
          · exact hx i h1
          · exact hy i h2
        · intro r x _ hx i hi
          rw [map_smul] at hi
          exact hx i (Finsupp.support_smul hi)
      apply hsupp (b0 j) hmem j
      simp
    exact Finite.of_injective (fun j : κ => (⟨j, hT j⟩ : T)) (fun _ _ hij => congrArg Subtype.val hij)
  letI : Fintype κ := Fintype.ofFinite κ
  let d : ℕ := Fintype.card κ
  let b : Basis (Fin d) R I.Cotangent := b0.reindex (Fintype.equivFin κ)
  choose x hx using fun i : Fin d => I.toCotangent_surjective (b i)
  let eComp : AdicCompletion (varIdeal R d) (MvPolynomial (Fin d) R) ≃ₐ[R] AdicCompletion I S :=
    adicCompletionEquivOfQuotientEquiv (varIdeal R d) I (MvPolynomial.aeval (fun i => (x i : S)))
      (aeval_maps_pow R I x)
      (fun n => ⟨aeval_quotient_injective σ h b x hx n, aeval_quotient_surjective σ h b x hx n⟩)
  exact ⟨d, ⟨eComp.symm.trans (adicCompletionVarIdealEquiv R d).symm⟩⟩
