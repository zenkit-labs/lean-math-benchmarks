import Mathlib

open MvPolynomial
/--Let \( K \) be a field and \( L \) an extension field of \( K \). If \( P \) is a prime ideal of
\( L[X_1, \dots, X_n] \) and \( \mathfrak{p} = P \cap K[X_1, \dots, X_n] \), then \(
\operatorname{ht}(P) \geq \operatorname{ht}(\mathfrak{p}) \).-/
theorem primeHeight_le_of_comap_eq {K L : Type} (n : ℕ) [Field K] [Field L] [Algebra K L]
    (P : Ideal (MvPolynomial (Fin n) L)) (p : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime]
    [p.IsPrime] (h : P.comap (MvPolynomial.map (algebraMap K L)) = p) :
    p.primeHeight ≤ P.primeHeight := by
  classical
  let f : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) L := MvPolynomial.map (algebraMap K L)
  let B := Basis.ofVectorSpace K L
  let Φ : (L →ₗ[K] K) → MvPolynomial (Fin n) L → MvPolynomial (Fin n) K :=
    fun φ g => ∑ m ∈ g.support, MvPolynomial.monomial m (φ (g.coeff m))
  have hΦ_coeff : ∀ (φ : L →ₗ[K] K) (g : MvPolynomial (Fin n) L) (d : Fin n →₀ ℕ),
      (Φ φ g).coeff d = φ (g.coeff d) := by
    intro φ g d
    simp only [Φ, coeff_sum, coeff_monomial]
    by_cases hd : d ∈ g.support
    · rw [Finset.sum_ite_eq' g.support d]
      simp [hd]
    · rw [Finset.sum_eq_zero]
      · simp [MvPolynomial.not_mem_support_iff.mp hd]
      · intro m hm
        have hmd : m ≠ d := fun hEq => hd (hEq ▸ hm)
        simp [hmd]
  have hΦ_zero : ∀ φ : L →ₗ[K] K, Φ φ 0 = 0 := by
    intro φ; ext d; simp [hΦ_coeff]
  have hΦ_add : ∀ (φ : L →ₗ[K] K) (g₁ g₂ : MvPolynomial (Fin n) L),
      Φ φ (g₁ + g₂) = Φ φ g₁ + Φ φ g₂ := by
    intro φ g₁ g₂; ext d; simp [hΦ_coeff, coeff_add, map_add]
  have hΦ_mul_f : ∀ (φ : L →ₗ[K] K) (a : MvPolynomial (Fin n) K) (g : MvPolynomial (Fin n) L),
      Φ φ (f a * g) = a * Φ φ g := by
    intro φ a g
    ext d
    rw [hΦ_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul, hΦ_coeff]
  have hΦ_C_mul : ∀ (φ : L →ₗ[K] K) (c : L) (g : MvPolynomial (Fin n) L),
      Φ φ (MvPolynomial.C c * g) = Φ (φ.comp (Algebra.lmul K L c)) g := by
    intro φ c g
    ext d
    simp [hΦ_coeff, MvPolynomial.coeff_C_mul]
  have h_reconstruct : ∀ g : MvPolynomial (Fin n) L,
      ∃ S : Finset (Basis.ofVectorSpaceIndex K L),
        g = ∑ i ∈ S, MvPolynomial.C (B i) * f (Φ (B.coord i) g) := by
    intro g
    refine ⟨g.support.biUnion fun m => (B.repr (g.coeff m)).support, ?_⟩
    ext d
    rw [MvPolynomial.coeff_sum]
    dsimp only [f]
    simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hΦ_coeff,
      Basis.coord_apply, mul_comm (B _), ← Algebra.smul_def]
    by_cases hd : d ∈ g.support
    · have hsub : (B.repr (g.coeff d)).support ⊆
          g.support.biUnion fun m => (B.repr (g.coeff m)).support :=
        Finset.subset_biUnion_of_mem (fun m => (B.repr (g.coeff m)).support) hd
      rw [← Finset.sum_subset hsub]
      · have hlin := (B.linearCombination_repr (g.coeff d)).symm
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
        exact hlin
      · intro i _ hi
        rw [Finsupp.not_mem_support_iff.mp hi, zero_smul]
    · have h0 : g.coeff d = 0 := MvPolynomial.not_mem_support_iff.mp hd
      simp [h0]
  have hΦ_mem_map : ∀ (I : Ideal (MvPolynomial (Fin n) K)) (h : MvPolynomial (Fin n) L),
      h ∈ Ideal.map f I → ∀ φ : L →ₗ[K] K, Φ φ h ∈ I := by
    intro I h hh
    refine Submodule.span_induction (p := fun x _ => ∀ φ : L →ₗ[K] K, Φ φ x ∈ I) ?_ ?_ ?_ ?_ hh
    · rintro x ⟨a, ha, rfl⟩ φ
      have : f a = f a * 1 := (mul_one _).symm
      rw [this, hΦ_mul_f]
      exact I.mul_mem_right _ ha
    · intro φ
      rw [hΦ_zero]
      exact I.zero_mem
    · intro x y _ _ hx hy φ
      rw [hΦ_add]
      exact I.add_mem (hx φ) (hy φ)
    · intro r x _ hx φ
      change Φ φ (r * x) ∈ I
      obtain ⟨S, hr⟩ := h_reconstruct r
      rw [hr, Finset.sum_mul]
      have hΦ_sum : ∀ (T : Finset (Basis.ofVectorSpaceIndex K L))
          (t : Basis.ofVectorSpaceIndex K L → MvPolynomial (Fin n) L),
          Φ φ (∑ i ∈ T, t i) = ∑ i ∈ T, Φ φ (t i) := by
        intro T t
        induction T using Finset.induction_on with
        | empty => simp [hΦ_zero]
        | @insert a s ha ih => simp [Finset.sum_insert ha, hΦ_add, ih]
      rw [hΦ_sum]
      refine I.sum_mem fun i _ => ?_
      rw [mul_assoc, hΦ_C_mul, hΦ_mul_f]
      exact I.mul_mem_left _ (hx _)
  have h_gd : ∀ (p₁ p₂ : Ideal (MvPolynomial (Fin n) K)) [p₁.IsPrime] [p₂.IsPrime]
      (P₂ : Ideal (MvPolynomial (Fin n) L)) [P₂.IsPrime],
      p₁ ≤ p₂ → P₂.comap f = p₂ →
      ∃ P₁ : Ideal (MvPolynomial (Fin n) L), P₁.IsPrime ∧ P₁ ≤ P₂ ∧ P₁.comap f = p₁ := by
    intro p₁ p₂ hp₁ hp₂ P₂ hP₂ hle hcomap
    let T : Submonoid (MvPolynomial (Fin n) L) :=
      { carrier := { x | ∃ a, a ∉ p₁ ∧ ∃ b, b ∉ P₂ ∧ x = f a * b }
        one_mem' := ⟨1, (Ideal.ne_top_iff_one _).mp hp₁.ne_top,
          1, (Ideal.ne_top_iff_one _).mp hP₂.ne_top, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * a₂, fun h => (hp₁.mem_or_mem h).elim ha₁ ha₂,
            b₁ * b₂, fun h => (hP₂.mem_or_mem h).elim hb₁ hb₂, ?_⟩
          rw [map_mul]; ring }
    have hdisj : Disjoint (Ideal.map f p₁ : Set (MvPolynomial (Fin n) L)) (T : Set _) := by
      rw [Set.disjoint_left]
      rintro x hx ⟨a, ha, b, hb, rfl⟩
      have hb_coord : ∀ i : Basis.ofVectorSpaceIndex K L, Φ (B.coord i) b ∈ p₁ := by
        intro i
        have hmem := hΦ_mem_map p₁ (f a * b) hx (B.coord i)
        rw [hΦ_mul_f] at hmem
        exact (hp₁.mem_or_mem hmem).resolve_left ha
      obtain ⟨S, hb_eq⟩ := h_reconstruct b
      have hbP₂ : b ∈ P₂ := by
        rw [hb_eq]
        refine P₂.sum_mem fun i _ => ?_
        have h1 : Φ (B.coord i) b ∈ p₂ := hle (hb_coord i)
        have h2 : f (Φ (B.coord i) b) ∈ P₂ := by
          rw [← hcomap] at h1
          exact h1
        exact P₂.mul_mem_left _ h2
      exact hb hbP₂
    obtain ⟨P₁, hP₁_prime, hmap_le, hP₁_disj⟩ := Ideal.exists_le_prime_disjoint (Ideal.map f p₁) T hdisj
    refine ⟨P₁, hP₁_prime, ?_, ?_⟩
    · intro b hb
      by_contra hb₂
      have hbT : b ∈ T := ⟨1, (Ideal.ne_top_iff_one _).mp hp₁.ne_top, b, hb₂, by simp⟩
      exact Set.disjoint_left.mp hP₁_disj hb hbT
    · apply le_antisymm
      · intro a ha
        by_contra ha₁
        have hfaT : f a ∈ T := ⟨a, ha₁, 1, (Ideal.ne_top_iff_one _).mp hP₂.ne_top, by simp⟩
        exact Set.disjoint_left.mp hP₁_disj ha hfaT
      · intro a ha
        exact hmap_le (Ideal.mem_map_of_mem f ha)
  have h_lift_series : ∀ (k : ℕ) (s : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) K))),
      s.length = k →
      ∀ (Q : PrimeSpectrum (MvPolynomial (Fin n) L)),
      Q.asIdeal.comap f = s.last.asIdeal →
      ∃ S : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) L)),
        S.length = k ∧ S.last = Q := by
    intro k
    induction k with
    | zero =>
      intro s hs Q _
      refine ⟨RelSeries.singleton _ Q, rfl, rfl⟩
    | succ k ih =>
      intro s hs Q hQ
      have hne : s.length ≠ 0 := by omega
      have hlt : s.eraseLast.last < s.last := s.eraseLast_last_rel_last hne
      haveI : s.eraseLast.last.asIdeal.IsPrime := s.eraseLast.last.isPrime
      haveI : s.last.asIdeal.IsPrime := s.last.isPrime
      haveI : Q.asIdeal.IsPrime := Q.isPrime
      obtain ⟨Q'_ideal, hQ'_prime, hQ'_le, hQ'_comap⟩ :=
        h_gd s.eraseLast.last.asIdeal s.last.asIdeal Q.asIdeal (le_of_lt hlt) hQ
      let Q' : PrimeSpectrum (MvPolynomial (Fin n) L) := ⟨Q'_ideal, hQ'_prime⟩
      have hQ'_lt : Q' < Q := by
        refine lt_of_le_of_ne hQ'_le ?_
        intro hEq
        have hEq_ideal : Q'_ideal = Q.asIdeal := congrArg PrimeSpectrum.asIdeal hEq
        have : s.eraseLast.last.asIdeal = s.last.asIdeal := by
          rw [← hQ'_comap, ← hQ, hEq_ideal]
        exact ne_of_lt hlt (PrimeSpectrum.ext this)
      have hlen : s.eraseLast.length = k := by simp [hs]
      obtain ⟨S', hS'_len, hS'_last⟩ := ih s.eraseLast hlen Q' hQ'_comap
      refine ⟨S'.snoc Q (hS'_last.symm ▸ hQ'_lt), ?_, ?_⟩
      · simp [hS'_len]
      · simp
  unfold Ideal.primeHeight
  refine Order.height_le fun s hs => ?_
  have hcomap_last : P.comap f = s.last.asIdeal := by
    rw [hs]; exact h
  obtain ⟨S, hS_len, hS_last⟩ := h_lift_series s.length s rfl ⟨P, ‹_›⟩ hcomap_last
  rw [← hS_len]
  exact Order.length_le_height (le_of_eq hS_last)
