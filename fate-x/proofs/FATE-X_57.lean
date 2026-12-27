import Mathlib

/--
Let \( A \) be a domain and \( K \) its field of fractions.
\( x \in K \) is called almost integral if there exists an element \( r\in A, r \ne 0 \) such that \( rx^n \in A \) for all \( n \ge 0 \).
-/
def IsAlmostIntegral {A : Type} [CommRing A] [IsDomain A] (x : FractionRing A) : Prop :=
  ∃ r : A, r ≠ 0 ∧ ∀ n : ℕ, ∃ y : A, r • (x ^ n) = algebraMap A (FractionRing A) y

/--
\( A \) is called \textit{completely integrally closed} if every almost integral element of \( K \) is contained in \( A \).
-/
def IsCompletelyIntegrallyClosed (A : Type) [CommRing A] [IsDomain A] : Prop :=
  ∀ x : FractionRing A, IsAlmostIntegral x → ∃ y : A, x = algebraMap A (FractionRing A) y

/--
Let \( A \) be a domain. Show that if \( A \) is completely integrally closed, so is \( A[X] \). -/
theorem completely_integrally_closed_polynomial_ring {A : Type} [CommRing A] [IsDomain A]
    (h : IsCompletelyIntegrallyClosed A) : IsCompletelyIntegrallyClosed (Polynomial A) := by
  classical
  intro x hx
  rcases hx with ⟨r, hr0, hr⟩
  -- Write x = f / g in FractionRing (Polynomial A)
  rcases IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial A)) x with ⟨f, g, hfg⟩
  have hg0 : (g : Polynomial A) ≠ 0 := nonZeroDivisors.ne_zero g.2
  -- Extract polynomial relation r * f^n = y_n * g^n in Polynomial A
  have hrel_A : ∀ n : ℕ, ∃ y : Polynomial A, r * f ^ n = y * (g : Polynomial A) ^ n := by
    intro n
    rcases hr n with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    apply IsFractionRing.injective (Polynomial A) (FractionRing (Polynomial A))
    have hgx : algebraMap (Polynomial A) (FractionRing (Polynomial A)) (g : Polynomial A) * x =
        algebraMap (Polynomial A) (FractionRing (Polynomial A)) f := by
      rw [← hfg]
      exact IsLocalization.mk'_spec' (FractionRing (Polynomial A)) f g
    have hgxn : (algebraMap (Polynomial A) (FractionRing (Polynomial A)) (g : Polynomial A)) ^ n *
        x ^ n = (algebraMap (Polynomial A) (FractionRing (Polynomial A)) f) ^ n := by
      rw [← mul_pow, hgx]
    have hsmul : algebraMap (Polynomial A) (FractionRing (Polynomial A)) r * x ^ n =
        algebraMap (Polynomial A) (FractionRing (Polynomial A)) y := by
      simpa [Algebra.smul_def] using hy
    calc
      algebraMap (Polynomial A) (FractionRing (Polynomial A)) (r * f ^ n)
          = algebraMap (Polynomial A) (FractionRing (Polynomial A)) r *
            (algebraMap (Polynomial A) (FractionRing (Polynomial A)) f) ^ n := by
            simp [map_mul, map_pow]
      _ = algebraMap (Polynomial A) (FractionRing (Polynomial A)) r *
            ((algebraMap (Polynomial A) (FractionRing (Polynomial A)) (g : Polynomial A)) ^ n *
              x ^ n) := by rw [hgxn]
      _ = (algebraMap (Polynomial A) (FractionRing (Polynomial A)) r * x ^ n) *
            (algebraMap (Polynomial A) (FractionRing (Polynomial A)) (g : Polynomial A)) ^ n := by
            ring
      _ = algebraMap (Polynomial A) (FractionRing (Polynomial A)) y *
            (algebraMap (Polynomial A) (FractionRing (Polynomial A)) (g : Polynomial A)) ^ n := by
            rw [hsmul]
      _ = algebraMap (Polynomial A) (FractionRing (Polynomial A)) (y * (g : Polynomial A) ^ n) := by
            simp [map_mul, map_pow]
  -- Map into Polynomial (FractionRing A)
  let φ : Polynomial A →+* Polynomial (FractionRing A) :=
    Polynomial.mapRingHom (algebraMap A (FractionRing A))
  have hφ_inj : Function.Injective φ :=
    Polynomial.map_injective (algebraMap A (FractionRing A))
      (IsFractionRing.injective A (FractionRing A))
  have hR0 : φ r ≠ 0 := fun h0 => hr0 (hφ_inj (by simpa using h0))
  have hG0 : φ (g : Polynomial A) ≠ 0 := fun h0 => hg0 (hφ_inj (by simpa using h0))
  -- Step 1: φ g divides φ f in Polynomial (FractionRing A)
  have hdvd : φ (g : Polynomial A) ∣ φ f := by
    let F : Polynomial (FractionRing A) := φ f
    let G : Polynomial (FractionRing A) := φ (g : Polynomial A)
    let R : Polynomial (FractionRing A) := φ r
    let d := EuclideanDomain.gcd F G
    have hdF : d ∣ F := EuclideanDomain.gcd_dvd_left F G
    have hdG : d ∣ G := EuclideanDomain.gcd_dvd_right F G
    rcases hdF with ⟨F₁, hF₁⟩
    rcases hdG with ⟨G₁, hG₁⟩
    have hd0 : d ≠ 0 := by
      intro hd0
      rw [hd0, zero_mul] at hG₁
      exact hG0 hG₁
    have hG₁0 : G₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hG₁
      exact hG0 hG₁
    have hcop : IsCoprime F₁ G₁ := by
      refine ⟨EuclideanDomain.gcdA F G, EuclideanDomain.gcdB F G, ?_⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab F G
      apply mul_left_cancel₀ hd0
      calc
        d * (EuclideanDomain.gcdA F G * F₁ + EuclideanDomain.gcdB F G * G₁)
            = (d * F₁) * EuclideanDomain.gcdA F G + (d * G₁) * EuclideanDomain.gcdB F G := by ring
        _ = F * EuclideanDomain.gcdA F G + G * EuclideanDomain.gcdB F G := by rw [← hF₁, ← hG₁]
        _ = d := hbez.symm
        _ = d * 1 := (mul_one d).symm
    have hG₁_pow_dvd_R : ∀ n : ℕ, G₁ ^ n ∣ R := by
      intro n
      rcases hrel_A n with ⟨y, hy⟩
      have hmap : R * F ^ n = φ y * G ^ n := by
        simpa [F, G, R, map_mul, map_pow] using congrArg φ hy
      have hmap1 : R * F₁ ^ n = φ y * G₁ ^ n := by
        apply mul_left_cancel₀ (pow_ne_zero n hd0)
        calc
          d ^ n * (R * F₁ ^ n) = R * (d * F₁) ^ n := by ring
          _ = R * F ^ n := by rw [← hF₁]
          _ = φ y * G ^ n := hmap
          _ = φ y * (d * G₁) ^ n := by rw [hG₁]
          _ = d ^ n * (φ y * G₁ ^ n) := by ring
      have hdvd_prod : G₁ ^ n ∣ R * F₁ ^ n := ⟨φ y, by rw [hmap1, mul_comm]⟩
      have hcopn : IsCoprime (G₁ ^ n) (F₁ ^ n) := hcop.symm.pow
      exact hcopn.dvd_of_dvd_mul_right hdvd_prod
    have hdeg_G₁ : G₁.natDegree = 0 := by
      by_contra hpos
      have hge1 : 1 ≤ G₁.natDegree := Nat.pos_of_ne_zero hpos
      have hdvd' := hG₁_pow_dvd_R (R.natDegree + 1)
      have hle : (G₁ ^ (R.natDegree + 1)).natDegree ≤ R.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd' hR0
      have hpow_deg : (G₁ ^ (R.natDegree + 1)).natDegree = (R.natDegree + 1) * G₁.natDegree :=
        Polynomial.natDegree_pow G₁ (R.natDegree + 1)
      rw [hpow_deg] at hle
      have : R.natDegree + 1 ≤ (R.natDegree + 1) * G₁.natDegree :=
        Nat.le_mul_of_pos_right _ hge1
      omega
    have hunit : IsUnit G₁ := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_G₁]
      have hc0 : G₁.coeff 0 ≠ 0 := by
        intro hc0
        apply hG₁0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_G₁, hc0, map_zero]
      exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C
    rcases hunit.exists_left_inv with ⟨u, hu⟩
    refine ⟨F₁ * u, ?_⟩
    calc
      F = d * F₁ := hF₁
      _ = d * (F₁ * (u * G₁)) := by rw [hu, mul_one]
      _ = (d * G₁) * (F₁ * u) := by ring
      _ = G * (F₁ * u) := by rw [← hG₁]
  rcases hdvd with ⟨P, hP⟩
  -- Step 2: φ r * P^n ∈ range φ for all n
  have hP_ai : ∀ n : ℕ, ∃ y : Polynomial A, φ r * P ^ n = φ y := by
    intro n
    rcases hrel_A n with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero n hG0)
    calc
      φ r * P ^ n * φ (g : Polynomial A) ^ n
          = φ r * (φ (g : Polynomial A) * P) ^ n := by ring
      _ = φ r * (φ f) ^ n := by rw [← hP]
      _ = φ (r * f ^ n) := by simp [map_mul, map_pow]
      _ = φ (y * (g : Polynomial A) ^ n) := by rw [hy]
      _ = φ y * φ (g : Polynomial A) ^ n := by simp [map_mul, map_pow]
  -- Step 3: Prove by strong induction on P.support.card that P ∈ range φ
  have hmem : ∀ (k : ℕ) (Q : Polynomial (FractionRing A)),
      Q.support.card = k →
      (∀ n : ℕ, ∃ y : Polynomial A, φ r * Q ^ n = φ y) →
      ∃ q : Polynomial A, Q = φ q := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro Q hk hQ
      by_cases hQ0 : Q = 0
      · exact ⟨0, by simp [hQ0]⟩
      · -- Leading coefficient of Q is almost integral over A
        have hlc_ai : IsAlmostIntegral (A := A) Q.leadingCoeff := by
          refine ⟨r.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hr0, ?_⟩
          intro n
          rcases hQ n with ⟨y, hy⟩
          refine ⟨y.coeff (r.natDegree + n * Q.natDegree), ?_⟩
          have hr_deg : (φ r).natDegree = r.natDegree :=
            Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A (FractionRing A)) r
          have hr_lc : (φ r).leadingCoeff = algebraMap A (FractionRing A) r.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hr_deg]
            exact Polynomial.coeff_map (algebraMap A (FractionRing A)) r.natDegree
          have hQn_deg : (Q ^ n).natDegree = n * Q.natDegree :=
            Polynomial.natDegree_pow Q n
          have hQn_lc : (Q ^ n).leadingCoeff = Q.leadingCoeff ^ n :=
            Polynomial.leadingCoeff_pow Q n
          have hmul_deg : (φ r * Q ^ n).natDegree = (φ r).natDegree + (Q ^ n).natDegree :=
            Polynomial.natDegree_mul hR0 (pow_ne_zero n hQ0)
          have hmul_lc : (φ r * Q ^ n).leadingCoeff = (φ r).leadingCoeff * (Q ^ n).leadingCoeff :=
            Polynomial.leadingCoeff_mul (φ r) (Q ^ n)
          have hdeg_eq : (φ r * Q ^ n).natDegree = r.natDegree + n * Q.natDegree := by
            rw [hmul_deg, hr_deg, hQn_deg]
          have hcoeff : (φ r * Q ^ n).leadingCoeff =
              algebraMap A (FractionRing A) (y.coeff (r.natDegree + n * Q.natDegree)) := by
            rw [Polynomial.leadingCoeff, hdeg_eq, hy]
            exact Polynomial.coeff_map (algebraMap A (FractionRing A)) _
          rw [hmul_lc, hr_lc, hQn_lc] at hcoeff
          rw [Algebra.smul_def]
          exact hcoeff
        rcases h Q.leadingCoeff hlc_ai with ⟨a₀, ha₀⟩
        let leadPoly : Polynomial A := Polynomial.C a₀ * Polynomial.X ^ Q.natDegree
        let Q₁ : Polynomial (FractionRing A) := Q.eraseLead
        have hQ_eq : Q = Q₁ + φ leadPoly := by
          have h1 := Q.eraseLead_add_C_mul_X_pow
          have h2 : φ leadPoly = Polynomial.C Q.leadingCoeff * Polynomial.X ^ Q.natDegree := by
            simp [φ, leadPoly, ha₀, map_mul, map_pow]
          rw [h2]
          exact h1.symm
        have hQ₁_ai : ∀ n : ℕ, ∃ y : Polynomial A, φ r * Q₁ ^ n = φ y := by
          intro n
          have hQ₁_sub : Q₁ = Q + (-(φ leadPoly)) := by
            rw [hQ_eq]; ring
          rw [hQ₁_sub, add_pow, Finset.mul_sum]
          have hterm : ∀ m ∈ Finset.range (n + 1),
              ∃ y : Polynomial A,
                φ r * (Q ^ m * (-φ leadPoly) ^ (n - m) * ↑(n.choose m)) = φ y := by
            intro m _
            rcases hQ m with ⟨ym, hym⟩
            refine ⟨ym * (-leadPoly) ^ (n - m) * ↑(n.choose m), ?_⟩
            calc
              φ r * (Q ^ m * (-φ leadPoly) ^ (n - m) * ↑(n.choose m))
                  = (φ r * Q ^ m) * (-φ leadPoly) ^ (n - m) * ↑(n.choose m) := by ring
              _ = φ ym * (-φ leadPoly) ^ (n - m) * ↑(n.choose m) := by rw [hym]
              _ = φ (ym * (-leadPoly) ^ (n - m) * ↑(n.choose m)) := by
                    simp [map_mul, map_pow, map_neg, map_natCast]
          choose f_term hf_term using hterm
          refine ⟨∑ m ∈ (Finset.range (n + 1)).attach, f_term m.1 m.2, ?_⟩
          rw [map_sum]
          rw [← Finset.sum_attach (Finset.range (n + 1))]
          refine Finset.sum_congr rfl ?_
          intro m _
          exact hf_term m.1 m.2
        have hcard_lt : Q₁.support.card < k := by
          rw [← hk]
          exact Polynomial.eraseLead_support_card_lt hQ0
        rcases ih Q₁.support.card hcard_lt Q₁ rfl hQ₁_ai with ⟨q₁, hq₁⟩
        refine ⟨q₁ + leadPoly, ?_⟩
        rw [hQ_eq, hq₁, map_add]
  rcases hmem P.support.card P rfl hP_ai with ⟨q, hq⟩
  -- Step 4: f = g * q in Polynomial A, hence x = algebraMap q
  have hfq : f = (g : Polynomial A) * q := by
    apply hφ_inj
    rw [map_mul, ← hq, hP]
  refine ⟨q, ?_⟩
  have hgx : algebraMap (Polynomial A) (FractionRing (Polynomial A)) (g : Polynomial A) * x =
      algebraMap (Polynomial A) (FractionRing (Polynomial A)) (g : Polynomial A) *
      algebraMap (Polynomial A) (FractionRing (Polynomial A)) q := by
    calc
      algebraMap (Polynomial A) (FractionRing (Polynomial A)) (g : Polynomial A) * x
          = algebraMap (Polynomial A) (FractionRing (Polynomial A)) f := by
            rw [← hfg]
            exact IsLocalization.mk'_spec' (FractionRing (Polynomial A)) f g
      _ = algebraMap (Polynomial A) (FractionRing (Polynomial A)) ((g : Polynomial A) * q) := by
            rw [hfq]
      _ = algebraMap (Polynomial A) (FractionRing (Polynomial A)) (g : Polynomial A) *
            algebraMap (Polynomial A) (FractionRing (Polynomial A)) q := map_mul _ _ _
  have hG_frac0 : algebraMap (Polynomial A) (FractionRing (Polynomial A)) (g : Polynomial A) ≠ 0 := by
    intro h0
    have h0' : algebraMap (Polynomial A) (FractionRing (Polynomial A)) (g : Polynomial A) =
        algebraMap (Polynomial A) (FractionRing (Polynomial A)) 0 := by
      rw [h0, map_zero]
    exact hg0 (IsFractionRing.injective (Polynomial A) (FractionRing (Polynomial A)) h0')
  exact mul_left_cancel₀ hG_frac0 hgx
