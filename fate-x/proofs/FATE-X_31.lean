import Mathlib

open MvPolynomial

/--
Let \( R = \mathbb{C}[x_1, \dots, x_n]/(x_1^2 + x_2^2 + \dots + x_n^2) \).
-/
abbrev R (n : ℕ) : Type :=
  MvPolynomial (Fin n) ℂ ⧸ Ideal.span {(∑ i : Fin n, X i ^ 2 : MvPolynomial (Fin n) ℂ)}

private lemma irreducible_of_mulEquiv {α β : Type*} [Monoid α] [Monoid β]
    (e : α ≃* β) {a : α} (ha : Irreducible (e a)) : Irreducible a := by
  refine ⟨fun hu => ha.not_unit (hu.map e.toMonoidHom), fun b c hbc => ?_⟩
  have h := ha.isUnit_or_isUnit (by rw [hbc, map_mul])
  rcases h with hb | hc
  · left
    have := hb.map e.symm.toMonoidHom
    simpa using this
  · right
    have := hc.map e.symm.toMonoidHom
    simpa using this

private lemma natDegree_C_mul_X_add_C {D : Type*} [CommRing D]
    {u c : D} (hu0 : u ≠ 0) :
    (Polynomial.C u * Polynomial.X + Polynomial.C c).natDegree = 1 := by
  set q : Polynomial D := Polynomial.C u * Polynomial.X + Polynomial.C c
  have hq_c1 : q.coeff 1 = u := by
    simp [q, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    have hk1 : 1 ≠ k := by omega
    have hk0 : k ≠ 0 := by omega
    simp [q, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, hk1, hk0]
  · rw [hq_c1]
    exact hu0

private lemma irreducible_C_mul_X_add_C {D : Type*} [CommRing D] [IsDomain D]
    {u c : D} (hu : Prime u) (hnd : ¬ u ∣ c) :
    Irreducible (Polynomial.C u * Polynomial.X + Polynomial.C c) := by
  set q : Polynomial D := Polynomial.C u * Polynomial.X + Polynomial.C c
  have hu0 : u ≠ 0 := hu.ne_zero
  have hq_c1 : q.coeff 1 = u := by
    simp [q, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  have hq_c0 : q.coeff 0 = c := by
    simp [q, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  have hq_deg : q.natDegree = 1 := natDegree_C_mul_X_add_C hu0
  have hq0 : q ≠ 0 := by
    intro h0
    have hc : q.coeff 1 = (0 : Polynomial D).coeff 1 := congr_arg (fun f : Polynomial D => f.coeff 1) h0
    rw [hq_c1, Polynomial.coeff_zero] at hc
    exact hu0 hc
  have haux : ∀ a b : Polynomial D, q = a * b → a.natDegree = 0 → IsUnit a := by
    intro a b hab ha0
    have haC : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha0
    set r : D := a.coeff 0
    have hr1 : u = r * b.coeff 1 := by
      have h : q.coeff 1 = (a * b).coeff 1 := congr_arg (fun f : Polynomial D => f.coeff 1) hab
      rw [hq_c1, haC, Polynomial.coeff_C_mul] at h
      exact h
    have hr0 : c = r * b.coeff 0 := by
      have h : q.coeff 0 = (a * b).coeff 0 := congr_arg (fun f : Polynomial D => f.coeff 0) hab
      rw [hq_c0, haC, Polynomial.coeff_C_mul] at h
      exact h
    rcases hu.irreducible.isUnit_or_isUnit hr1 with hru | hbu
    · rw [haC]
      exact hru.map Polynomial.C
    · exfalso
      rcases hbu with ⟨s, hs⟩
      have hur : u ∣ r := by
        refine ⟨(s⁻¹ : Dˣ), ?_⟩
        calc
          r = r * (s * (s⁻¹ : Dˣ)) := by simp
          _ = (r * b.coeff 1) * (s⁻¹ : Dˣ) := by rw [← hs]; ring
          _ = u * (s⁻¹ : Dˣ) := by rw [← hr1]
      exact hnd (dvd_trans hur ⟨b.coeff 0, hr0⟩)
  refine ⟨fun hqu => ?_, fun a b hab => ?_⟩
  · rcases Polynomial.isUnit_iff.mp hqu with ⟨r, -, hr⟩
    have hc : (Polynomial.C r).coeff 1 = q.coeff 1 := congr_arg (fun f : Polynomial D => f.coeff 1) hr
    rw [hq_c1, Polynomial.coeff_C_ne_zero (by decide)] at hc
    exact hu0 hc.symm
  · have ha0 : a ≠ 0 := fun h => hq0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hq0 (by rw [hab, h, mul_zero])
    have hsum : a.natDegree + b.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hq_deg]
    by_cases ha : a.natDegree = 0
    · exact Or.inl (haux a b hab ha)
    · have hb : b.natDegree = 0 := by omega
      exact Or.inr (haux b a (by rw [hab, mul_comm]) hb)

private noncomputable def linChangeFwdFun (m : ℕ) : Fin (m + 2) → MvPolynomial (Fin (m + 2)) ℂ :=
  Fin.cases (C ((1 / 2 : ℂ)) * (X 0 + X (Fin.succ 0)))
    (Fin.cases (C (-(Complex.I / 2)) * (X 0 - X (Fin.succ 0)))
      (fun j => X (Fin.succ (Fin.succ j))))

private noncomputable def linChangeBwdFun (m : ℕ) : Fin (m + 2) → MvPolynomial (Fin (m + 2)) ℂ :=
  Fin.cases (X 0 + C Complex.I * X (Fin.succ 0))
    (Fin.cases (X 0 - C Complex.I * X (Fin.succ 0))
      (fun j => X (Fin.succ (Fin.succ j))))

private lemma linChange_bf (m : ℕ) :
    (MvPolynomial.aeval (linChangeBwdFun m)).comp (MvPolynomial.aeval (linChangeFwdFun m)) =
      AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j => ?_) i') i
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, linChangeFwdFun, linChangeBwdFun,
      Fin.cases_zero, Fin.cases_succ, map_mul, map_add, aeval_C, algebraMap_eq]
    have hhalf : (C (1 / 2 : ℂ) : MvPolynomial (Fin (m + 2)) ℂ) * 2 = 1 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    set a : MvPolynomial (Fin (m + 2)) ℂ := X 0
    set b : MvPolynomial (Fin (m + 2)) ℂ := C Complex.I * X (Fin.succ 0)
    set c : MvPolynomial (Fin (m + 2)) ℂ := C (1 / 2 : ℂ)
    calc
      c * (a + b + (a - b)) = (c * 2) * a := by ring
      _ = a := by rw [hhalf, one_mul]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, linChangeFwdFun, linChangeBwdFun,
      Fin.cases_zero, Fin.cases_succ, map_mul, map_sub, aeval_C, algebraMap_eq]
    have hcoeff : (C (-(Complex.I / 2)) : MvPolynomial (Fin (m + 2)) ℂ) * (2 * C Complex.I) = 1 := by
      rw [← map_ofNat C 2, ← map_mul C 2 Complex.I, ← map_mul C (-(Complex.I / 2))]
      have : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
        calc
          -(Complex.I / 2) * (2 * Complex.I) = -(Complex.I * Complex.I) := by ring
          _ = 1 := by rw [Complex.I_mul_I]; ring
      rw [this, map_one]
    set a : MvPolynomial (Fin (m + 2)) ℂ := X 0
    set b : MvPolynomial (Fin (m + 2)) ℂ := X (Fin.succ 0)
    set ci : MvPolynomial (Fin (m + 2)) ℂ := C Complex.I
    set c : MvPolynomial (Fin (m + 2)) ℂ := C (-(Complex.I / 2))
    calc
      c * (a + ci * b - (a - ci * b)) = (c * (2 * ci)) * b := by ring
      _ = b := by rw [hcoeff, one_mul]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, linChangeFwdFun, linChangeBwdFun,
      Fin.cases_succ]

private lemma linChange_fb (m : ℕ) :
    (MvPolynomial.aeval (linChangeFwdFun m)).comp (MvPolynomial.aeval (linChangeBwdFun m)) =
      AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j => ?_) i') i
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, linChangeFwdFun, linChangeBwdFun,
      Fin.cases_zero, Fin.cases_succ, map_mul, map_add, map_sub, aeval_C, algebraMap_eq]
    have h1 : (C Complex.I : MvPolynomial (Fin (m + 2)) ℂ) * C (-(Complex.I / 2)) = C (1 / 2) := by
      rw [← map_mul]
      congr 1
      calc
        Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = 1 / 2 := by rw [Complex.I_mul_I]; ring
    have h2 : (C (1 / 2 : ℂ) : MvPolynomial (Fin (m + 2)) ℂ) + C (1 / 2 : ℂ) = 1 := by
      rw [← map_add]; norm_num
    set a : MvPolynomial (Fin (m + 2)) ℂ := X 0
    set b : MvPolynomial (Fin (m + 2)) ℂ := X (Fin.succ 0)
    set c1 : MvPolynomial (Fin (m + 2)) ℂ := C (1 / 2 : ℂ)
    set ci : MvPolynomial (Fin (m + 2)) ℂ := C Complex.I
    set c2 : MvPolynomial (Fin (m + 2)) ℂ := C (-(Complex.I / 2))
    calc
      c1 * (a + b) + ci * (c2 * (a - b))
          = c1 * (a + b) + (ci * c2) * (a - b) := by ring
      _ = c1 * (a + b) + c1 * (a - b) := by rw [h1]
      _ = (c1 + c1) * a := by ring
      _ = a := by rw [h2, one_mul]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, linChangeFwdFun, linChangeBwdFun,
      Fin.cases_zero, Fin.cases_succ, map_mul, map_add, map_sub, aeval_C, algebraMap_eq]
    have h1 : (C Complex.I : MvPolynomial (Fin (m + 2)) ℂ) * C (-(Complex.I / 2)) = C (1 / 2) := by
      rw [← map_mul]
      congr 1
      calc
        Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = 1 / 2 := by rw [Complex.I_mul_I]; ring
    have h2 : (C (1 / 2 : ℂ) : MvPolynomial (Fin (m + 2)) ℂ) + C (1 / 2 : ℂ) = 1 := by
      rw [← map_add]; norm_num
    set a : MvPolynomial (Fin (m + 2)) ℂ := X 0
    set b : MvPolynomial (Fin (m + 2)) ℂ := X (Fin.succ 0)
    set c1 : MvPolynomial (Fin (m + 2)) ℂ := C (1 / 2 : ℂ)
    set ci : MvPolynomial (Fin (m + 2)) ℂ := C Complex.I
    set c2 : MvPolynomial (Fin (m + 2)) ℂ := C (-(Complex.I / 2))
    calc
      c1 * (a + b) - ci * (c2 * (a - b))
          = c1 * (a + b) - (ci * c2) * (a - b) := by ring
      _ = c1 * (a + b) - c1 * (a - b) := by rw [h1]
      _ = (c1 + c1) * b := by ring
      _ = b := by rw [h2, one_mul]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, linChangeFwdFun, linChangeBwdFun,
      Fin.cases_succ]

private noncomputable def linChange (m : ℕ) :
    MvPolynomial (Fin (m + 2)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m + 2)) ℂ :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval (linChangeFwdFun m))
    (MvPolynomial.aeval (linChangeBwdFun m)) (linChange_fb m) (linChange_bf m)

private lemma linChange_sum_sq (m : ℕ) :
    linChange m (∑ i : Fin (m + 2), X i ^ 2) =
      X 0 * X (Fin.succ 0) + ∑ j : Fin m, X (Fin.succ (Fin.succ j)) ^ 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, map_add, map_add, map_sum]
  have hx0 : linChange m (X 0) = C (1 / 2 : ℂ) * (X 0 + X (Fin.succ 0)) := by
    change MvPolynomial.aeval (linChangeFwdFun m) (X 0) = _
    rw [aeval_X]; rfl
  have hx1 : linChange m (X (Fin.succ 0)) = C (-(Complex.I / 2)) * (X 0 - X (Fin.succ 0)) := by
    change MvPolynomial.aeval (linChangeFwdFun m) (X (Fin.succ 0)) = _
    rw [aeval_X]; rfl
  have hxj : ∀ j : Fin m, linChange m (X (Fin.succ (Fin.succ j))) = X (Fin.succ (Fin.succ j)) := by
    intro j
    change MvPolynomial.aeval (linChangeFwdFun m) (X (Fin.succ (Fin.succ j))) = _
    rw [aeval_X]; rfl
  rw [map_pow, map_pow, hx0, hx1]
  have htail : (∑ j : Fin m, linChange m (X (Fin.succ (Fin.succ j)) ^ 2)) =
      ∑ j : Fin m, X (Fin.succ (Fin.succ j)) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, hxj]
  rw [htail, ← add_assoc]
  congr 1
  have hc1 : (C (1 / 2 : ℂ) : MvPolynomial (Fin (m + 2)) ℂ) ^ 2 = C (1 / 4 : ℂ) := by
    rw [← map_pow]; congr 1; norm_num
  have hc2 : (C (-(Complex.I / 2)) : MvPolynomial (Fin (m + 2)) ℂ) ^ 2 = -C (1 / 4 : ℂ) := by
    rw [← map_pow, ← map_neg]
    congr 1
    calc
      (-(Complex.I / 2)) ^ 2 = (Complex.I * Complex.I) / 4 := by ring
      _ = -(1 / 4 : ℂ) := by rw [Complex.I_mul_I]; ring
  have hc4 : (C (1 / 4 : ℂ) : MvPolynomial (Fin (m + 2)) ℂ) * 4 = 1 := by
    rw [← map_ofNat C 4, ← map_mul]; norm_num
  set a : MvPolynomial (Fin (m + 2)) ℂ := X 0
  set b : MvPolynomial (Fin (m + 2)) ℂ := X (Fin.succ 0)
  set c1 : MvPolynomial (Fin (m + 2)) ℂ := C (1 / 2 : ℂ)
  set c2 : MvPolynomial (Fin (m + 2)) ℂ := C (-(Complex.I / 2))
  set c4 : MvPolynomial (Fin (m + 2)) ℂ := C (1 / 4 : ℂ)
  calc
    (c1 * (a + b)) ^ 2 + (c2 * (a - b)) ^ 2
        = c1 ^ 2 * (a + b) ^ 2 + c2 ^ 2 * (a - b) ^ 2 := by ring
    _ = c4 * (a + b) ^ 2 + (-c4) * (a - b) ^ 2 := by rw [hc1, hc2]
    _ = (c4 * 4) * (a * b) := by ring
    _ = a * b := by rw [hc4, one_mul]

private noncomputable def quadEquiv (m : ℕ) :
    MvPolynomial (Fin (m + 2)) ℂ ≃ₐ[ℂ] Polynomial (Polynomial (MvPolynomial (Fin m) ℂ)) :=
  (linChange m).trans
    ((MvPolynomial.finSuccEquiv ℂ (m + 1)).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.finSuccEquiv ℂ m)))

private lemma quadEquiv_sum_sq (m : ℕ) :
    quadEquiv m (∑ i : Fin (m + 2), X i ^ 2) =
      Polynomial.C Polynomial.X * Polynomial.X +
        Polynomial.C (Polynomial.C (∑ j : Fin m, X j ^ 2)) := by
  dsimp only [quadEquiv, AlgEquiv.trans_apply]
  rw [linChange_sum_sq, map_add, map_mul, map_sum, MvPolynomial.finSuccEquiv_X_zero,
    MvPolynomial.finSuccEquiv_X_succ]
  rw [map_add, map_mul, map_sum]
  have h1 : Polynomial.mapAlgEquiv (MvPolynomial.finSuccEquiv ℂ m) Polynomial.X = Polynomial.X := by
    rw [Polynomial.coe_mapAlgEquiv, Polynomial.map_X]
  have h2 : Polynomial.mapAlgEquiv (MvPolynomial.finSuccEquiv ℂ m)
      (Polynomial.C (X (0 : Fin (m + 1)))) = Polynomial.C Polynomial.X := by
    rw [Polynomial.coe_mapAlgEquiv, Polynomial.map_C]
    exact congr_arg Polynomial.C (MvPolynomial.finSuccEquiv_X_zero (R := ℂ) (n := m))
  rw [h1, h2]
  rw [mul_comm (Polynomial.X : Polynomial (Polynomial (MvPolynomial (Fin m) ℂ)))]
  congr 1
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_pow, MvPolynomial.finSuccEquiv_X_succ, map_pow, Polynomial.coe_mapAlgEquiv,
    Polynomial.map_C]
  change Polynomial.C (MvPolynomial.finSuccEquiv ℂ m (X (Fin.succ j))) ^ 2 =
    Polynomial.C (Polynomial.C (X j ^ 2))
  rw [MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_pow, ← Polynomial.C_pow]

private lemma quadSum_ne_zero (m : ℕ) (hm : 1 ≤ m) :
    (∑ j : Fin m, (X j : MvPolynomial (Fin m) ℂ) ^ 2) ≠ 0 := by
  intro h0
  let j0 : Fin m := ⟨0, hm⟩
  have hev := congr_arg (MvPolynomial.eval (fun j : Fin m => if j = j0 then (1 : ℂ) else 0)) h0
  rw [map_sum, map_zero] at hev
  have hval : (∑ j : Fin m, MvPolynomial.eval (fun j : Fin m => if j = j0 then (1 : ℂ) else 0)
      ((X j : MvPolynomial (Fin m) ℂ) ^ 2)) = 1 := by
    trans ∑ j : Fin m, if j = j0 then (1 : ℂ) else 0
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_pow, eval_X]
      split_ifs <;> norm_num
    · rw [Finset.sum_ite_eq' Finset.univ j0 (fun _ => (1 : ℂ)), if_pos (Finset.mem_univ j0)]
  rw [hval] at hev
  exact one_ne_zero hev

private lemma quadSum_irreducible (m : ℕ) (hm : 3 ≤ m) :
    Irreducible (∑ j : Fin m, (X j : MvPolynomial (Fin m) ℂ) ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk : 1 ≤ k := by omega
  apply irreducible_of_mulEquiv (quadEquiv k).toMulEquiv
  change Irreducible (quadEquiv k (∑ j : Fin (k + 2), X j ^ 2))
  rw [quadEquiv_sum_sq k]
  refine irreducible_C_mul_X_add_C Polynomial.prime_X ?_
  rintro ⟨h, hh⟩
  have hc0 : (Polynomial.C (∑ j : Fin k, (X j : MvPolynomial (Fin k) ℂ) ^ 2)).coeff 0 =
      (Polynomial.X * h).coeff 0 :=
    congr_arg (fun p : Polynomial (MvPolynomial (Fin k) ℂ) => p.coeff 0) hh
  rw [Polynomial.coeff_C_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul] at hc0
  exact quadSum_ne_zero k hk hc0

private lemma dvd_of_dvd_prime_pow_mul {M : Type*} [CommRing M] [IsDomain M]
    {p q : M} (hp : Prime p) (hnpq : ¬ p ∣ q) :
    ∀ (k : ℕ) {x : M}, q ∣ p ^ k * x → q ∣ x
  | 0, x, h => by simpa using h
  | k + 1, x, ⟨z, hz⟩ => by
    have hpqz : p ∣ q * z := ⟨p ^ k * x, by rw [← hz, pow_succ', mul_assoc]⟩
    rcases hp.dvd_or_dvd hpqz with hpq | ⟨z', rfl⟩
    · exact absurd hpq hnpq
    · apply dvd_of_dvd_prime_pow_mul hp hnpq k
      refine ⟨z', ?_⟩
      apply mul_left_cancel₀ hp.ne_zero
      calc
        p * (p ^ k * x) = p ^ (k + 1) * x := by rw [pow_succ', mul_assoc]
        _ = q * (p * z') := hz
        _ = p * (q * z') := by ring

private lemma prime_pow_mul_eq_mul_split {M : Type*} [CommRing M] [IsDomain M]
    {p : M} (hp : Prime p) :
    ∀ (r : ℕ) {q a b : M}, p ^ r * q = a * b →
      ∃ (r₁ r₂ : ℕ) (a' b' : M), a = p ^ r₁ * a' ∧ b = p ^ r₂ * b' ∧ q = a' * b'
  | 0, q, a, b, h => ⟨0, 0, a, b, by simp, by simp, by simpa using h⟩
  | r + 1, q, a, b, h => by
    have hpab : p ∣ a * b := ⟨p ^ r * q, by rw [← h, pow_succ', mul_assoc]⟩
    rcases hp.dvd_or_dvd hpab with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩
    · have h' : p ^ r * q = a₁ * b := by
        apply mul_left_cancel₀ hp.ne_zero
        calc
          p * (p ^ r * q) = p ^ (r + 1) * q := by rw [pow_succ', mul_assoc]
          _ = p * a₁ * b := h
          _ = p * (a₁ * b) := by ring
      rcases prime_pow_mul_eq_mul_split hp r h' with ⟨r₁, r₂, a', b', ha₁, hb, hq⟩
      exact ⟨r₁ + 1, r₂, a', b', by rw [ha₁, pow_succ', mul_assoc], hb, hq⟩
    · have h' : p ^ r * q = a * b₁ := by
        apply mul_left_cancel₀ hp.ne_zero
        calc
          p * (p ^ r * q) = p ^ (r + 1) * q := by rw [pow_succ', mul_assoc]
          _ = a * (p * b₁) := h
          _ = p * (a * b₁) := by ring
      rcases prime_pow_mul_eq_mul_split hp r h' with ⟨r₁, r₂, a', b', ha, hb₁, hq⟩
      exact ⟨r₁, r₂ + 1, a', b', ha, by rw [hb₁, pow_succ', mul_assoc], hq⟩

private lemma quot_C_injective {D : Type*} [CommRing D] [IsDomain D]
    {g : Polynomial D} (hg : g.natDegree = 1) :
    Function.Injective ((Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial D)))).comp Polynomial.C) := by
  intro d₁ d₂ h
  have hsub : Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial D))) (Polynomial.C (d₁ - d₂)) = 0 := by
    rw [map_sub, map_sub]
    exact sub_eq_zero.mpr h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hsub
  rcases hsub with ⟨q, hq⟩
  by_cases hq0 : q = 0
  · rw [hq0, mul_zero] at hq
    exact sub_eq_zero.mp (Polynomial.C_eq_zero.mp hq)
  · have hg0 : g ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hg
      exact one_ne_zero hg.symm
    have hdeg : (Polynomial.C (d₁ - d₂)).natDegree = g.natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul hg0 hq0]
    rw [Polynomial.natDegree_C, hg] at hdeg
    omega

private lemma quad_ubar_prime {B : Type*} [CommRing B] [IsDomain B]
    {f : B} (hf : Prime f) :
    let g : Polynomial (Polynomial B) :=
      Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C (Polynomial.C f)
    Prime (Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial (Polynomial B)))) (Polynomial.C Polynomial.X)) := by
  intro g
  have hginj : Function.Injective ((Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial (Polynomial B))))).comp Polynomial.C) :=
    quot_C_injective (natDegree_C_mul_X_add_C Polynomial.X_ne_zero)
  have hubar_ne_zero :
      Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial (Polynomial B)))) (Polynomial.C Polynomial.X) ≠ 0 := by
    intro h0
    apply (Polynomial.X_ne_zero (R := B))
    apply hginj
    rw [map_zero]
    exact h0
  rw [← Ideal.span_singleton_prime hubar_ne_zero]
  haveI hIf_prime : (Ideal.span ({f} : Set B)).IsPrime :=
    (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  haveI : IsDomain (B ⧸ Ideal.span ({f} : Set B)) := Ideal.Quotient.isDomain (Ideal.span {f})
  let ev0 : Polynomial B →+* (B ⧸ Ideal.span ({f} : Set B)) :=
    (Ideal.Quotient.mk (Ideal.span {f})).comp (Polynomial.evalRingHom 0)
  let θ : Polynomial (Polynomial B) →+* Polynomial (B ⧸ Ideal.span ({f} : Set B)) :=
    Polynomial.mapRingHom ev0
  have hev_u : ev0 Polynomial.X = 0 := by
    change Ideal.Quotient.mk (Ideal.span {f}) (Polynomial.eval 0 Polynomial.X) = 0
    rw [Polynomial.eval_X, map_zero]
  have hev_f : ev0 (Polynomial.C f) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {f}) (Polynomial.eval 0 (Polynomial.C f)) = 0
    rw [Polynomial.eval_C, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton f)
  have hθg : θ g = 0 := by
    change Polynomial.map ev0 (Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C (Polynomial.C f)) = 0
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X, hev_u, hev_f, map_zero, zero_mul, add_zero]
  let θbar : (Polynomial (Polynomial B) ⧸ Ideal.span ({g} : Set (Polynomial (Polynomial B)))) →+*
      Polynomial (B ⧸ Ideal.span ({f} : Set B)) :=
    Ideal.Quotient.lift (Ideal.span {g}) θ fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul, hθg, zero_mul]
  have hux_rel :
      Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial (Polynomial B)))) (Polynomial.C (Polynomial.C f)) =
      Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial (Polynomial B)))) (Polynomial.C Polynomial.X) *
        (- Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial (Polynomial B)))) Polynomial.X) := by
    have hg0 : Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial (Polynomial B)))) g = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton g))
    change Ideal.Quotient.mk (Ideal.span {g}) (Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C (Polynomial.C f)) = 0 at hg0
    rw [map_add, map_mul] at hg0
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_right hg0
  have hker :
      Ideal.span ({Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial (Polynomial B)))) (Polynomial.C Polynomial.X)} :
        Set (Polynomial (Polynomial B) ⧸ Ideal.span ({g} : Set (Polynomial (Polynomial B))))) =
      RingHom.ker θbar := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change Polynomial.map ev0 (Polynomial.C Polynomial.X) = 0
      rw [Polynomial.map_C, hev_u, map_zero]
    · intro a ha
      rcases Ideal.Quotient.mk_surjective a with ⟨p, rfl⟩
      rw [RingHom.mem_ker] at ha
      change Polynomial.map ev0 p = 0 at ha
      have hcoeff : ∀ j : ℕ,
          Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial (Polynomial B)))) (Polynomial.C (p.coeff j)) ∈
          Ideal.span ({Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial (Polynomial B)))) (Polynomial.C Polynomial.X)} :
            Set (Polynomial (Polynomial B) ⧸ Ideal.span ({g} : Set (Polynomial (Polynomial B))))) := by
        intro j
        have hj : (Polynomial.map ev0 p).coeff j = (0 : Polynomial (B ⧸ Ideal.span ({f} : Set B))).coeff j :=
          congr_arg (fun r : Polynomial (B ⧸ Ideal.span ({f} : Set B)) => r.coeff j) ha
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hj
        change Ideal.Quotient.mk (Ideal.span {f}) (Polynomial.eval 0 (p.coeff j)) = 0 at hj
        rw [← Polynomial.coeff_zero_eq_eval_zero, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton'] at hj
        rcases hj with ⟨b, hb⟩
        have hd : p.coeff j = Polynomial.X * (p.coeff j).divX + Polynomial.C (b * f) := by
          rw [hb]
          exact (Polynomial.X_mul_divX_add (p.coeff j)).symm
        rw [hd, Polynomial.C_add, map_add, Polynomial.C_mul, map_mul, Polynomial.C_mul,
          Polynomial.C_mul, map_mul, hux_rel]
        refine Submodule.add_mem _ ?_ ?_
        · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
        · exact Ideal.mem_span_singleton.mpr
            ⟨Ideal.Quotient.mk (Ideal.span {g}) (Polynomial.C (Polynomial.C b)) *
              (- Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X), by ring⟩
      rw [Polynomial.as_sum_support_C_mul_X_pow p, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_mul]
      exact Ideal.mul_mem_right _ _ (hcoeff j)
  rw [hker]
  exact RingHom.ker_isPrime θbar

private lemma nagata_ufd {D A : Type*} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [CommRing A] [IsDomain A] [WfDvdMonoid A]
    (ι : D →+* A) (hι_inj : Function.Injective ι)
    {u : D} (hu : Prime u) (hubar_prime : Prime (ι u))
    (hclear : ∀ a : A, ∃ (k : ℕ) (d : D), (ι u) ^ k * a = ι d) :
    UniqueFactorizationMonoid A := by
  have hubar_ne_zero : ι u ≠ 0 := hubar_prime.ne_zero
  have hirr_prime : ∀ {q : A}, Irreducible q → Prime q := by
    intro q hq
    by_cases huq : ι u ∣ q
    · rcases huq with ⟨r, rfl⟩
      rcases hq.isUnit_or_isUnit rfl with hbu | hru
      · exact absurd hbu hubar_prime.not_unit
      · rcases hru with ⟨v, rfl⟩
        exact Associated.prime ⟨v, rfl⟩ hubar_prime
    · rcases hclear q with ⟨k, d, hkd⟩
      have hd0 : d ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hkd
        exact mul_ne_zero (pow_ne_zero k hubar_ne_zero) hq.ne_zero hkd
      rcases WfDvdMonoid.max_power_factor' hd0 hu.not_unit with ⟨m, d₀, hnd₀, rfl⟩
      rw [map_mul, map_pow] at hkd
      have hmk : m ≤ k := by
        by_contra hlt
        have hklt : k < m := Nat.lt_of_not_ge hlt
        have hkd' : (ι u) ^ k * q = (ι u) ^ k * ((ι u) ^ (m - k) * ι d₀) := by
          calc
            (ι u) ^ k * q = (ι u) ^ m * ι d₀ := hkd
            _ = (ι u) ^ (k + (m - k)) * ι d₀ := by rw [Nat.add_sub_cancel' hklt.le]
            _ = (ι u) ^ k * ((ι u) ^ (m - k) * ι d₀) := by rw [pow_add, mul_assoc]
        have hqeq : q = (ι u) ^ (m - k) * ι d₀ :=
          mul_left_cancel₀ (pow_ne_zero k hubar_ne_zero) hkd'
        have hmpos : 1 ≤ m - k := by omega
        have hub_dvd : ι u ∣ q := by
          refine ⟨(ι u) ^ (m - k - 1) * ι d₀, ?_⟩
          rw [hqeq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hmpos]
        exact huq hub_dvd
      have hqd₀ : (ι u) ^ (k - m) * q = ι d₀ := by
        apply mul_left_cancel₀ (pow_ne_zero m hubar_ne_zero)
        calc
          (ι u) ^ m * ((ι u) ^ (k - m) * q) = (ι u) ^ (m + (k - m)) * q := by
            rw [pow_add, mul_assoc]
          _ = (ι u) ^ k * q := by rw [Nat.add_sub_cancel' hmk]
          _ = (ι u) ^ m * ι d₀ := hkd
      have hd₀_irr : Irreducible d₀ := by
        refine ⟨fun hd₀u => ?_, fun d₁ d₂ hd₀12 => ?_⟩
        · have hiu : IsUnit (ι d₀) := hd₀u.map ι
          rw [← hqd₀] at hiu
          exact hq.not_unit (isUnit_of_mul_isUnit_right hiu)
        · have hnd₁ : ¬ u ∣ d₁ := fun h => hnd₀ (dvd_trans h ⟨d₂, hd₀12⟩)
          have hnd₂ : ¬ u ∣ d₂ := fun h => hnd₀ (dvd_trans h ⟨d₁, by rw [hd₀12, mul_comm]⟩)
          have hprod : (ι u) ^ (k - m) * q = ι d₁ * ι d₂ := by
            rw [hqd₀, hd₀12, map_mul]
          rcases prime_pow_mul_eq_mul_split hubar_prime (k - m) hprod with
            ⟨r₁, r₂, a₁, a₂, ha₁, ha₂, hqa⟩
          have hunit_lift : ∀ {x : D} {r : ℕ} {a : A},
              ¬ u ∣ x → ι x = (ι u) ^ r * a → IsUnit a → IsUnit x := by
            intro x r a hnx hx hau
            rcases isUnit_iff_exists_inv.mp hau with ⟨b, hab⟩
            rcases hclear b with ⟨s, c, hsc⟩
            have hxc : ι (x * c) = ι (u ^ (r + s)) := by
              rw [map_mul, hx, ← hsc, map_pow, pow_add]
              calc
                (ι u) ^ r * a * ((ι u) ^ s * b) = (ι u) ^ r * (ι u) ^ s * (a * b) := by ring
                _ = (ι u) ^ r * (ι u) ^ s := by rw [hab, mul_one]
            have hxcD : x * c = u ^ (r + s) := hι_inj hxc
            have hxdvd : x ∣ u ^ (r + s) * 1 := ⟨c, by rw [mul_one, hxcD]⟩
            exact isUnit_of_dvd_one (dvd_of_dvd_prime_pow_mul hu hnx (r + s) hxdvd)
          rcases hq.isUnit_or_isUnit hqa with ha₁u | ha₂u
          · exact Or.inl (hunit_lift hnd₁ ha₁ ha₁u)
          · exact Or.inr (hunit_lift hnd₂ ha₂ ha₂u)
      have hd₀_prime : Prime d₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hd₀_irr
      have hnd₀u : ¬ d₀ ∣ u := by
        rintro ⟨w, hw⟩
        rcases hu.irreducible.isUnit_or_isUnit hw with hd₀u | hwu
        · exact hd₀_irr.not_unit hd₀u
        · rcases hwu with ⟨v, rfl⟩
          apply hnd₀
          refine ⟨(v⁻¹ : Dˣ), ?_⟩
          calc
            d₀ = d₀ * (v * (v⁻¹ : Dˣ)) := by simp
            _ = (d₀ * v) * (v⁻¹ : Dˣ) := by ring
            _ = u * (v⁻¹ : Dˣ) := by rw [← hw]
      refine ⟨hq.ne_zero, hq.not_unit, fun x y hqxy => ?_⟩
      rcases hqxy with ⟨z, hxyz⟩
      rcases hclear x with ⟨ex, dx, hdx⟩
      rcases hclear y with ⟨ey, dy, hdy⟩
      rcases hclear z with ⟨ez, dz, hdz⟩
      have hD_eq : u ^ (ez + k) * (dx * dy) = u ^ (ex + ey + m) * (d₀ * dz) := by
        apply hι_inj
        rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow]
        calc
          (ι u) ^ (ez + k) * (ι dx * ι dy)
              = (ι u) ^ (ez + k) * ((ι u) ^ ex * x * ((ι u) ^ ey * y)) := by rw [← hdx, ← hdy]
          _ = (ι u) ^ (ex + ey) * ((ι u) ^ k * (x * y)) * (ι u) ^ ez := by
                rw [pow_add, pow_add]; ring
          _ = (ι u) ^ (ex + ey) * ((ι u) ^ k * (q * z)) * (ι u) ^ ez := by rw [hxyz]
          _ = (ι u) ^ (ex + ey) * ((ι u) ^ k * q) * ((ι u) ^ ez * z) := by ring
          _ = (ι u) ^ (ex + ey) * ((ι u) ^ m * ι d₀) * ι dz := by rw [hkd, hdz]
          _ = (ι u) ^ (ex + ey + m) * (ι d₀ * ι dz) := by rw [pow_add]; ring
      have hd₀_dvd : d₀ ∣ u ^ (ez + k) * (dx * dy) :=
        ⟨u ^ (ex + ey + m) * dz, by rw [hD_eq]; ring⟩
      have hd₀_xy : d₀ ∣ dx * dy := by
        rcases hd₀_prime.dvd_or_dvd hd₀_dvd with hpow | hxy
        · exact absurd (hd₀_prime.dvd_of_dvd_pow hpow) hnd₀u
        · exact hxy
      rcases hd₀_prime.dvd_or_dvd hd₀_xy with ⟨w, hwx⟩ | ⟨w, hwy⟩
      · left
        have hqx : q ∣ (ι u) ^ (ex + m) * x := by
          refine ⟨(ι u) ^ k * ι w, ?_⟩
          calc
            (ι u) ^ (ex + m) * x = (ι u) ^ m * ((ι u) ^ ex * x) := by rw [pow_add]; ring
            _ = (ι u) ^ m * ι dx := by rw [hdx]
            _ = (ι u) ^ m * ι d₀ * ι w := by rw [hwx, map_mul, mul_assoc]
            _ = (ι u) ^ k * q * ι w := by rw [← hkd]
            _ = q * ((ι u) ^ k * ι w) := by ring
        exact dvd_of_dvd_prime_pow_mul hubar_prime huq (ex + m) hqx
      · right
        have hqy : q ∣ (ι u) ^ (ey + m) * y := by
          refine ⟨(ι u) ^ k * ι w, ?_⟩
          calc
            (ι u) ^ (ey + m) * y = (ι u) ^ m * ((ι u) ^ ey * y) := by rw [pow_add]; ring
            _ = (ι u) ^ m * ι dy := by rw [hdy]
            _ = (ι u) ^ m * ι d₀ * ι w := by rw [hwy, map_mul, mul_assoc]
            _ = (ι u) ^ k * q * ι w := by rw [← hkd]
            _ = q * ((ι u) ^ k * ι w) := by ring
        exact dvd_of_dvd_prime_pow_mul hubar_prime huq (ey + m) hqy
  exact { ‹WfDvdMonoid A› with irreducible_iff_prime := fun {q} => ⟨hirr_prime, Prime.irreducible⟩ }

private lemma ufd_of_quotient_C_X_mul_X_add_C_C {B : Type*} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [UniqueFactorizationMonoid B] {f : B} (hf : Prime f) :
    let g : Polynomial (Polynomial B) :=
      Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C (Polynomial.C f)
    ∃ (_ : IsDomain (Polynomial (Polynomial B) ⧸ Ideal.span {g})),
      UniqueFactorizationMonoid (Polynomial (Polynomial B) ⧸ Ideal.span {g}) := by
  intro g
  have hu : Prime (Polynomial.X : Polynomial B) := Polynomial.prime_X
  have hnd : ¬ (Polynomial.X : Polynomial B) ∣ Polynomial.C f := by
    rintro ⟨h, hh⟩
    have hc0 : (Polynomial.C f).coeff 0 = (Polynomial.X * h).coeff 0 :=
      congr_arg (fun p : Polynomial B => p.coeff 0) hh
    rw [Polynomial.coeff_C_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul] at hc0
    exact hf.ne_zero hc0
  have hg_irr : Irreducible g := irreducible_C_mul_X_add_C hu hnd
  have hg_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
  haveI hIg_prime : (Ideal.span ({g} : Set (Polynomial (Polynomial B)))).IsPrime :=
    (Ideal.span_singleton_prime hg_prime.ne_zero).mpr hg_prime
  haveI hA_dom : IsDomain (Polynomial (Polynomial B) ⧸ Ideal.span ({g} : Set (Polynomial (Polynomial B)))) :=
    Ideal.Quotient.isDomain (Ideal.span {g})
  haveI hA_noeth : IsNoetherianRing (Polynomial (Polynomial B) ⧸ Ideal.span ({g} : Set (Polynomial (Polynomial B)))) :=
    Ideal.Quotient.isNoetherianRing (Ideal.span {g})
  haveI hA_wf : WfDvdMonoid (Polynomial (Polynomial B) ⧸ Ideal.span ({g} : Set (Polynomial (Polynomial B)))) :=
    IsNoetherianRing.wfDvdMonoid
  let π := Ideal.Quotient.mk (Ideal.span ({g} : Set (Polynomial (Polynomial B))))
  let ι := π.comp (Polynomial.C : Polynomial B →+* Polynomial (Polynomial B))
  have hι_inj : Function.Injective ι :=
    quot_C_injective (natDegree_C_mul_X_add_C Polynomial.X_ne_zero)
  have hubar_prime : Prime (ι Polynomial.X) := quad_ubar_prime hf
  have hux_rel : ι Polynomial.X * π Polynomial.X = - ι (Polynomial.C f) := by
    have hg0 : π g = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton g))
    change π (Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C (Polynomial.C f)) = 0 at hg0
    rw [map_add, map_mul] at hg0
    exact eq_neg_of_add_eq_zero_left hg0
  have hclear : ∀ a : Polynomial (Polynomial B) ⧸ Ideal.span ({g} : Set (Polynomial (Polynomial B))),
      ∃ (k : ℕ) (d : Polynomial B), (ι Polynomial.X) ^ k * a = ι d := by
    intro a
    rcases Ideal.Quotient.mk_surjective a with ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | h_add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨k₁, d₁, h₁⟩
      rcases ih₂ with ⟨k₂, d₂, h₂⟩
      refine ⟨k₁ + k₂, Polynomial.X ^ k₂ * d₁ + Polynomial.X ^ k₁ * d₂, ?_⟩
      rw [map_add, mul_add, map_add, map_mul, map_mul, map_pow, map_pow]
      calc
        (ι Polynomial.X) ^ (k₁ + k₂) * π p₁ + (ι Polynomial.X) ^ (k₁ + k₂) * π p₂
            = (ι Polynomial.X) ^ k₂ * ((ι Polynomial.X) ^ k₁ * π p₁) +
              (ι Polynomial.X) ^ k₁ * ((ι Polynomial.X) ^ k₂ * π p₂) := by
              rw [pow_add]; ring
        _ = (ι Polynomial.X) ^ k₂ * ι d₁ + (ι Polynomial.X) ^ k₁ * ι d₂ := by rw [h₁, h₂]
    | h_monomial j d =>
      refine ⟨j, d * (- Polynomial.C f) ^ j, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_neg]
      calc
        (ι Polynomial.X) ^ j * (ι d * π Polynomial.X ^ j) = ι d * (ι Polynomial.X * π Polynomial.X) ^ j := by
          rw [mul_pow]; ring
        _ = ι d * (- ι (Polynomial.C f)) ^ j := by rw [hux_rel]
  exact ⟨hA_dom, nagata_ufd ι hι_inj hu hubar_prime hclear⟩

private lemma transfer_ufd_of_quotient_equiv {S T : Type*} [CommRing S] [CommRing T]
    {I : Ideal S} {J : Ideal T} (e : S ≃+* T) (hIJ : J = I.map e.toRingHom)
    (hJ : ∃ (_ : IsDomain (T ⧸ J)), UniqueFactorizationMonoid (T ⧸ J)) :
    ∃ (_ : IsDomain (S ⧸ I)), UniqueFactorizationMonoid (S ⧸ I) := by
  rcases hJ with ⟨hdom, hufd⟩
  haveI : IsDomain (T ⧸ J) := hdom
  let eQuot : (S ⧸ I) ≃+* (T ⧸ J) := Ideal.quotientEquiv I J e hIJ
  haveI : IsDomain (S ⧸ I) := Function.Injective.isDomain eQuot.toRingHom eQuot.injective
  exact ⟨inferInstance, MulEquiv.uniqueFactorizationMonoid eQuot.symm.toMulEquiv hufd⟩

/--
Let \( R = \mathbb{C}[x_1, \dots, x_n]/(x_1^2 + x_2^2 + \dots + x_n^2) \).
Then \( R \) is a unique factorization domain for \( n \geq 5 \).-/
theorem UFD_of_ge_5 (n : ℕ) (h : n ≥ 5) :
    ∃ (h : IsDomain (R n)), UniqueFactorizationMonoid (R n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 3 ≤ m := by omega
  let f : MvPolynomial (Fin m) ℂ := ∑ j : Fin m, X j ^ 2
  have hf_irr : Irreducible f := quadSum_irreducible m hm
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
  refine transfer_ufd_of_quotient_equiv (quadEquiv m).toRingEquiv ?_
    (ufd_of_quotient_C_X_mul_X_add_C_C hf_prime)
  rw [Ideal.map_span, Set.image_singleton]
  have hval : (quadEquiv m).toRingEquiv.toRingHom (∑ i : Fin (m + 2), X i ^ 2) =
      Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C (Polynomial.C f) :=
    quadEquiv_sum_sq m
  rw [hval]
