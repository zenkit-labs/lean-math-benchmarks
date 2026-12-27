import Mathlib

/--
The ring $R = \mathbb{C}[x, y, z] / (x^2 + y^3 + z^7)$.
-/
abbrev R : Type := (MvPolynomial (Fin 3) ℂ) ⧸ Ideal.span {(.X 0 ^ 2 + .X 1 ^ 3 + .X 2 ^ 7 : MvPolynomial (Fin 3) ℂ)}

private lemma mulEquiv_irreducible_of_map {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) {x : M} (h : Irreducible (e x)) : Irreducible x := by
  refine ⟨fun hu => h.not_unit (hu.map e), fun a b hab => ?_⟩
  have hmap : e x = e a * e b := by rw [hab, map_mul]
  rcases h.isUnit_or_isUnit hmap with ha | hb
  · left; simpa using ha.map e.symm
  · right; simpa using hb.map e.symm

private lemma poly_X_sq_add_C_irreducible {A : Type*} [CommRing A] [IsDomain A] (g : A)
    (hg : ∀ a : A, g ≠ -(a ^ 2)) :
    Irreducible ((Polynomial.X : Polynomial A) ^ 2 + Polynomial.C g) := by
  set P : Polynomial A := Polynomial.X ^ 2 + Polynomial.C g
  have hdegC : (Polynomial.C g).degree < (Polynomial.X ^ 2 : Polynomial A).degree := by
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    simp [Polynomial.degree_X_pow]
  have hmonic : P.Monic := (Polynomial.monic_X_pow 2).add_of_left hdegC
  have hnatDeg : P.natDegree = 2 := by
    have h1 : P.natDegree = (Polynomial.X ^ 2 : Polynomial A).natDegree :=
      Polynomial.natDegree_add_eq_left_of_degree_lt hdegC
    rw [h1, Polynomial.natDegree_X_pow]
  refine ⟨?_, ?_⟩
  · intro hU
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hU
    omega
  · intro Q S hPQ
    have hP0 : P ≠ 0 := hmonic.ne_zero
    have hQ0 : Q ≠ 0 := by intro h; simp [h] at hPQ; exact hP0 hPQ
    have hS0 : S ≠ 0 := by intro h; simp [h] at hPQ; exact hP0 hPQ
    have hsum : Q.natDegree + S.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hQ0 hS0, ← hPQ, hnatDeg]
    have hlead : Q.leadingCoeff * S.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hPQ, hmonic.leadingCoeff]
    by_cases hQdeg : Q.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg]
      have hQl : Q.leadingCoeff = Q.coeff 0 := by rw [Polynomial.leadingCoeff, hQdeg]
      rw [← hQl]
      exact Polynomial.isUnit_C.mpr (isUnit_of_mul_eq_one _ _ hlead)
    · by_cases hSdeg : S.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hSdeg]
        have hSl : S.leadingCoeff = S.coeff 0 := by rw [Polynomial.leadingCoeff, hSdeg]
        rw [← hSl]
        exact Polynomial.isUnit_C.mpr (isUnit_of_mul_eq_one_right _ _ hlead)
      · exfalso
        have hQ1 : Q.natDegree = 1 := by omega
        have hS1 : S.natDegree = 1 := by omega
        set q1 := Q.coeff 1
        set q0 := Q.coeff 0
        set s1 := S.coeff 1
        set s0 := S.coeff 0
        have h2 : q1 * s1 = 1 := by simpa [Polynomial.leadingCoeff, hQ1, hS1] using hlead
        have hc1 : P.coeff 1 = (Q * S).coeff 1 := congrArg (fun p => p.coeff 1) hPQ
        have hc0 : P.coeff 0 = (Q * S).coeff 0 := congrArg (fun p => p.coeff 0) hPQ
        have hP1 : P.coeff 1 = 0 := by simp [P, Polynomial.coeff_X_pow]
        have hP0' : P.coeff 0 = g := by simp [P, Polynomial.coeff_X_pow]
        have hQS1 : (Q * S).coeff 1 = q1 * s0 + q0 * s1 := by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.antidiagonal_zero,
            Finset.sum_singleton]
          dsimp [q1, q0, s1, s0]
          ring
        have hQS0 : (Q * S).coeff 0 = q0 * s0 := by
          rw [Polynomial.coeff_mul, Finset.antidiagonal_zero, Finset.sum_singleton]
        have h1 : q1 * s0 + q0 * s1 = 0 := by rw [← hQS1, ← hc1, hP1]
        have h0 : q0 * s0 = g := by rw [← hQS0, ← hc0, hP0']
        apply hg (q0 * s1)
        calc g = q0 * s0 * 1 := by rw [h0, mul_one]
          _ = q0 * s0 * (q1 * s1) := by rw [h2]
          _ = (q0 * s1) * (q1 * s0) := by ring
          _ = (q0 * s1) * (-(q0 * s1)) := by
              rw [eq_neg_of_add_eq_zero_left h1]
          _ = -((q0 * s1) ^ 2) := by ring

private lemma not_neg_sq_poly_X_cube {k : Type*} [CommRing k] [IsDomain k] (q : Polynomial k) :
    (Polynomial.X : Polynomial k) ^ 3 ≠ -(q ^ 2) := by
  intro h
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have hd := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_neg, Polynomial.natDegree_pow] at hd
  omega

private lemma f3_irreducible {k : Type*} [CommRing k] [IsDomain k] :
    Irreducible ((MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ^ 2 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 7) := by
  let e := MvPolynomial.finSuccEquiv k 2
  have he : e (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 7) =
      Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 7) := by
    have h1 : (1 : Fin 3) = Fin.succ (0 : Fin 2) := rfl
    have h2 : (2 : Fin 3) = Fin.succ (1 : Fin 2) := rfl
    rw [map_add, map_add, map_pow, map_pow, map_pow, h1, h2]
    rw [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_succ]
    rw [← map_pow, ← map_pow, add_assoc, ← map_add]
  apply mulEquiv_irreducible_of_map e.toMulEquiv
  change Irreducible (e _)
  rw [he]
  refine poly_X_sq_add_C_irreducible _ fun a ha => ?_
  let ev : MvPolynomial (Fin 2) k →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]
  have hev := congrArg ev ha
  have h1 : ev ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3 + MvPolynomial.X 1 ^ 7) =
      Polynomial.X ^ 3 := by simp [ev]
  rw [h1, map_neg, map_pow] at hev
  exact not_neg_sq_poly_X_cube (ev a) hev

private lemma f2_irreducible {k : Type*} [CommRing k] [IsDomain k] :
    Irreducible ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 + MvPolynomial.X 1 ^ 3) := by
  let e := MvPolynomial.finSuccEquiv k 1
  have he : e (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 3) =
      Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0 ^ 3) := by
    have h1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
    rw [map_add, map_pow, map_pow, h1]
    rw [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ, ← map_pow]
  apply mulEquiv_irreducible_of_map e.toMulEquiv
  change Irreducible (e _)
  rw [he]
  refine poly_X_sq_add_C_irreducible _ fun a ha => ?_
  let ev : MvPolynomial (Fin 1) k →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X]
  have hev := congrArg ev ha
  have h1 : ev ((MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ 3) = Polynomial.X ^ 3 := by simp [ev]
  rw [h1, map_neg, map_pow] at hev
  exact not_neg_sq_poly_X_cube (ev a) hev

private abbrev Rk (k : Type*) [CommRing k] :=
  (MvPolynomial (Fin 3) k) ⧸ Ideal.span {(.X 0 ^ 2 + .X 1 ^ 3 + .X 2 ^ 7 : MvPolynomial (Fin 3) k)}

private noncomputable def zk (k : Type*) [CommRing k] : Rk k :=
  Ideal.Quotient.mk _ (MvPolynomial.X 2)

private lemma zk_ne_zero (k : Type*) [CommRing k] [IsDomain k] : zk k ≠ 0 := by
  intro h
  have hmem : (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) ∈
      Ideal.span {(.X 0 ^ 2 + .X 1 ^ 3 + .X 2 ^ 7 : MvPolynomial (Fin 3) k)} :=
    Ideal.Quotient.eq_zero_iff_mem.mp h
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  let ev : MvPolynomial (Fin 3) k →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C ![1, 0, Polynomial.X]
  have hev := congrArg ev hq
  have hl : ev (MvPolynomial.X 2) = Polynomial.X := by simp [ev]
  have hr : ev ((MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ^ 2 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 7) =
      Polynomial.X ^ 7 + 1 := by simp [ev]; ring
  rw [hl, map_mul, hr] at hev
  have hq0 : ev q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hev; exact Polynomial.X_ne_zero hev
  have hdeg1 : (Polynomial.X ^ 7 + 1 : Polynomial k).natDegree = 7 := by
    have hlt : (1 : Polynomial k).degree < (Polynomial.X ^ 7 : Polynomial k).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]; norm_cast
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  have hne1 : (Polynomial.X ^ 7 + 1 : Polynomial k) ≠ 0 := by
    intro h0; rw [h0] at hdeg1; simp at hdeg1
  have hd := congrArg Polynomial.natDegree hev
  rw [Polynomial.natDegree_X, Polynomial.natDegree_mul hne1 hq0, hdeg1] at hd
  omega

private noncomputable def zk_quotient_equiv (k : Type*) [CommRing k] :
    (Rk k ⧸ Ideal.span {zk k}) ≃+*
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {(.X 0 ^ 2 + .X 1 ^ 3 : MvPolynomial (Fin 2) k)}) := by
  let f3 : MvPolynomial (Fin 3) k := .X 0 ^ 2 + .X 1 ^ 3 + .X 2 ^ 7
  let f2 : MvPolynomial (Fin 2) k := .X 0 ^ 2 + .X 1 ^ 3
  let Q2 := MvPolynomial (Fin 2) k ⧸ Ideal.span {f2}
  let mk3 : MvPolynomial (Fin 3) k →+* Rk k := Ideal.Quotient.mk _
  let mk2 : MvPolynomial (Fin 2) k →+* Q2 := Ideal.Quotient.mk _
  let mkz : Rk k →+* Rk k ⧸ Ideal.span {zk k} := Ideal.Quotient.mk _
  let ev32 : MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 2) k :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, 0]
  let p32 : MvPolynomial (Fin 3) k →+* Q2 := mk2.comp ev32
  have hp32_f3 : ∀ a ∈ Ideal.span ({f3} : Set (MvPolynomial (Fin 3) k)), p32 a = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    rw [map_mul]
    have hf : p32 f3 = 0 := by
      have : ev32 f3 = f2 := by simp [ev32, f3, f2]
      rw [RingHom.comp_apply, this, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton f2)
    rw [hf, zero_mul]
  let g1 : Rk k →+* Q2 := Ideal.Quotient.lift _ p32 hp32_f3
  have hg1_mk3 : ∀ p, g1 (mk3 p) = p32 p := fun _ => rfl
  have hg1_z : ∀ a ∈ Ideal.span ({zk k} : Set (Rk k)), g1 a = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    rw [map_mul]
    have hz0 : g1 (zk k) = 0 := by change p32 (MvPolynomial.X 2) = 0; simp [p32, ev32]
    rw [hz0, zero_mul]
  let φ : Rk k ⧸ Ideal.span {zk k} →+* Q2 := Ideal.Quotient.lift _ g1 hg1_z
  have hφ_mk : ∀ r, φ (mkz r) = g1 r := fun _ => rfl
  let ev23 : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 3) k :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1]
  let p23 : MvPolynomial (Fin 2) k →+* Rk k ⧸ Ideal.span {zk k} := (mkz.comp mk3).comp ev23
  have hp23_f2 : ∀ a ∈ Ideal.span ({f2} : Set (MvPolynomial (Fin 2) k)), p23 a = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    rw [map_mul]
    have hf : p23 f2 = 0 := by
      have h1 : ev23 f2 = f3 - MvPolynomial.X 2 ^ 7 := by simp [ev23, f2, f3]
      change mkz (mk3 (ev23 f2)) = 0
      rw [h1, map_sub, map_pow]
      have hf30 : mk3 f3 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f3))
      have hz0 : mkz (mk3 (MvPolynomial.X 2)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (zk k)))
      rw [hf30, zero_sub, map_neg, map_pow, hz0]
      simp
    rw [hf, zero_mul]
  let ψ : Q2 →+* Rk k ⧸ Ideal.span {zk k} := Ideal.Quotient.lift _ p23 hp23_f2
  have hψ_mk2 : ∀ p, ψ (mk2 p) = p23 p := fun _ => rfl
  have hφψ : φ.comp ψ = RingHom.id Q2 := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change φ (ψ (mk2 (MvPolynomial.C c))) = mk2 (MvPolynomial.C c)
      rw [hψ_mk2]; change φ (mkz (mk3 (ev23 (MvPolynomial.C c)))) = _
      rw [hφ_mk, hg1_mk3]; change mk2 (ev32 (ev23 (MvPolynomial.C c))) = _
      simp [ev23, ev32]
    · intro i
      change φ (ψ (mk2 (MvPolynomial.X i))) = mk2 (MvPolynomial.X i)
      rw [hψ_mk2]; change φ (mkz (mk3 (ev23 (MvPolynomial.X i)))) = _
      rw [hφ_mk, hg1_mk3]; change mk2 (ev32 (ev23 (MvPolynomial.X i))) = _
      fin_cases i <;> simp [ev23, ev32]
  have hψφ : ψ.comp φ = RingHom.id (Rk k ⧸ Ideal.span {zk k}) := by
    apply Ideal.Quotient.ringHom_ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change ψ (φ (mkz (mk3 (MvPolynomial.C c)))) = mkz (mk3 (MvPolynomial.C c))
      rw [hφ_mk, hg1_mk3]; change ψ (mk2 (ev32 (MvPolynomial.C c))) = _
      rw [hψ_mk2]; change mkz (mk3 (ev23 (ev32 (MvPolynomial.C c)))) = _
      simp [ev23, ev32]
    · intro i
      change ψ (φ (mkz (mk3 (MvPolynomial.X i)))) = mkz (mk3 (MvPolynomial.X i))
      rw [hφ_mk, hg1_mk3]; change ψ (mk2 (ev32 (MvPolynomial.X i))) = _
      rw [hψ_mk2]; change mkz (mk3 (ev23 (ev32 (MvPolynomial.X i)))) = _
      fin_cases i
      · simp [ev23, ev32]
      · simp [ev23, ev32]
      · change mkz (mk3 (ev23 (ev32 (MvPolynomial.X 2)))) = mkz (mk3 (MvPolynomial.X 2))
        have hz0 : mkz (mk3 (MvPolynomial.X 2)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (zk k)))
        have hev : ev32 (MvPolynomial.X 2) = 0 := by simp [ev32]
        rw [hev, map_zero, map_zero, map_zero, hz0]
  exact RingEquiv.ofHomInv φ ψ hψφ hφψ

private lemma multiset_isUnit_prod {M : Type*} [CommMonoid M] {s : Multiset M}
    (h : ∀ x ∈ s, IsUnit x) : IsUnit s.prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a t)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private lemma isLocalization_away_ufd {A B : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] (s : A) (hs : s ≠ 0)
    [CommRing B] [IsDomain B] [Algebra A B] [IsLocalization.Away s B] :
    UniqueFactorizationMonoid B := by
  have hinj : Function.Injective (algebraMap A B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  apply UniqueFactorizationMonoid.of_exists_prime_factors
  intro x hx
  obtain ⟨n, a, hxa⟩ := IsLocalization.Away.surj s x
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hxa
    have hsn : algebraMap A B s ^ n ≠ 0 :=
      (IsLocalization.Away.algebraMap_pow_isUnit (S := B) s n).ne_zero
    exact hx ((mul_eq_zero.mp hxa).resolve_right hsn)
  obtain ⟨f, hfprime, hfa⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha0
  let P : A → Prop := fun p => ¬ IsUnit (algebraMap A B p)
  letI : DecidablePred P := Classical.decPred P
  let f' : Multiset B := (f.filter P).map (algebraMap A B)
  refine ⟨f', ?_, ?_⟩
  · intro q hq
    rw [Multiset.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rw [Multiset.mem_filter] at hp
    have hpA : Prime p := hfprime p hp.1
    have hpnu : ¬ IsUnit (algebraMap A B p) := hp.2
    have hndvd : ¬ p ∣ s := fun hd =>
      hpnu (IsLocalization.Away.isUnit_of_dvd (S := B) s hd)
    refine ⟨?_, hpnu, ?_⟩
    · intro h0
      exact hpA.ne_zero (hinj (by simpa using h0))
    · intro u v huv
      obtain ⟨m, a1, ha1⟩ := IsLocalization.Away.surj s u
      obtain ⟨k, a2, ha2⟩ := IsLocalization.Away.surj s v
      rcases huv with ⟨w, hw⟩
      obtain ⟨l, b, hb⟩ := IsLocalization.Away.surj s w
      have hmul : algebraMap A B (s ^ l * (a1 * a2)) =
          algebraMap A B (p * (s ^ (m + k) * b)) := by
        calc algebraMap A B (s ^ l * (a1 * a2))
            = algebraMap A B s ^ l * (algebraMap A B a1 * algebraMap A B a2) := by
                simp only [map_mul, map_pow]
          _ = algebraMap A B s ^ l *
                ((u * algebraMap A B s ^ m) * (v * algebraMap A B s ^ k)) := by rw [ha1, ha2]
          _ = (u * v) * algebraMap A B s ^ l * algebraMap A B s ^ (m + k) := by rw [pow_add]; ring
          _ = (algebraMap A B p * w) * algebraMap A B s ^ l * algebraMap A B s ^ (m + k) := by rw [hw]
          _ = algebraMap A B p * (algebraMap A B s ^ (m + k) * (w * algebraMap A B s ^ l)) := by ring
          _ = algebraMap A B p * (algebraMap A B s ^ (m + k) * algebraMap A B b) := by rw [hb]
          _ = algebraMap A B (p * (s ^ (m + k) * b)) := by simp only [map_mul, map_pow]
      have heqA : s ^ l * (a1 * a2) = p * (s ^ (m + k) * b) := hinj hmul
      have hdvdA : p ∣ s ^ l * (a1 * a2) := ⟨s ^ (m + k) * b, heqA⟩
      have hndvd_pow : ¬ p ∣ s ^ l := fun h => hndvd (hpA.dvd_of_dvd_pow h)
      have hdvd12 : p ∣ a1 * a2 := (hpA.dvd_or_dvd hdvdA).resolve_left hndvd_pow
      rcases hpA.dvd_or_dvd hdvd12 with ⟨c, hc⟩ | ⟨c, hc⟩
      · left
        obtain ⟨u_m, hum⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := B) s m
        refine ⟨algebraMap A B c * (u_m⁻¹ : Bˣ), ?_⟩
        have h1 : u * (u_m : B) = algebraMap A B p * algebraMap A B c := by
          rw [hum, ha1, hc, map_mul]
        calc u = u * (u_m : B) * (u_m⁻¹ : Bˣ) := by rw [mul_assoc, Units.mul_inv, mul_one]
          _ = algebraMap A B p * (algebraMap A B c * (u_m⁻¹ : Bˣ)) := by rw [h1, mul_assoc]
      · right
        obtain ⟨u_k, huk⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := B) s k
        refine ⟨algebraMap A B c * (u_k⁻¹ : Bˣ), ?_⟩
        have h1 : v * (u_k : B) = algebraMap A B p * algebraMap A B c := by
          rw [huk, ha2, hc, map_mul]
        calc v = v * (u_k : B) * (u_k⁻¹ : Bˣ) := by rw [mul_assoc, Units.mul_inv, mul_one]
          _ = algebraMap A B p * (algebraMap A B c * (u_k⁻¹ : Bˣ)) := by rw [h1, mul_assoc]
  · have hsplit : f.prod = (f.filter P).prod * (f.filter (fun p => ¬ P p)).prod :=
      (Multiset.prod_filter_mul_prod_filter_not (s := f) P).symm
    have hunit_part : IsUnit (algebraMap A B (f.filter (fun p => ¬ P p)).prod) := by
      rw [map_multiset_prod]
      apply multiset_isUnit_prod
      intro y hy
      rw [Multiset.mem_map] at hy
      rcases hy with ⟨p, hp, rfl⟩
      exact not_not.mp (Multiset.mem_filter.mp hp).2
    have hassoc1 : Associated f'.prod (algebraMap A B f.prod) := by
      rw [hsplit, map_mul, map_multiset_prod]
      obtain ⟨u, hu⟩ := hunit_part
      refine ⟨u, ?_⟩
      change f'.prod * (u : B) = f'.prod * algebraMap A B (f.filter (fun p => ¬ P p)).prod
      rw [hu]
    have hassoc2 : Associated (algebraMap A B f.prod) (algebraMap A B a) := hfa.map (algebraMap A B)
    have hassoc3 : Associated (algebraMap A B a) x := by
      obtain ⟨un, hun⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := B) s n
      refine ⟨un⁻¹, ?_⟩
      rw [← hxa, ← hun, mul_assoc, Units.mul_inv, mul_one]
    exact hassoc1.trans (hassoc2.trans hassoc3)

private lemma nagata_ufd_criterion {A B : Type*} [CommRing A] [IsDomain A] [WfDvdMonoid A]
    (z : A) (hz : Prime z)
    [CommRing B] [IsDomain B] [Algebra A B] [IsLocalization.Away z B]
    [UniqueFactorizationMonoid B] :
    UniqueFactorizationMonoid A := by
  have hinj : Function.Injective (algebraMap A B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hz.ne_zero)
  refine ⟨fun {p} => ⟨fun hp => ?_, Prime.irreducible⟩⟩
  by_cases hzp : z ∣ p
  · rcases hzp with ⟨u, rfl⟩
    have hu : IsUnit u := (hp.isUnit_or_isUnit rfl).resolve_left hz.not_unit
    exact Associated.prime ⟨hu.unit, rfl⟩ hz
  · have hdvd_cancel : ∀ (n : ℕ) (a : A), p ∣ z ^ n * a → p ∣ a := by
      intro n
      induction n with
      | zero => intro a h; simpa using h
      | succ n ih =>
        intro a ⟨w, hw⟩
        have hzpw : z ∣ p * w := ⟨z ^ n * a, by rw [← hw, pow_succ', mul_assoc]⟩
        have hzw : z ∣ w := (hz.dvd_or_dvd hzpw).resolve_left hzp
        rcases hzw with ⟨w', rfl⟩
        apply ih
        refine ⟨w', ?_⟩
        apply mul_left_cancel₀ hz.ne_zero
        calc z * (z ^ n * a) = z ^ (n + 1) * a := by rw [pow_succ', mul_assoc]
          _ = p * (z * w') := hw
          _ = z * (p * w') := by ring
    let j : A →+* B := algebraMap A B
    have hjp_not_unit : ¬ IsUnit (j p) := by
      rintro ⟨u, hu⟩
      obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj z ((u⁻¹ : Bˣ) : B)
      have h1 : j (p * a) = j (z ^ n) := by
        rw [map_mul, map_pow, ← ha, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
      have h2 : p * a = z ^ n := hinj h1
      have hpdvd1 : p ∣ 1 := hdvd_cancel n 1 ⟨a, by rw [mul_one, h2]⟩
      exact hp.not_unit (isUnit_of_dvd_one hpdvd1)
    have hjp_irred : Irreducible (j p) := by
      refine ⟨hjp_not_unit, fun x y hxy => ?_⟩
      have hjp0 : j p ≠ 0 := fun h0 => hp.ne_zero (hinj (by simpa [j] using h0))
      have hx0 : x ≠ 0 := by intro h; rw [h, zero_mul] at hxy; exact hjp0 hxy
      have hy0 : y ≠ 0 := by intro h; rw [h, mul_zero] at hxy; exact hjp0 hxy
      obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj z x
      obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj z y
      have ha0 : a ≠ 0 := by
        intro h; rw [h, map_zero] at ha
        exact hx0 ((mul_eq_zero.mp ha).resolve_right
          (IsLocalization.Away.algebraMap_pow_isUnit (S := B) z m).ne_zero)
      have hb0 : b ≠ 0 := by
        intro h; rw [h, map_zero] at hb
        exact hy0 ((mul_eq_zero.mp hb).resolve_right
          (IsLocalization.Away.algebraMap_pow_isUnit (S := B) z k).ne_zero)
      obtain ⟨e1, a0, hza0, ha_eq⟩ := WfDvdMonoid.max_power_factor ha0 hz.irreducible
      obtain ⟨e2, b0, hzb0, hb_eq⟩ := WfDvdMonoid.max_power_factor hb0 hz.irreducible
      have hmul_loc : j (z ^ (m + k) * p) = j (z ^ (e1 + e2) * (a0 * b0)) := by
        calc j (z ^ (m + k) * p)
            = j z ^ (m + k) * j p := by simp only [j, map_mul, map_pow]
          _ = (j z ^ m * j z ^ k) * (x * y) := by rw [pow_add, hxy]
          _ = (x * j z ^ m) * (y * j z ^ k) := by ring
          _ = j a * j b := by rw [ha, hb]
          _ = j (z ^ e1 * a0) * j (z ^ e2 * b0) := by rw [ha_eq, hb_eq]
          _ = j (z ^ (e1 + e2) * (a0 * b0)) := by simp only [j, map_mul, map_pow, pow_add]; ring
      have hmulA : z ^ (m + k) * p = z ^ (e1 + e2) * (a0 * b0) := hinj hmul_loc
      have hz_ab : ¬ z ∣ a0 * b0 := fun h => (hz.dvd_or_dvd h).elim hza0 hzb0
      have hexp : m + k = e1 + e2 := by
        rcases lt_trichotomy (m + k) (e1 + e2) with hlt | heq | hgt
        · exfalso
          have hsub : (m + k) + ((e1 + e2) - (m + k)) = e1 + e2 := by omega
          have hmulA' : z ^ (m + k) * p = z ^ (m + k) * (z ^ ((e1 + e2) - (m + k)) * (a0 * b0)) :=
            calc z ^ (m + k) * p = z ^ (e1 + e2) * (a0 * b0) := hmulA
              _ = z ^ ((m + k) + ((e1 + e2) - (m + k))) * (a0 * b0) := by rw [hsub]
              _ = z ^ (m + k) * (z ^ ((e1 + e2) - (m + k)) * (a0 * b0)) := by rw [pow_add, mul_assoc]
          have hp' : p = z ^ ((e1 + e2) - (m + k)) * (a0 * b0) :=
            mul_left_cancel₀ (pow_ne_zero (m + k) hz.ne_zero) hmulA'
          have hzd : z ∣ p := by
            rw [hp']
            exact dvd_mul_of_dvd_left (dvd_pow_self z (by omega)) _
          exact hzp hzd
        · exact heq
        · exfalso
          have hsub : (e1 + e2) + ((m + k) - (e1 + e2)) = m + k := by omega
          have hmulA' : z ^ (e1 + e2) * (a0 * b0) = z ^ (e1 + e2) * (z ^ ((m + k) - (e1 + e2)) * p) :=
            calc z ^ (e1 + e2) * (a0 * b0) = z ^ (m + k) * p := hmulA.symm
              _ = z ^ ((e1 + e2) + ((m + k) - (e1 + e2))) * p := by rw [hsub]
              _ = z ^ (e1 + e2) * (z ^ ((m + k) - (e1 + e2)) * p) := by rw [pow_add, mul_assoc]
          have hab' : a0 * b0 = z ^ ((m + k) - (e1 + e2)) * p :=
            mul_left_cancel₀ (pow_ne_zero (e1 + e2) hz.ne_zero) hmulA'
          have hzd : z ∣ a0 * b0 := by
            rw [hab']
            exact dvd_mul_of_dvd_left (dvd_pow_self z (by omega)) _
          exact hz_ab hzd
      rw [hexp] at hmulA
      have hpab : p = a0 * b0 := mul_left_cancel₀ (pow_ne_zero (e1 + e2) hz.ne_zero) hmulA
      rcases hp.isUnit_or_isUnit hpab with ha0u | hb0u
      · left
        have hja : IsUnit (j a) := by
          rw [ha_eq, map_mul, map_pow]
          exact (IsLocalization.Away.algebraMap_pow_isUnit (S := B) z e1).mul (ha0u.map j)
        have hxm : IsUnit (x * j z ^ m) := by rwa [ha]
        exact isUnit_of_mul_isUnit_left hxm
      · right
        have hjb : IsUnit (j b) := by
          rw [hb_eq, map_mul, map_pow]
          exact (IsLocalization.Away.algebraMap_pow_isUnit (S := B) z e2).mul (hb0u.map j)
        have hyk : IsUnit (y * j z ^ k) := by rwa [hb]
        exact isUnit_of_mul_isUnit_left hyk
    have hjp_prime : Prime (j p) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hjp_irred
    refine ⟨hp.ne_zero, hp.not_unit, fun u v huv => ?_⟩
    have hj_dvd : j p ∣ j u * j v := by
      rw [← map_mul]; exact map_dvd j huv
    rcases hjp_prime.dvd_or_dvd hj_dvd with ⟨w, hw⟩ | ⟨w, hw⟩
    · left
      obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj z w
      have h1 : j (z ^ n * u) = j (p * c) := by
        calc j (z ^ n * u) = j u * j z ^ n := by simp only [j, map_mul, map_pow]; ring
          _ = (j p * w) * j z ^ n := by rw [hw]
          _ = j p * (w * j z ^ n) := by ring
          _ = j p * j c := by rw [hc]
          _ = j (p * c) := by rw [map_mul]
      exact hdvd_cancel n u ⟨c, hinj h1⟩
    · right
      obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj z w
      have h1 : j (z ^ n * v) = j (p * c) := by
        calc j (z ^ n * v) = j v * j z ^ n := by simp only [j, map_mul, map_pow]; ring
          _ = (j p * w) * j z ^ n := by rw [hw]
          _ = j p * (w * j z ^ n) := by ring
          _ = j p * j c := by rw [hc]
          _ = j (p * c) := by rw [map_mul]
      exact hdvd_cancel n v ⟨c, hinj h1⟩

private noncomputable def locEquivAbstract {k S L1 L2 : Type*} [CommRing k] [CommRing S]
    (mk3 : MvPolynomial (Fin 3) k →+* S) (zS : S) (hzS : zS = mk3 (.X 2))
    [CommRing L1] [Algebra S L1] [IsLocalization.Away zS L1]
    [CommRing L2] [Algebra (MvPolynomial (Fin 2) k) L2]
    [IsLocalization.Away ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 + MvPolynomial.X 1 ^ 3) L2]
    (hmk3_rel : mk3 (.X 0 ^ 2 + .X 1 ^ 3 + .X 2 ^ 7) = 0)
    (hlift : ∀ (g : MvPolynomial (Fin 3) k →+* L2),
      g (.X 0 ^ 2 + .X 1 ^ 3 + .X 2 ^ 7) = 0 →
      { h : S →+* L2 // ∀ p, h (mk3 p) = g p })
    (hext : ∀ {h1 h2 : S →+* L1}, h1.comp mk3 = h2.comp mk3 → h1 = h2) :
    L1 ≃+* L2 := by
  let f2 : MvPolynomial (Fin 2) k := .X 0 ^ 2 + .X 1 ^ 3
  let i1 : S →+* L1 := algebraMap S L1
  let i2 : MvPolynomial (Fin 2) k →+* L2 := algebraMap (MvPolynomial (Fin 2) k) L2
  have huz1 : IsUnit (i1 zS) := IsLocalization.Away.algebraMap_isUnit (S := L1) zS
  have huf2 : IsUnit (i2 f2) := IsLocalization.Away.algebraMap_isUnit (S := L2) f2
  let invz : L1 := IsLocalization.Away.invSelf (S := L1) zS
  have hinvz_mul : i1 zS * invz = 1 := IsLocalization.Away.mul_invSelf (S := L1) zS
  let φ0 : MvPolynomial (Fin 3) k →+* L2 :=
    MvPolynomial.eval₂Hom (i2.comp MvPolynomial.C)
      ![i2 (.X 0) * (-(i2 f2)) ^ 3, i2 (.X 1) * (-(i2 f2)) ^ 2, -(i2 f2)]
  have hφ0_rel : φ0 (.X 0 ^ 2 + .X 1 ^ 3 + .X 2 ^ 7) = 0 := by
    have hf2_eq : i2 f2 = i2 (.X 0) ^ 2 + i2 (.X 1) ^ 3 := by
      change i2 (.X 0 ^ 2 + .X 1 ^ 3) = _
      rw [map_add, map_pow, map_pow]
    rw [map_add, map_add, map_pow, map_pow, map_pow]
    have hx0 : φ0 (.X 0) = i2 (.X 0) * (-(i2 f2)) ^ 3 := by simp [φ0]
    have hx1 : φ0 (.X 1) = i2 (.X 1) * (-(i2 f2)) ^ 2 := by simp [φ0]
    have hx2 : φ0 (.X 2) = -(i2 f2) := by simp [φ0]
    rw [hx0, hx1, hx2, hf2_eq]
    ring
  let φS_pair := hlift φ0 hφ0_rel
  let φS : S →+* L2 := φS_pair.1
  have hφS_mk : ∀ p, φS (mk3 p) = φ0 p := φS_pair.2
  have hφS_z : IsUnit (φS zS) := by
    have : φS zS = -(i2 f2) := by rw [hzS, hφS_mk]; simp [φ0]
    rw [this]; exact huf2.neg
  let Φ : L1 →+* L2 := IsLocalization.Away.lift zS hφS_z
  have hΦ_i1 : ∀ r, Φ (i1 r) = φS r := fun r => IsLocalization.Away.lift_eq zS hφS_z r
  let ψ0 : MvPolynomial (Fin 2) k →+* L1 :=
    MvPolynomial.eval₂Hom (i1.comp (mk3.comp MvPolynomial.C))
      ![i1 (mk3 (.X 0)) * invz ^ 3, i1 (mk3 (.X 1)) * invz ^ 2]
  have hψ0_f2 : ψ0 f2 = -(i1 zS) := by
    have hrel : mk3 (.X 0) ^ 2 + mk3 (.X 1) ^ 3 + zS ^ 7 = 0 := by
      have h0 := hmk3_rel
      rw [map_add, map_add, map_pow, map_pow, map_pow, ← hzS] at h0
      exact h0
    have hrel' : i1 (mk3 (.X 0)) ^ 2 + i1 (mk3 (.X 1)) ^ 3 = -(i1 zS ^ 7) := by
      have h1 := congrArg i1 hrel
      rw [map_add, map_add, map_pow, map_pow, map_pow, map_zero] at h1
      exact eq_neg_of_add_eq_zero_left h1
    change ψ0 (.X 0 ^ 2 + .X 1 ^ 3) = _
    rw [map_add, map_pow, map_pow]
    have hx0 : ψ0 (.X 0) = i1 (mk3 (.X 0)) * invz ^ 3 := by simp [ψ0]
    have hx1 : ψ0 (.X 1) = i1 (mk3 (.X 1)) * invz ^ 2 := by simp [ψ0]
    rw [hx0, hx1]
    calc (i1 (mk3 (.X 0)) * invz ^ 3) ^ 2 + (i1 (mk3 (.X 1)) * invz ^ 2) ^ 3
        = (i1 (mk3 (.X 0)) ^ 2 + i1 (mk3 (.X 1)) ^ 3) * invz ^ 6 := by ring
      _ = -(i1 zS ^ 7) * invz ^ 6 := by rw [hrel']
      _ = -(i1 zS) * (i1 zS * invz) ^ 6 := by ring
      _ = -(i1 zS) := by rw [hinvz_mul, one_pow, mul_one]
  have hψ0_unit : IsUnit (ψ0 f2) := by rw [hψ0_f2]; exact huz1.neg
  let Ψ : L2 →+* L1 := IsLocalization.Away.lift f2 hψ0_unit
  have hΨ_i2 : ∀ p, Ψ (i2 p) = ψ0 p := fun p => IsLocalization.Away.lift_eq f2 hψ0_unit p
  have hΦz : Φ (i1 zS) = -(i2 f2) := by rw [hΦ_i1, hzS, hφS_mk]; simp [φ0]
  have hΦinv : (-(i2 f2)) * Φ invz = 1 := by rw [← hΦz, ← map_mul, hinvz_mul, map_one]
  have hΨf2 : Ψ (i2 f2) = -(i1 zS) := by rw [hΨ_i2, hψ0_f2]
  have hΦΨ : Φ.comp Ψ = RingHom.id L2 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f2)
    apply MvPolynomial.ringHom_ext
    · intro c
      change Φ (Ψ (i2 (MvPolynomial.C c))) = i2 (MvPolynomial.C c)
      rw [hΨ_i2]
      have hc : ψ0 (MvPolynomial.C c) = i1 (mk3 (MvPolynomial.C c)) := by simp [ψ0]
      rw [hc, hΦ_i1, hφS_mk]
      simp [φ0]
    · intro j
      change Φ (Ψ (i2 (MvPolynomial.X j))) = i2 (MvPolynomial.X j)
      rw [hΨ_i2]
      fin_cases j
      · change Φ (ψ0 (.X 0)) = i2 (.X 0)
        have hx : ψ0 (.X 0) = i1 (mk3 (.X 0)) * invz ^ 3 := by simp [ψ0]
        rw [hx, map_mul, map_pow, hΦ_i1, hφS_mk]
        have hfx : φ0 (.X 0) = i2 (.X 0) * (-(i2 f2)) ^ 3 := by simp [φ0]
        rw [hfx]
        calc i2 (.X 0) * (-(i2 f2)) ^ 3 * Φ invz ^ 3
            = i2 (.X 0) * (-(i2 f2) * Φ invz) ^ 3 := by ring
          _ = i2 (.X 0) := by rw [hΦinv, one_pow, mul_one]
      · change Φ (ψ0 (.X 1)) = i2 (.X 1)
        have hy : ψ0 (.X 1) = i1 (mk3 (.X 1)) * invz ^ 2 := by simp [ψ0]
        rw [hy, map_mul, map_pow, hΦ_i1, hφS_mk]
        have hfy : φ0 (.X 1) = i2 (.X 1) * (-(i2 f2)) ^ 2 := by simp [φ0]
        rw [hfy]
        calc i2 (.X 1) * (-(i2 f2)) ^ 2 * Φ invz ^ 2
            = i2 (.X 1) * (-(i2 f2) * Φ invz) ^ 2 := by ring
          _ = i2 (.X 1) := by rw [hΦinv, one_pow, mul_one]
  have hΨΦ : Ψ.comp Φ = RingHom.id L1 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers zS)
    apply hext
    apply MvPolynomial.ringHom_ext
    · intro c
      change Ψ (Φ (i1 (mk3 (MvPolynomial.C c)))) = i1 (mk3 (MvPolynomial.C c))
      rw [hΦ_i1, hφS_mk]
      have hc : φ0 (MvPolynomial.C c) = i2 (MvPolynomial.C c) := by simp [φ0]
      rw [hc, hΨ_i2]
      simp [ψ0]
    · intro j
      change Ψ (Φ (i1 (mk3 (MvPolynomial.X j)))) = i1 (mk3 (MvPolynomial.X j))
      rw [hΦ_i1, hφS_mk]
      fin_cases j
      · change Ψ (φ0 (.X 0)) = i1 (mk3 (.X 0))
        have hx : φ0 (.X 0) = i2 (.X 0) * (-(i2 f2)) ^ 3 := by simp [φ0]
        rw [hx, map_mul, map_pow, map_neg, hΨ_i2, hΨf2, neg_neg]
        have hpx : ψ0 (.X 0) = i1 (mk3 (.X 0)) * invz ^ 3 := by simp [ψ0]
        rw [hpx]
        calc i1 (mk3 (.X 0)) * invz ^ 3 * i1 zS ^ 3
            = i1 (mk3 (.X 0)) * (i1 zS * invz) ^ 3 := by ring
          _ = i1 (mk3 (.X 0)) := by rw [hinvz_mul, one_pow, mul_one]
      · change Ψ (φ0 (.X 1)) = i1 (mk3 (.X 1))
        have hy : φ0 (.X 1) = i2 (.X 1) * (-(i2 f2)) ^ 2 := by simp [φ0]
        rw [hy, map_mul, map_pow, map_neg, hΨ_i2, hΨf2, neg_neg]
        have hpy : ψ0 (.X 1) = i1 (mk3 (.X 1)) * invz ^ 2 := by simp [ψ0]
        rw [hpy]
        calc i1 (mk3 (.X 1)) * invz ^ 2 * i1 zS ^ 2
            = i1 (mk3 (.X 1)) * (i1 zS * invz) ^ 2 := by ring
          _ = i1 (mk3 (.X 1)) := by rw [hinvz_mul, one_pow, mul_one]
      · change Ψ (φ0 (.X 2)) = i1 (mk3 (.X 2))
        have hz : φ0 (.X 2) = -(i2 f2) := by simp [φ0]
        rw [hz, map_neg, hΨf2, neg_neg, hzS]
  exact RingEquiv.ofHomInv Φ Ψ hΨΦ hΦΨ

private lemma Rk_isDomain_and_ufd (k : Type*) [Field k] :
    ∃ (_ : IsDomain (Rk k)), UniqueFactorizationMonoid (Rk k) := by
  have hf3p : Prime ((MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ^ 2 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 7) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp f3_irreducible
  haveI : (Ideal.span {((MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ^ 2 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 7)} :
      Ideal (MvPolynomial (Fin 3) k)).IsPrime :=
    (Ideal.span_singleton_prime hf3p.ne_zero).mpr hf3p
  haveI hdomR : IsDomain (Rk k) := Ideal.Quotient.isDomain _
  haveI : IsNoetherianRing (MvPolynomial (Fin 3) k) := MvPolynomial.isNoetherianRing_fin
  haveI : IsNoetherianRing (Rk k) := Ideal.Quotient.isNoetherianRing _
  haveI : WfDvdMonoid (Rk k) := IsNoetherianRing.wfDvdMonoid
  have hf2p : Prime ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 + MvPolynomial.X 1 ^ 3) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp f2_irreducible
  haveI : (Ideal.span {((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 + MvPolynomial.X 1 ^ 3)} :
      Ideal (MvPolynomial (Fin 2) k)).IsPrime :=
    (Ideal.span_singleton_prime hf2p.ne_zero).mpr hf2p
  haveI hdomQ2 : IsDomain (MvPolynomial (Fin 2) k ⧸ Ideal.span {((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 + MvPolynomial.X 1 ^ 3)}) :=
    Ideal.Quotient.isDomain _
  have hdomQz : IsDomain (Rk k ⧸ Ideal.span {zk k}) :=
    Function.Injective.isDomain (zk_quotient_equiv k).toRingHom (zk_quotient_equiv k).injective
  have hzprime : Prime (zk k) :=
    (Ideal.span_singleton_prime (zk_ne_zero k)).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hdomQz)
  letI : IsDomain (Localization.Away ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 + MvPolynomial.X 1 ^ 3)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf2p.ne_zero)
  have hufd2 : UniqueFactorizationMonoid
      (Localization.Away ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 + MvPolynomial.X 1 ^ 3)) :=
    isLocalization_away_ufd _ hf2p.ne_zero
  letI : IsDomain (Localization.Away (zk k)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Rk k)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hzprime.ne_zero)
  let eLoc : Localization.Away (zk k) ≃+*
      Localization.Away ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 + MvPolynomial.X 1 ^ 3) :=
    locEquivAbstract (k := k) (S := Rk k) (L1 := Localization.Away (zk k))
      (L2 := Localization.Away ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 + MvPolynomial.X 1 ^ 3))
      (Ideal.Quotient.mk _) (zk k) rfl
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
      (fun g hg => ⟨Ideal.Quotient.lift _ g (fun a ha => by
        rw [Ideal.mem_span_singleton] at ha
        rcases ha with ⟨q, rfl⟩
        rw [map_mul, hg, zero_mul]), fun _ => rfl⟩)
      (fun h => Ideal.Quotient.ringHom_ext h)
  haveI : UniqueFactorizationMonoid (Localization.Away (zk k)) :=
    MulEquiv.uniqueFactorizationMonoid eLoc.symm.toMulEquiv hufd2
  exact ⟨hdomR, nagata_ufd_criterion (B := Localization.Away (zk k)) (zk k) hzprime⟩

/--
$\mathbb{C}[x, y, z] / (x^2 + y^3 + z^7)$ is a UFD.
-/
theorem quotient_not_UFD :
    ∃ (h : IsDomain R),
    (UniqueFactorizationMonoid R) :=
  Rk_isDomain_and_ufd ℂ
