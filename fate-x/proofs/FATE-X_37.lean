import Mathlib

/--
Let $R=\mathbb{C}[x_{11},x_{12},\dots,x_{1n},x_{21},x_{22},\dots,
x_{2n},\dots,x_{n1},x_{n2},\dots,x_{nn}]/(\det(x_{ij})-1)$.
-/
abbrev QuotDetSubOne (n : ℕ) : Type := MvPolynomial ((Fin n) × (Fin n)) ℂ ⧸ Ideal.span {
      Matrix.det (fun (i : Fin n) ↦ (fun (j : Fin n) ↦ (.X ⟨i, j⟩ : (MvPolynomial ((Fin n) × (Fin n)) ℂ)))) - .C 1}

namespace FateX37

open scoped Matrix

private lemma map_det_eq {n : Type*} [Fintype n] [DecidableEq n] {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix n n R) :
    f M.det = (M.map f).det :=
  RingHom.map_det f M

private lemma awayLift_apply {R P : Type*} [CommRing R] [CommRing P]
    (f : R →+* P) (r : R) (hr : IsUnit (f r)) (a : R) :
    Localization.awayLift f r hr (algebraMap R (Localization.Away r) a) = f a :=
  IsLocalization.Away.lift_eq r hr a

/-! ### Module 1: General Commutative Algebra Lemmas -/

private lemma ufm_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [UniqueFactorizationMonoid A] (e : A ≃+* B) : UniqueFactorizationMonoid B := by
  classical
  refine UniqueFactorizationMonoid.of_exists_prime_factors fun b hb => ?_
  have hb' : e.symm b ≠ 0 := by
    intro h0
    apply hb
    have := congrArg e h0
    simpa using this
  obtain ⟨f, hf_prime, hf_assoc⟩ :=
    UniqueFactorizationMonoid.iff_exists_prime_factors.mp inferInstance (e.symm b) hb'
  refine ⟨f.map e, ?_, ?_⟩
  · intro q hq
    rw [Multiset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hp' := hf_prime p hp
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      exact hp'.1 (e.injective (by simpa using h0))
    · intro hu
      obtain ⟨u, hu⟩ := hu
      apply hp'.2.1
      refine isUnit_iff_exists_inv.mpr ⟨e.symm (u⁻¹ : Bˣ).1, ?_⟩
      have h1 : e (p * e.symm (u⁻¹ : Bˣ).1) = e 1 := by
        rw [map_mul, e.apply_symm_apply, map_one, ← hu]
        exact u.mul_inv
      exact e.injective h1
    · intro x y hxy
      obtain ⟨z, hz⟩ := hxy
      have h1 : p ∣ e.symm x * e.symm y := ⟨e.symm z, by
        have := congrArg e.symm hz
        simpa [map_mul] using this⟩
      rcases hp'.2.2 (e.symm x) (e.symm y) h1 with ⟨w, hw⟩ | ⟨w, hw⟩
      · left; refine ⟨e w, ?_⟩
        have := congrArg e hw
        simpa [map_mul] using this
      · right; refine ⟨e w, ?_⟩
        have := congrArg e hw
        simpa [map_mul] using this
  · obtain ⟨u, hu⟩ := hf_assoc
    refine ⟨Units.map e.toMonoidHom u, ?_⟩
    have h1 := congrArg e hu
    simp only [map_mul, map_multiset_prod, e.apply_symm_apply] at h1
    exact h1

private lemma isDomain_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    (e : A ≃+* B) : IsDomain B := by
  haveI : Nontrivial B := ⟨⟨e 0, e 1, fun h => zero_ne_one (e.injective h)⟩⟩
  haveI : NoZeroDivisors B := ⟨fun {x y} hxy => by
    have h1 : e.symm x * e.symm y = 0 := by rw [← map_mul, hxy, map_zero]
    rcases mul_eq_zero.mp h1 with hx | hy
    · left; exact e.symm.injective (by simpa using hx)
    · right; exact e.symm.injective (by simpa using hy)⟩
  exact NoZeroDivisors.to_isDomain B

private lemma mvPolynomial_ufm_fin : ∀ (m : ℕ), UniqueFactorizationMonoid (MvPolynomial (Fin m) ℂ)
  | 0 => by
    let e : ℂ ≃+* MvPolynomial (Fin 0) ℂ := (MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).symm
    exact ufm_of_ringEquiv e
  | m + 1 => by
    haveI : UniqueFactorizationMonoid (MvPolynomial (Fin m) ℂ) := mvPolynomial_ufm_fin m
    let e : Polynomial (MvPolynomial (Fin m) ℂ) ≃+* MvPolynomial (Fin (m + 1)) ℂ :=
      (MvPolynomial.finSuccEquiv ℂ m).symm.toRingEquiv
    exact ufm_of_ringEquiv e

private lemma mvPolynomial_ufm {σ : Type*} [Fintype σ] :
    UniqueFactorizationMonoid (MvPolynomial σ ℂ) := by
  haveI : UniqueFactorizationMonoid (MvPolynomial (Fin (Fintype.card σ)) ℂ) :=
    mvPolynomial_ufm_fin (Fintype.card σ)
  let e : MvPolynomial (Fin (Fintype.card σ)) ℂ ≃+* MvPolynomial σ ℂ :=
    (MvPolynomial.renameEquiv ℂ (Fintype.equivFin σ).symm).toRingEquiv
  exact ufm_of_ringEquiv e

private lemma mvPolynomial_isNoetherianRing {σ : Type*} [Fintype σ] :
    IsNoetherianRing (MvPolynomial σ ℂ) := by
  let e : MvPolynomial (Fin (Fintype.card σ)) ℂ ≃+* MvPolynomial σ ℂ :=
    (MvPolynomial.renameEquiv ℂ (Fintype.equivFin σ).symm).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective

private lemma isDomain_localization_away {R : Type*} [CommRing R] [IsDomain R] {m : R} (hm : m ≠ 0) :
    IsDomain (Localization.Away m) := by
  have hle : Submonoid.powers m ≤ nonZeroDivisors R := by
    intro x hx
    rcases hx with ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hm)
  have hι_inj : Function.Injective (algebraMap R (Localization.Away m)) :=
    IsLocalization.injective (Localization.Away m) hle
  haveI : Nontrivial (Localization.Away m) :=
    ⟨⟨algebraMap R _ 0, algebraMap R _ 1, fun h => zero_ne_one (hι_inj h)⟩⟩
  have hιm_unit : IsUnit (algebraMap R (Localization.Away m) m) :=
    IsLocalization.Away.algebraMap_isUnit m
  haveI : NoZeroDivisors (Localization.Away m) := ⟨fun {x y} hxy => by
    obtain ⟨⟨a, ⟨_, ⟨i, rfl⟩⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers m) x
    obtain ⟨⟨b, ⟨_, ⟨j, rfl⟩⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers m) y
    have hx' : x * algebraMap R (Localization.Away m) (m ^ i) = algebraMap R _ a := hx
    have hy' : y * algebraMap R (Localization.Away m) (m ^ j) = algebraMap R _ b := hy
    have hmul : algebraMap R (Localization.Away m) (a * b) = 0 := by
      rw [map_mul, ← hx', ← hy']
      calc x * algebraMap R _ (m ^ i) * (y * algebraMap R _ (m ^ j))
          = (x * y) * (algebraMap R _ (m ^ i) * algebraMap R _ (m ^ j)) := by ring
        _ = 0 := by rw [hxy, zero_mul]
    have hab : a * b = 0 := hι_inj (by simpa using hmul)
    rcases mul_eq_zero.mp hab with rfl | rfl
    · left
      obtain ⟨u, hu⟩ := hιm_unit.pow i
      have h2 : x * (u : Localization.Away m) = 0 := by
        rw [hu, ← map_pow]; simpa using hx'
      calc x = x * (u : Localization.Away m) * (u⁻¹ : _ˣ).1 := by rw [mul_assoc, u.mul_inv, mul_one]
        _ = 0 := by rw [h2, zero_mul]
    · right
      obtain ⟨u, hu⟩ := hιm_unit.pow j
      have h2 : y * (u : Localization.Away m) = 0 := by
        rw [hu, ← map_pow]; simpa using hy'
      calc y = y * (u : Localization.Away m) * (u⁻¹ : _ˣ).1 := by rw [mul_assoc, u.mul_inv, mul_one]
        _ = 0 := by rw [h2, zero_mul]⟩
  exact NoZeroDivisors.to_isDomain (Localization.Away m)

private lemma multiset_prod_isUnit {M : Type*} [CommMonoid M] (s : Multiset M)
    (hs : ∀ q ∈ s, IsUnit q) : IsUnit s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hs a (Multiset.mem_cons_self a s)).mul (ih fun q hq => hs q (Multiset.mem_cons_of_mem hq))

private lemma ufm_localization_away {B : Type*} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] {m : B} (hm : m ≠ 0) [IsDomain (Localization.Away m)] :
    UniqueFactorizationMonoid (Localization.Away m) := by
  classical
  let ι : B →+* Localization.Away m := algebraMap B (Localization.Away m)
  have hle : Submonoid.powers m ≤ nonZeroDivisors B := by
    intro x hx; rcases hx with ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hm)
  have hι_inj : Function.Injective ι := IsLocalization.injective (Localization.Away m) hle
  have hιm_unit : IsUnit (ι m) := IsLocalization.Away.algebraMap_isUnit m
  have hprime_or_unit : ∀ p : B, Prime p → IsUnit (ι p) ∨ Prime (ι p) := by
    intro p hp
    by_cases hu : IsUnit (ι p)
    · exact Or.inl hu
    · right
      refine ⟨fun h0 => hp.1 (hι_inj (by simpa using h0)), hu, ?_⟩
      intro y z hyz
      obtain ⟨⟨a, ⟨_, ⟨k₁, rfl⟩⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers m) y
      obtain ⟨⟨c, ⟨_, ⟨k₂, rfl⟩⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers m) z
      obtain ⟨w, hw⟩ := hyz
      obtain ⟨⟨d, ⟨_, ⟨k₃, rfl⟩⟩⟩, hwd⟩ := IsLocalization.surj (Submonoid.powers m) w
      have hy' : y * ι (m ^ k₁) = ι a := hy
      have hz' : z * ι (m ^ k₂) = ι c := hz
      have hw' : w * ι (m ^ k₃) = ι d := hwd
      have hmul : ι (p * d * m ^ (k₁ + k₂)) = ι (a * c * m ^ k₃) := by
        calc ι (p * d * m ^ (k₁ + k₂))
            = ι p * ι d * (ι (m ^ k₁) * ι (m ^ k₂)) := by
              rw [pow_add, map_mul, map_mul, map_mul]
          _ = ι p * (w * ι (m ^ k₃)) * (ι (m ^ k₁) * ι (m ^ k₂)) := by rw [hw']
          _ = (ι p * w) * ι (m ^ k₁) * ι (m ^ k₂) * ι (m ^ k₃) := by ring
          _ = (y * z) * ι (m ^ k₁) * ι (m ^ k₂) * ι (m ^ k₃) := by rw [← hw]
          _ = (y * ι (m ^ k₁)) * (z * ι (m ^ k₂)) * ι (m ^ k₃) := by ring
          _ = ι (a * c * m ^ k₃) := by rw [hy', hz']; simp [map_mul]
      have hEq : p * d * m ^ (k₁ + k₂) = a * c * m ^ k₃ := hι_inj hmul
      have hdvd : p ∣ a * c * m ^ k₃ := ⟨d * m ^ (k₁ + k₂), by rw [← hEq]; ring⟩
      rcases hp.dvd_or_dvd hdvd with hac | hmk
      · rcases hp.dvd_or_dvd hac with ⟨q, hq⟩ | ⟨q, hq⟩
        · left
          obtain ⟨um, hum⟩ := hιm_unit.pow k₁
          refine ⟨ι q * (um⁻¹ : (Localization.Away m)ˣ).1, ?_⟩
          have hy'' : y * (um : Localization.Away m) = ι a := by
            rw [hum, ← map_pow]; exact hy'
          calc y = y * (um : Localization.Away m) * (um⁻¹ : (Localization.Away m)ˣ).1 := by
                rw [mul_assoc, um.mul_inv, mul_one]
            _ = ι (p * q) * (um⁻¹ : (Localization.Away m)ˣ).1 := by rw [hy'', hq]
            _ = ι p * (ι q * (um⁻¹ : (Localization.Away m)ˣ).1) := by rw [map_mul, mul_assoc]
        · right
          obtain ⟨um, hum⟩ := hιm_unit.pow k₂
          refine ⟨ι q * (um⁻¹ : (Localization.Away m)ˣ).1, ?_⟩
          have hz'' : z * (um : Localization.Away m) = ι c := by
            rw [hum, ← map_pow]; exact hz'
          calc z = z * (um : Localization.Away m) * (um⁻¹ : (Localization.Away m)ˣ).1 := by
                rw [mul_assoc, um.mul_inv, mul_one]
            _ = ι (p * q) * (um⁻¹ : (Localization.Away m)ˣ).1 := by rw [hz'', hq]
            _ = ι p * (ι q * (um⁻¹ : (Localization.Away m)ˣ).1) := by rw [map_mul, mul_assoc]
      · exfalso
        apply hu
        obtain ⟨q, hq⟩ := hmk
        have h1 : ι p ∣ ι m ^ k₃ := ⟨ι q, by rw [← map_pow, hq, map_mul]⟩
        exact isUnit_of_dvd_unit h1 (hιm_unit.pow k₃)
  refine UniqueFactorizationMonoid.of_exists_prime_factors fun x hx => ?_
  obtain ⟨⟨b, ⟨_, ⟨k, rfl⟩⟩⟩, hxb⟩ := IsLocalization.surj (Submonoid.powers m) x
  have hxb' : x * ι (m ^ k) = ι b := hxb
  have hb0 : b ≠ 0 := by
    intro h0
    apply hx
    have h1 : x * ι (m ^ k) = 0 := by rw [hxb', h0, map_zero]
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h (by rw [map_pow]; exact (hιm_unit.pow k).ne_zero)
  obtain ⟨f, hf_prime, hf_assoc⟩ :=
    UniqueFactorizationMonoid.iff_exists_prime_factors.mp inferInstance b hb0
  let f₁ := (f.map ι).filter (fun q => ¬ IsUnit q)
  refine ⟨f₁, ?_, ?_⟩
  · intro q hq
    rw [Multiset.mem_filter, Multiset.mem_map] at hq
    obtain ⟨⟨p, hp, rfl⟩, hnu⟩ := hq
    rcases hprime_or_unit p (hf_prime p hp) with hu | hpr
    · exact absurd hu hnu
    · exact hpr
  · have hsplit : (f.map ι).prod = f₁.prod * ((f.map ι).filter (fun q => IsUnit q)).prod := by
      have h1 := Multiset.filter_add_not (fun q : Localization.Away m => ¬ IsUnit q) (f.map ι)
      have h2 := congrArg Multiset.prod h1
      simpa [f₁, not_not, Multiset.prod_add] using h2.symm
    have hu_filt : IsUnit ((f.map ι).filter (fun q => IsUnit q)).prod :=
      multiset_prod_isUnit _ (fun q hq => (Multiset.mem_filter.mp hq).2)
    obtain ⟨u, hu⟩ := hf_assoc
    obtain ⟨v, hv⟩ := hu_filt
    obtain ⟨um, hum⟩ := hιm_unit.pow k
    have hxb'' : x * (um : Localization.Away m) = ι b := by
      rw [hum, ← map_pow]; exact hxb'
    refine ⟨v * Units.map ι.toMonoidHom u * um⁻¹, ?_⟩
    have hcalc : f₁.prod * (v : Localization.Away m) * (ι (u : B)) = ι b := by
      rw [hv, ← hsplit, ← map_multiset_prod, ← map_mul, hu]
    calc f₁.prod * ↑(v * Units.map ι.toMonoidHom u * um⁻¹)
        = (f₁.prod * (v : Localization.Away m) * ι (u : B)) * (um⁻¹ : _ˣ).1 := by
          simp [mul_assoc]
      _ = ι b * (um⁻¹ : _ˣ).1 := by rw [hcalc]
      _ = x * (um : Localization.Away m) * (um⁻¹ : _ˣ).1 := by rw [← hxb'']
      _ = x := by rw [mul_assoc, um.mul_inv, mul_one]

/-- Nagata's criterion for a single prime element in a Noetherian integral domain. -/
private lemma ufm_of_prime_localization_away {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {m : R} (hm : Prime m) [IsDomain (Localization.Away m)]
    (hufd : UniqueFactorizationMonoid (Localization.Away m)) :
    UniqueFactorizationMonoid R := by
  classical
  haveI : WfDvdMonoid R := IsNoetherianRing.wfDvdMonoid
  let ι : R →+* Localization.Away m := algebraMap R (Localization.Away m)
  have hle : Submonoid.powers m ≤ nonZeroDivisors R := by
    intro x hx; rcases hx with ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hm.ne_zero)
  have hι_inj : Function.Injective ι := IsLocalization.injective (Localization.Away m) hle
  have hιm_unit : IsUnit (ι m) := IsLocalization.Away.algebraMap_isUnit m
  have hpull : ∀ (k : ℕ) (a b c : R), m ^ k * a = b * c →
      ∃ (i j : ℕ) (b' c' : R), b = m ^ i * b' ∧ c = m ^ j * c' ∧ a = b' * c' := by
    intro k
    induction k with
    | zero =>
      intro a b c h
      exact ⟨0, 0, b, c, by simp, by simp, by simpa using h⟩
    | succ k ih =>
      intro a b c h
      have hdvd : m ∣ b * c := ⟨m ^ k * a, by rw [← h, pow_succ']; ring⟩
      rcases hm.dvd_or_dvd hdvd with ⟨b₁, rfl⟩ | ⟨c₁, rfl⟩
      · have h1 : m * (m ^ k * a) = m * (b₁ * c) := by
          calc m * (m ^ k * a) = m ^ (k + 1) * a := by rw [pow_succ']; ring
            _ = m * b₁ * c := h
            _ = m * (b₁ * c) := by ring
        obtain ⟨i, j, b', c', hb', hc', ha'⟩ := ih a b₁ c (mul_left_cancel₀ hm.ne_zero h1)
        refine ⟨i + 1, j, b', c', ?_, hc', ha'⟩
        rw [hb', pow_succ']; ring
      · have h1 : m * (m ^ k * a) = m * (b * c₁) := by
          calc m * (m ^ k * a) = m ^ (k + 1) * a := by rw [pow_succ']; ring
            _ = b * (m * c₁) := h
            _ = m * (b * c₁) := by ring
        obtain ⟨i, j, b', c', hb', hc', ha'⟩ := ih a b c₁ (mul_left_cancel₀ hm.ne_zero h1)
        refine ⟨i, j + 1, b', c', hb', ?_, ha'⟩
        rw [hc', pow_succ']; ring
  have hcancel_m : ∀ (k : ℕ) (a b : R), ¬ (m ∣ a) → a ∣ m ^ k * b → a ∣ b := by
    intro k
    induction k with
    | zero => intro a b _ h; simpa using h
    | succ k ih =>
      intro a b hna ⟨d, hd⟩
      have hmd : m ∣ a * d := ⟨m ^ k * b, by rw [← hd, pow_succ']; ring⟩
      rcases hm.dvd_or_dvd hmd with hma | ⟨d', rfl⟩
      · exact absurd hma hna
      · have h1 : m * (m ^ k * b) = m * (a * d') := by
          calc m * (m ^ k * b) = m ^ (k + 1) * b := by rw [pow_succ']; ring
            _ = a * (m * d') := hd
            _ = m * (a * d') := by ring
        exact ih a b hna ⟨d', mul_left_cancel₀ hm.ne_zero h1⟩
  have hirr_prime : ∀ a : R, Irreducible a → Prime a := by
    intro a ha
    by_cases hma : m ∣ a
    · obtain ⟨u, rfl⟩ := hma
      rcases ha.isUnit_or_isUnit rfl with hmu | hu
      · exact absurd hmu hm.not_unit
      · exact (Associated.prime ⟨hu.unit, rfl⟩ hm)
    · have hιa_not_unit : ¬ IsUnit (ι a) := by
        intro hu
        obtain ⟨u, hu⟩ := hu
        obtain ⟨⟨d, ⟨_, ⟨k, rfl⟩⟩⟩, hd⟩ := IsLocalization.surj (Submonoid.powers m) (u⁻¹ : _ˣ).1
        have hd' : (u⁻¹ : _ˣ).1 * ι (m ^ k) = ι d := hd
        have h1 : ι (a * d) = ι (m ^ k) := by
          rw [map_mul, ← hd', ← mul_assoc, ← hu, u.mul_inv, one_mul]
        have hdvd : a ∣ m ^ k * 1 := ⟨d, by rw [mul_one]; exact (hι_inj h1).symm⟩
        exact ha.not_unit (isUnit_of_dvd_one (hcancel_m k a 1 hma hdvd))
      have hιa_irr : Irreducible (ι a) := by
        refine ⟨hιa_not_unit, ?_⟩
        intro x y hxy
        obtain ⟨⟨b, ⟨_, ⟨i, rfl⟩⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers m) x
        obtain ⟨⟨c, ⟨_, ⟨j, rfl⟩⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers m) y
        have hx' : x * ι (m ^ i) = ι b := hx
        have hy' : y * ι (m ^ j) = ι c := hy
        have hEq : m ^ (i + j) * a = b * c := by
          apply hι_inj
          calc ι (m ^ (i + j) * a) = ι (m ^ i) * ι (m ^ j) * ι a := by
                rw [pow_add, map_mul, map_mul]
            _ = (x * ι (m ^ i)) * (y * ι (m ^ j)) := by rw [hxy]; ring
            _ = ι (b * c) := by rw [hx', hy', map_mul]
        obtain ⟨i', j', b', c', rfl, rfl, ha'⟩ := hpull (i + j) a b c hEq
        rcases ha.isUnit_or_isUnit ha' with hub' | huc'
        · left
          have h1 : x * ι (m ^ i) = ι m ^ i' * ι b' := by
            rw [← map_pow, ← map_mul]; exact hx'
          have h2 : IsUnit (x * ι (m ^ i)) := by
            rw [h1]; exact (hιm_unit.pow i').mul (hub'.map ι)
          exact isUnit_of_mul_isUnit_left h2
        · right
          have h1 : y * ι (m ^ j) = ι m ^ j' * ι c' := by
            rw [← map_pow, ← map_mul]; exact hy'
          have h2 : IsUnit (y * ι (m ^ j)) := by
            rw [h1]; exact (hιm_unit.pow j').mul (huc'.map ι)
          exact isUnit_of_mul_isUnit_left h2
      have hιa_prime : Prime (ι a) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hιa_irr
      refine ⟨ha.ne_zero, ha.not_unit, ?_⟩
      intro b c hbc
      have hιbc : ι a ∣ ι b * ι c := by
        obtain ⟨d, hd⟩ := hbc
        exact ⟨ι d, by rw [← map_mul, ← map_mul, hd]⟩
      rcases hιa_prime.dvd_or_dvd hιbc with ⟨w, hw⟩ | ⟨w, hw⟩
      · left
        obtain ⟨⟨d, ⟨_, ⟨k, rfl⟩⟩⟩, hwd⟩ := IsLocalization.surj (Submonoid.powers m) w
        have hwd' : w * ι (m ^ k) = ι d := hwd
        have h1 : m ^ k * b = a * d := by
          apply hι_inj
          calc ι (m ^ k * b) = ι b * ι (m ^ k) := by rw [map_mul, mul_comm]
            _ = ι a * (w * ι (m ^ k)) := by rw [hw, mul_assoc]
            _ = ι (a * d) := by rw [hwd', map_mul]
        exact hcancel_m k a b hma ⟨d, h1⟩
      · right
        obtain ⟨⟨d, ⟨_, ⟨k, rfl⟩⟩⟩, hwd⟩ := IsLocalization.surj (Submonoid.powers m) w
        have hwd' : w * ι (m ^ k) = ι d := hwd
        have h1 : m ^ k * c = a * d := by
          apply hι_inj
          calc ι (m ^ k * c) = ι c * ι (m ^ k) := by rw [map_mul, mul_comm]
            _ = ι a * (w * ι (m ^ k)) := by rw [hw, mul_assoc]
            _ = ι (a * d) := by rw [hwd', map_mul]
        exact hcancel_m k a c hma ⟨d, h1⟩
  refine UniqueFactorizationMonoid.of_exists_prime_factors fun x hx => ?_
  obtain ⟨f, hf_irr, hf_assoc⟩ := WfDvdMonoid.exists_factors x hx
  exact ⟨f, fun p hp => hirr_prime p (hf_irr p hp), hf_assoc⟩

/-- Gluing Lemma: if `{s_t}_{t ∈ I}` generate `(1)`, each `Q[s_t⁻¹]` is a domain, and
each `s_{t'}` maps to a nonzero element in `Q[s_t⁻¹]`, then `Q` is an integral domain. -/
private lemma isDomain_of_localization_away {Q : Type*} [CommRing Q] {ι : Type*}
    (I : Finset ι) (hI : I.Nonempty) (s a : ι → Q)
    (hsum : ∑ t ∈ I, a t * s t = 1)
    (hdom : ∀ t ∈ I, IsDomain (Localization.Away (s t)))
    (hne : ∀ t ∈ I, ∀ t' ∈ I, algebraMap Q (Localization.Away (s t)) (s t') ≠ 0) :
    IsDomain Q := by
  haveI : Nontrivial Q := by
    obtain ⟨t₀, ht₀⟩ := hI
    haveI : IsDomain (Localization.Away (s t₀)) := hdom t₀ ht₀
    exact RingHom.domain_nontrivial (algebraMap Q (Localization.Away (s t₀)))
  have hzero : ∀ z : Q, (∀ t ∈ I, algebraMap Q (Localization.Away (s t)) z = 0) → z = 0 := by
    intro z hz
    let J : Ideal Q :=
      { carrier := { r : Q | r * z = 0 }
        add_mem' := fun {x y} hx hy => by
          change (x + y) * z = 0
          rw [add_mul, hx, hy, add_zero]
        zero_mem' := by change 0 * z = 0; simp
        smul_mem' := fun c {x} hx => by
          change (c * x) * z = 0
          rw [mul_assoc, hx, mul_zero] }
    have hs_rad : ∀ t ∈ I, s t ∈ J.radical := by
      intro t ht
      have h0 := (IsLocalization.map_eq_zero_iff (Submonoid.powers (s t))
        (Localization.Away (s t)) z).mp (hz t ht)
      obtain ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ := h0
      exact ⟨k, hk⟩
    have h1_rad : (1 : Q) ∈ J.radical := by
      rw [← hsum]
      exact J.radical.sum_mem fun t ht => J.radical.mul_mem_left (a t) (hs_rad t ht)
    obtain ⟨m, hm⟩ := h1_rad
    rw [one_pow] at hm
    simpa [J] using hm
  haveI : NoZeroDivisors Q := ⟨fun {x y} hxy => by
    by_contra hboth
    push_neg at hboth
    obtain ⟨hx, hy⟩ := hboth
    have hex_x : ∃ t ∈ I, algebraMap Q (Localization.Away (s t)) x ≠ 0 := by
      by_contra hno; push_neg at hno; exact hx (hzero x hno)
    have hex_y : ∃ t' ∈ I, algebraMap Q (Localization.Away (s t')) y ≠ 0 := by
      by_contra hno; push_neg at hno; exact hy (hzero y hno)
    obtain ⟨t, ht, hxt⟩ := hex_x
    obtain ⟨t', ht', hyt'⟩ := hex_y
    haveI : IsDomain (Localization.Away (s t)) := hdom t ht
    haveI : IsDomain (Localization.Away (s t')) := hdom t' ht'
    have hmul_t : algebraMap Q (Localization.Away (s t)) x *
        algebraMap Q (Localization.Away (s t)) y = 0 := by
      rw [← map_mul, hxy, map_zero]
    have hyt0 : algebraMap Q (Localization.Away (s t)) y = 0 :=
      (mul_eq_zero.mp hmul_t).resolve_left hxt
    obtain ⟨⟨_, ⟨k, rfl⟩⟩, hky⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (s t)) (Localization.Away (s t)) y).mp hyt0
    have hmul_t' : (algebraMap Q (Localization.Away (s t')) (s t)) ^ k *
        algebraMap Q (Localization.Away (s t')) y = 0 := by
      rw [← map_pow, ← map_mul, hky, map_zero]
    rcases mul_eq_zero.mp hmul_t' with hpow | hy0
    · exact hne t' ht' t ht (pow_eq_zero hpow)
    · exact hyt' hy0⟩
  exact NoZeroDivisors.to_isDomain Q

/-! ### Module 2: Matrix Equivalences, Cofactor Expansion & Universal Test Matrix -/

private def fIdx {k : ℕ} (idx : Fin (k + 1)) : Fin 2 ⊕ Fin k → Fin (k + 2)
  | Sum.inl 0 => 0
  | Sum.inl 1 => idx.succ
  | Sum.inr r => (idx.succAbove r).succ

private noncomputable def eIdx {k : ℕ} (idx : Fin (k + 1)) : Fin 2 ⊕ Fin k ≃ Fin (k + 2) :=
  Equiv.ofBijective (fIdx idx) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp; omega⟩
    intro a b hab
    rcases a with a | r <;> rcases b with b | s
    · fin_cases a <;> fin_cases b
      · rfl
      · exfalso; exact Fin.succ_ne_zero idx hab.symm
      · exfalso; exact Fin.succ_ne_zero idx hab
      · rfl
    · fin_cases a
      · exfalso; exact Fin.succ_ne_zero _ hab.symm
      · exfalso; exact (Fin.succAbove_ne idx s).symm (Fin.succ_injective _ hab)
    · fin_cases b
      · exfalso; exact Fin.succ_ne_zero _ hab
      · exfalso; exact Fin.succAbove_ne idx r (Fin.succ_injective _ hab)
    · exact congrArg Sum.inr (Fin.succAbove_right_injective (Fin.succ_injective _ hab))

private def fIdx1 {k : ℕ} (idx : Fin (k + 1)) : Fin 1 ⊕ Fin k → Fin (k + 1)
  | Sum.inl _ => idx
  | Sum.inr r => idx.succAbove r

private noncomputable def eIdx1 {k : ℕ} (idx : Fin (k + 1)) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
  Equiv.ofBijective (fIdx1 idx) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp; omega⟩
    intro a b hab
    rcases a with a | r <;> rcases b with b | s
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exfalso; exact (Fin.succAbove_ne idx s).symm hab
    · exfalso; exact Fin.succAbove_ne idx r hab
    · exact congrArg Sum.inr (Fin.succAbove_right_injective hab)

private lemma det_submatrix_two_equiv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {S : Type*} [CommRing S]
    (e₁ e₂ : m ≃ n) (M : Matrix n n S) :
    (M.submatrix e₁ e₂).det = (Equiv.Perm.sign (e₁.symm.trans e₂) : S) * M.det := by
  let σ : Equiv.Perm n := e₁.symm.trans e₂
  have hsub : M.submatrix e₁ e₂ = (M.submatrix id σ).submatrix e₁ e₁ := by
    ext i j
    simp [Matrix.submatrix_apply, σ]
  rw [hsub, Matrix.det_submatrix_equiv_self e₁]
  have htrans : (M.submatrix id σ).det = (Mᵀ.submatrix σ id).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [htrans, Matrix.det_permute, Matrix.det_transpose]

private lemma det_expand_row0_col0 {k : ℕ} {S : Type*} [CommRing S]
    (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) :
    M.det - M 0 0 * (M.submatrix Fin.succ Fin.succ).det =
      ∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
        ((-1 : S) ^ (j.succ : ℕ) * (-1 : S) ^ (i : ℕ) * M 0 j.succ * M i.succ 0) *
          ((M.submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) S := M.submatrix Fin.succ j.succ.succAbove
  have hN : N.det = ∑ i : Fin (k + 1), (-1 : S) ^ (i : ℕ) * M i.succ 0 *
      ((M.submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det := by
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcol : N i 0 = M i.succ 0 := by
      simp [N, Matrix.submatrix_apply, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j)]
    have hsub : N.submatrix i.succAbove Fin.succ =
        (M.submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove := by
      ext r c
      simp only [N, Matrix.submatrix_apply]
      congr 1
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def]
      split_ifs <;> (simp_all; try omega)
    rw [hcol, hsub]
  change (-1 : S) ^ (j.succ : ℕ) * M 0 j.succ * N.det = _
  rw [hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private noncomputable def Y0 (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  fun i j => (if i = j then (1 : ℂ) else 0) - ((k + 1 : ℂ))⁻¹

private lemma Y0_det_eq_zero (k : ℕ) : (Y0 k).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · ext i
    simp only [Matrix.mulVec, dotProduct, Y0, mul_one, Pi.zero_apply, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hne : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast
    field_simp [hne]

private lemma Y0_minor_det_ne_zero (k : ℕ) (i₀ j₀ : Fin (k + 1)) :
    ((Y0 k).submatrix i₀.succAbove j₀.succAbove).det ≠ 0 := by
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  obtain ⟨w, hw_ne, hw0⟩ := hdet
  let v : Fin (k + 1) → ℂ := Fin.insertNth (α := fun _ => ℂ) j₀ 0 w
  have hv_j0 : v j₀ = 0 := Fin.insertNth_apply_same (α := fun _ => ℂ) j₀ 0 w
  have hv_succ : ∀ c : Fin k, v (j₀.succAbove c) = w c :=
    fun c => Fin.insertNth_apply_succAbove (α := fun _ => ℂ) j₀ 0 w c
  let S : ℂ := ∑ c : Fin k, w c
  have hS_v : ∑ l : Fin (k + 1), v l = S := by
    rw [j₀.sum_univ_succAbove v, hv_j0, zero_add]
    exact Finset.sum_congr rfl fun c _ => hv_succ c
  have hv_eq : ∀ r : Fin k, v (i₀.succAbove r) = S * ((k + 1 : ℂ))⁻¹ := by
    intro r
    have h0 := congrFun hw0 r
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Y0, Pi.zero_apply] at h0
    have hsum1 : ∑ c : Fin k, (if i₀.succAbove r = j₀.succAbove c then (1 : ℂ) else 0) * w c =
        v (i₀.succAbove r) := by
      have h1 : ∑ l : Fin (k + 1), (if i₀.succAbove r = l then (1 : ℂ) else 0) * v l =
          v (i₀.succAbove r) := by
        simp
      rw [j₀.sum_univ_succAbove] at h1
      simp only [hv_j0, mul_zero, zero_add] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun c _ => by rw [hv_succ c]
    have hsplit : ∑ c : Fin k, ((if i₀.succAbove r = j₀.succAbove c then (1 : ℂ) else 0) -
        ((k + 1 : ℂ))⁻¹) * w c =
        (∑ c : Fin k, (if i₀.succAbove r = j₀.succAbove c then (1 : ℂ) else 0) * w c) -
        S * ((k + 1 : ℂ))⁻¹ := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hsplit, hsum1] at h0
    exact sub_eq_zero.mp h0
  have hne : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hS0 : S = 0 := by
    by_cases hij : j₀ = i₀
    · subst hij
      have hsum_eq : S = (k : ℂ) * (S * ((k + 1 : ℂ))⁻¹) := by
        calc S = ∑ c : Fin k, w c := rfl
          _ = ∑ c : Fin k, v (j₀.succAbove c) := Finset.sum_congr rfl fun c _ => (hv_succ c).symm
          _ = ∑ c : Fin k, S * ((k + 1 : ℂ))⁻¹ := Finset.sum_congr rfl fun c _ => hv_eq c
          _ = (k : ℂ) * (S * ((k + 1 : ℂ))⁻¹) := by simp
      have hmul : (k + 1 : ℂ) * S = (k : ℂ) * S := by
        calc (k + 1 : ℂ) * S = (k + 1 : ℂ) * ((k : ℂ) * (S * ((k + 1 : ℂ))⁻¹)) := by rw [← hsum_eq]
          _ = (k : ℂ) * S * ((k + 1 : ℂ) * ((k + 1 : ℂ))⁻¹) := by ring
          _ = (k : ℂ) * S := by rw [mul_inv_cancel₀ hne, mul_one]
      linear_combination hmul
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hij
      have h1 := hv_eq r
      rw [hr, hv_j0] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right (inv_ne_zero hne)
  apply hw_ne
  ext c
  have hvc0 : ∀ r : Fin k, v (i₀.succAbove r) = 0 := fun r => by rw [hv_eq r, hS0, zero_mul]
  have hvi0 : v i₀ = 0 := by
    have h1 := hS_v
    rw [i₀.sum_univ_succAbove v, hS0] at h1
    have h2 : ∑ r : Fin k, v (i₀.succAbove r) = 0 := Finset.sum_eq_zero fun r _ => hvc0 r
    rw [h2, add_zero] at h1
    exact h1
  have hv_all : ∀ l : Fin (k + 1), v l = 0 := by
    intro l
    by_cases hl : l = i₀
    · rw [hl]; exact hvi0
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hl
      exact hvc0 r
  rw [← hv_succ c]
  exact hv_all (j₀.succAbove c)

private noncomputable def X0 (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
  let α : ℂ := ((Y0 k).submatrix (0 : Fin (k + 1)).succAbove (0 : Fin (k + 1)).succAbove).det
  Fin.cons (Fin.cons 0 (fun j : Fin (k + 1) => if j = 0 then 1 else 0))
    (fun i : Fin (k + 1) => Fin.cons (if i = 0 then -α⁻¹ else 0) (fun j : Fin (k + 1) => Y0 k i j))

private lemma X0_submatrix_succ (k : ℕ) : (X0 k).submatrix Fin.succ Fin.succ = Y0 k := by
  ext i j
  simp [X0, Matrix.submatrix_apply]

private lemma X0_det_eq_one (k : ℕ) : (X0 k).det = 1 := by
  have hexp := det_expand_row0_col0 (X0 k)
  rw [X0_submatrix_succ, Y0_det_eq_zero, mul_zero, sub_zero] at hexp
  rw [hexp]
  have hα_ne : ((Y0 k).submatrix (0 : Fin (k + 1)).succAbove (0 : Fin (k + 1)).succAbove).det ≠ 0 :=
    Y0_minor_det_ne_zero k 0 0
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp only [X0, Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Fin.val_succ, Fin.val_zero,
        zero_add, pow_one, pow_zero, mul_one]
      have hα_ne' : ((Y0 k).submatrix Fin.succ Fin.succ).det ≠ 0 := by
        simpa [Fin.succAbove_zero] using hα_ne
      simp only [Fin.succAbove_zero]
      field_simp [hα_ne']
    · intro i _ hi
      simp [X0, hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro i _
    simp [X0, hj]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-! ### Module 3: Irreducibility of `det(X) - 1`, Domain & Localization of `QuotDetSubOne (k + 2)` -/

private lemma mvPoly_vars_dvd_subset {σ : Type*} [DecidableEq σ]
    {c d p : MvPolynomial σ ℂ} (hp : p ≠ 0) (hcd : c * d = p) : c.vars ⊆ p.vars := by
  classical
  intro v hvc
  by_contra hvp
  let T := { x : σ // x ≠ v }
  let e : Option T ≃ σ :=
    { toFun := fun o => match o with | none => v | some x => x.1
      invFun := fun x => if h : x = v then none else some ⟨x, h⟩
      left_inv := fun o => by cases o with | none => simp | some x => dsimp; rw [dif_neg x.2]
      right_inv := fun x => by by_cases h : x = v <;> simp [h] }
  let Ψ : MvPolynomial σ ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial T ℂ) :=
    (MvPolynomial.renameEquiv ℂ e.symm).trans (MvPolynomial.optionEquivLeft ℂ T)
  have hΨ_ne : ∀ (x : σ) (hx : x ≠ v), Ψ (MvPolynomial.X x) = Polynomial.C (MvPolynomial.X ⟨x, hx⟩) := by
    intro x hx
    simp [Ψ, e, hx, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some]
  have hΨp_deg : (Ψ p).natDegree = 0 := by
    have hmem : ∀ q : MvPolynomial σ ℂ, v ∉ q.vars → ∃ r : MvPolynomial T ℂ, Ψ q = Polynomial.C r := by
      intro q hq
      rw [MvPolynomial.as_sum q, map_sum]
      have hterm : ∀ m ∈ q.support, ∃ r : MvPolynomial T ℂ,
          Ψ (MvPolynomial.monomial m (q.coeff m)) = Polynomial.C r := by
        intro m hm
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
        have hC : Ψ (MvPolynomial.C (q.coeff m)) = Polynomial.C (MvPolynomial.C (q.coeff m)) := by
          simp [Ψ, MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_C]
        have hprod : ∀ x ∈ m.support, ∃ r : MvPolynomial T ℂ,
            Ψ (MvPolynomial.X x ^ m x) = Polynomial.C r := by
          intro x hx
          have hxv : x ≠ v := by
            intro heq
            subst heq
            apply hq
            exact (MvPolynomial.mem_vars x).mpr ⟨m, hm, hx⟩
          refine ⟨MvPolynomial.X ⟨x, hxv⟩ ^ m x, ?_⟩
          rw [map_pow, hΨ_ne x hxv, map_pow]
        choose rf hrf using hprod
        refine ⟨MvPolynomial.C (q.coeff m) * ∏ x ∈ m.support.attach, rf x.1 x.2, ?_⟩
        rw [hC, map_mul, map_prod]
        congr 1
        rw [← Finset.prod_attach m.support]
        exact Finset.prod_congr rfl fun x _ => hrf x.1 x.2
      choose rt hrt using hterm
      refine ⟨∑ m ∈ q.support.attach, rt m.1 m.2, ?_⟩
      rw [map_sum, ← Finset.sum_attach q.support]
      exact Finset.sum_congr rfl fun m _ => hrt m.1 m.2
    obtain ⟨r, hr⟩ := hmem p hvp
    rw [hr, Polynomial.natDegree_C]
  have hc0 : Ψ c ≠ 0 := by
    intro h0; apply hp; rw [← hcd]
    have : c = 0 := Ψ.injective (by simpa using h0)
    rw [this, zero_mul]
  have hd0 : Ψ d ≠ 0 := by
    intro h0; apply hp; rw [← hcd]
    have : d = 0 := Ψ.injective (by simpa using h0)
    rw [this, mul_zero]
  have hdeg_add : (Ψ c).natDegree + (Ψ d).natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hc0 hd0, ← map_mul, hcd, hΨp_deg]
  have hc_deg : (Ψ c).natDegree = 0 := by omega
  have hc_eq_C : Ψ c = Polynomial.C ((Ψ c).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hc_deg
  let r : MvPolynomial T ℂ := (Ψ c).coeff 0
  have hc_rename : c = MvPolynomial.rename Subtype.val r := by
    apply Ψ.injective
    rw [hc_eq_C]
    symm
    have hcomp : Ψ.toRingHom.comp (MvPolynomial.rename Subtype.val).toRingHom =
        (Polynomial.C : MvPolynomial T ℂ →+* Polynomial (MvPolynomial T ℂ)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change Ψ (MvPolynomial.rename Subtype.val (MvPolynomial.C a)) = Polynomial.C (MvPolynomial.C a)
        simp [Ψ, MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_C]
      · intro x
        change Ψ (MvPolynomial.rename Subtype.val (MvPolynomial.X x)) = Polynomial.C (MvPolynomial.X x)
        rw [MvPolynomial.rename_X]
        exact hΨ_ne x.1 x.2
    exact RingHom.congr_fun hcomp r
  rw [hc_rename] at hvc
  have hmem := MvPolynomial.vars_rename (Subtype.val : T → σ) r hvc
  rw [Finset.mem_image] at hmem
  obtain ⟨x, _, hx⟩ := hmem
  exact x.2 hx

private lemma aeval_eq_self_of_vars {σ : Type*} [DecidableEq σ] (f : σ → MvPolynomial σ ℂ)
    (p : MvPolynomial σ ℂ) (hf : ∀ v ∈ p.vars, f v = MvPolynomial.X v) :
    MvPolynomial.aeval f p = p := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  congr 1
  rw [Finsupp.prod, map_prod]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [map_pow, MvPolynomial.aeval_X, hf v ((MvPolynomial.mem_vars v).mpr ⟨m, hm, hv⟩)]

private abbrev MatPoly (k : ℕ) := MvPolynomial (Fin (k + 2) × Fin (k + 2)) ℂ

private noncomputable def XMat (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) (MatPoly k) :=
  fun i j => MvPolynomial.X (i, j)

private abbrev S1 (k : ℕ) := { p : Fin (k + 2) × Fin (k + 2) // p ≠ (0, 0) }
private abbrev BPoly (k : ℕ) := MvPolynomial (S1 k) ℂ

private noncomputable def YB (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) (BPoly k) :=
  fun i j => MvPolynomial.X ⟨(i.succ, j.succ), fun h => Fin.succ_ne_zero i (congrArg Prod.fst h)⟩

private noncomputable def M00B (k : ℕ) : BPoly k := (YB k).det

private noncomputable def gB (k : ℕ) : BPoly k :=
  ∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
    ((-1 : BPoly k) ^ (j.succ : ℕ) * (-1 : BPoly k) ^ (i : ℕ) *
      MvPolynomial.X ⟨(0, j.succ), fun h => Fin.succ_ne_zero j (congrArg Prod.snd h)⟩ *
      MvPolynomial.X ⟨(i.succ, 0), fun h => Fin.succ_ne_zero i (congrArg Prod.fst h)⟩) *
      ((YB k).submatrix i.succAbove j.succAbove).det

private lemma M00B_ne_zero (k : ℕ) : M00B k ≠ 0 := by
  intro h0
  let ev : BPoly k →+* ℂ := MvPolynomial.eval (fun p : S1 k => if p.1.1 = p.1.2 then 1 else 0)
  have h1 : ev (M00B k) = 1 := by
    change ev (YB k).det = 1
    rw [map_det_eq]
    have hmat : (YB k).map ev = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
      ext i j
      simp only [Matrix.map_apply, YB, ev, MvPolynomial.eval_X, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
        simp [hij, this]
    rw [hmat, Matrix.det_one]
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

private lemma det_sub_one_irreducible (k : ℕ) :
    Irreducible ((XMat k).det - MvPolynomial.C 1) := by
  classical
  let e00 : Option (S1 k) ≃ Fin (k + 2) × Fin (k + 2) :=
    { toFun := fun o => match o with | none => (0, 0) | some p => p.1
      invFun := fun p => if h : p = (0, 0) then none else some ⟨p, h⟩
      left_inv := fun o => by
        cases o with
        | none => rfl
        | some p => change (if h : p.1 = (0, 0) then none else some ⟨p.1, h⟩) = some p; rw [dif_neg p.2]
      right_inv := fun p => by
        by_cases h : p = (0, 0)
        · subst h; rfl
        · change (match (if h' : p = (0, 0) then (none : Option (S1 k)) else some ⟨p, h'⟩) with
            | none => (0, 0) | some q => q.1) = p
          rw [dif_neg h] }
  let Φ : MatPoly k ≃ₐ[ℂ] Polynomial (BPoly k) :=
    (MvPolynomial.renameEquiv ℂ e00.symm).trans (MvPolynomial.optionEquivLeft ℂ (S1 k))
  have hΦ_00 : Φ (MvPolynomial.X (0, 0)) = Polynomial.X := by
    change MvPolynomial.optionEquivLeft ℂ (S1 k) (MvPolynomial.rename e00.symm (MvPolynomial.X (0, 0))) = _
    rw [MvPolynomial.rename_X]
    have hsymm : e00.symm (0, 0) = none := by
      change (if h : ((0 : Fin (k + 2)), (0 : Fin (k + 2))) = (0, 0) then (none : Option (S1 k)) else some ⟨(0, 0), h⟩) = none
      rw [dif_pos rfl]
    rw [hsymm, MvPolynomial.optionEquivLeft_X_none]
  have hΦ_ne : ∀ (p : Fin (k + 2) × Fin (k + 2)) (hp : p ≠ (0, 0)),
      Φ (MvPolynomial.X p) = Polynomial.C (MvPolynomial.X ⟨p, hp⟩) := by
    intro p hp
    change MvPolynomial.optionEquivLeft ℂ (S1 k) (MvPolynomial.rename e00.symm (MvPolynomial.X p)) = _
    rw [MvPolynomial.rename_X]
    have hsymm : e00.symm p = some ⟨p, hp⟩ := by
      change (if h : p = (0, 0) then (none : Option (S1 k)) else some ⟨p, h⟩) = some ⟨p, hp⟩
      rw [dif_neg hp]
    rw [hsymm, MvPolynomial.optionEquivLeft_X_some]
  have hΦ_det : Φ ((XMat k).det - MvPolynomial.C 1) =
      Polynomial.C (M00B k) * Polynomial.X + Polynomial.C (gB k - 1) := by
    have hexp := det_expand_row0_col0 (XMat k)
    have hXdet : (XMat k).det = (XMat k) 0 0 * ((XMat k).submatrix Fin.succ Fin.succ).det +
        ∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
          ((-1 : MatPoly k) ^ (j.succ : ℕ) * (-1 : MatPoly k) ^ (i : ℕ) *
            (XMat k) 0 j.succ * (XMat k) i.succ 0) *
            (((XMat k).submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det := by
      linear_combination hexp
    have hmap_Y : Φ (((XMat k).submatrix Fin.succ Fin.succ).det) = Polynomial.C (M00B k) := by
      change Φ.toRingHom (((XMat k).submatrix Fin.succ Fin.succ).det) = Polynomial.C (YB k).det
      rw [map_det_eq, map_det_eq]
      congr 1
      apply Matrix.ext; intro i j
      change Φ (MvPolynomial.X (i.succ, j.succ)) = _
      exact hΦ_ne (i.succ, j.succ) (fun h => Fin.succ_ne_zero i (congrArg Prod.fst h))
    have hmap_minor : ∀ i j : Fin (k + 1),
        Φ ((((XMat k).submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det) =
          Polynomial.C (((YB k).submatrix i.succAbove j.succAbove).det) := by
      intro i j
      change Φ.toRingHom _ = Polynomial.C _
      rw [map_det_eq, map_det_eq]
      congr 1
      apply Matrix.ext; intro r c
      change Φ (MvPolynomial.X ((i.succAbove r).succ, (j.succAbove c).succ)) = _
      exact hΦ_ne ((i.succAbove r).succ, (j.succAbove c).succ)
        (fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h))
    rw [hXdet, map_sub, map_add, map_mul, show Φ ((XMat k) 0 0) = Polynomial.X from hΦ_00, hmap_Y, map_sum]
    have hsum_g : ∑ j : Fin (k + 1), Φ (∑ i : Fin (k + 1),
        ((-1 : MatPoly k) ^ (j.succ : ℕ) * (-1 : MatPoly k) ^ (i : ℕ) *
          (XMat k) 0 j.succ * (XMat k) i.succ 0) *
          (((XMat k).submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det) =
        Polynomial.C (gB k) := by
      simp only [gB, map_sum, map_mul, map_pow, map_neg, map_one, hmap_minor]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have h1 : Φ ((XMat k) 0 j.succ) =
          Polynomial.C (MvPolynomial.X ⟨(0, j.succ), fun h => Fin.succ_ne_zero j (congrArg Prod.snd h)⟩) :=
        hΦ_ne (0, j.succ) _
      have h2 : Φ ((XMat k) i.succ 0) =
          Polynomial.C (MvPolynomial.X ⟨(i.succ, 0), fun h => Fin.succ_ne_zero i (congrArg Prod.fst h)⟩) :=
        hΦ_ne (i.succ, 0) _
      rw [h1, h2]
    rw [hsum_g]
    have hC1 : Φ (MvPolynomial.C 1) = Polynomial.C (1 : BPoly k) := by
      rw [map_one (MvPolynomial.C : ℂ →+* MatPoly k), map_one, map_one]
    rw [hC1, map_sub, map_one]
    ring
  let p : Polynomial (BPoly k) := Polynomial.C (M00B k) * Polynomial.X + Polynomial.C (gB k - 1)
  have hp_c1 : p.coeff 1 = M00B k := by
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have hp_c0 : p.coeff 0 = gB k - 1 := by
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
      Polynomial.coeff_C_zero, zero_add]
  have hp_deg : p.natDegree = 1 := by
    have hle : p.natDegree ≤ 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      have hm0 : m ≠ 0 := by omega
      have hm1 : m ≠ 1 := by omega
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, if_neg hm1.symm, mul_zero, if_neg hm0, add_zero]
    have hge : 1 ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hp_c1]; exact M00B_ne_zero k)
    omega
  have hp_irr : Irreducible p := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro u v huv
      have hu0 : u ≠ 0 := by intro h; rw [h, zero_mul] at huv; rw [huv] at hp_deg; simp at hp_deg
      have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at huv; rw [huv] at hp_deg; simp at hp_deg
      have hdeg := Polynomial.natDegree_mul hu0 hv0
      rw [← huv, hp_deg] at hdeg
      have hcop : ∀ c : BPoly k, c ∣ M00B k → c ∣ gB k - 1 → IsUnit c := by
        intro c ⟨d, hd⟩ hc2
        let ev0 : BPoly k →ₐ[ℂ] BPoly k :=
          MvPolynomial.aeval (fun v : S1 k => if v.1.1 = 0 then 0 else MvPolynomial.X v)
        have hM00_vars : ∀ v ∈ (M00B k).vars, v.1.1 ≠ 0 := by
          intro v hv
          let T' := { p : S1 k // p.1.1 ≠ 0 }
          let Y' : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial T' ℂ) :=
            fun i j => MvPolynomial.X ⟨⟨(i.succ, j.succ), fun h => Fin.succ_ne_zero i (congrArg Prod.fst h)⟩,
              Fin.succ_ne_zero i⟩
          have hren : M00B k = MvPolynomial.rename Subtype.val Y'.det := by
            change (YB k).det = (MvPolynomial.rename Subtype.val).toRingHom Y'.det
            rw [map_det_eq]
            congr 1; ext i j; simp [YB, Y']
          rw [hren] at hv
          have hmem := MvPolynomial.vars_rename Subtype.val Y'.det hv
          rw [Finset.mem_image] at hmem
          obtain ⟨x, _, rfl⟩ := hmem
          exact x.2
        have hc_vars : ∀ v ∈ c.vars, v.1.1 ≠ 0 := fun v hv =>
          hM00_vars v (mvPoly_vars_dvd_subset (M00B_ne_zero k) hd.symm hv)
        have hev0_c : ev0 c = c := aeval_eq_self_of_vars _ c (fun v hv => if_neg (hc_vars v hv))
        have hev0_g : ev0 (gB k) = 0 := by
          simp only [gB, map_sum, map_mul, map_pow, map_neg, map_one, ev0, MvPolynomial.aeval_X,
            ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
        obtain ⟨q, hq⟩ := hc2
        have h1 : ev0 (gB k - 1) = ev0 c * ev0 q := by rw [hq, map_mul]
        rw [map_sub, hev0_g, map_one, zero_sub, hev0_c] at h1
        exact isUnit_iff_exists_inv.mpr ⟨-(ev0 q), by rw [mul_neg, ← h1, neg_neg]⟩
      rcases (show u.natDegree = 0 ∨ v.natDegree = 0 by omega) with hu_deg | hv_deg
      · left
        have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
        rw [huC] at huv ⊢
        have hc1 : u.coeff 0 ∣ M00B k := ⟨v.coeff 1, by
          have h := congrArg (fun q => q.coeff 1) huv
          change p.coeff 1 = (Polynomial.C (u.coeff 0) * v).coeff 1 at h
          rw [hp_c1, Polynomial.coeff_C_mul] at h
          exact h⟩
        have hc0 : u.coeff 0 ∣ gB k - 1 := ⟨v.coeff 0, by
          have h := congrArg (fun q => q.coeff 0) huv
          change p.coeff 0 = (Polynomial.C (u.coeff 0) * v).coeff 0 at h
          rw [hp_c0, Polynomial.coeff_C_mul] at h
          exact h⟩
        exact (hcop (u.coeff 0) hc1 hc0).map Polynomial.C
      · right
        have hvC : v = Polynomial.C (v.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hv_deg
        rw [hvC] at huv ⊢
        have hc1 : v.coeff 0 ∣ M00B k := ⟨u.coeff 1, by
          have h := congrArg (fun q => q.coeff 1) huv
          change p.coeff 1 = (u * Polynomial.C (v.coeff 0)).coeff 1 at h
          rw [hp_c1, mul_comm, Polynomial.coeff_C_mul] at h
          exact h⟩
        have hc0 : v.coeff 0 ∣ gB k - 1 := ⟨u.coeff 0, by
          have h := congrArg (fun q => q.coeff 0) huv
          change p.coeff 0 = (u * Polynomial.C (v.coeff 0)).coeff 0 at h
          rw [hp_c0, mul_comm, Polynomial.coeff_C_mul] at h
          exact h⟩
        exact (hcop (v.coeff 0) hc1 hc0).map Polynomial.C
  have hΦ_irr : Irreducible (Φ ((XMat k).det - MvPolynomial.C 1)) := by
    rw [hΦ_det]; exact hp_irr
  refine ⟨fun hu => hΦ_irr.not_unit (hu.map Φ.toRingHom), ?_⟩
  intro a b hab
  rcases hΦ_irr.isUnit_or_isUnit (by rw [hab, map_mul]) with hu | hv
  · left; simpa using hu.map Φ.symm.toRingHom
  · right; simpa using hv.map Φ.symm.toRingHom

private lemma quotDetSubOne_isDomain (k : ℕ) : IsDomain (QuotDetSubOne (k + 2)) := by
  haveI : UniqueFactorizationMonoid (MatPoly k) := mvPolynomial_ufm
  have hirr : Irreducible ((XMat k).det - MvPolynomial.C 1) := det_sub_one_irreducible k
  have hprime : Prime ((XMat k).det - MvPolynomial.C 1) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  haveI : (Ideal.span {(XMat k).det - MvPolynomial.C 1}).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  exact Ideal.Quotient.isDomain (Ideal.span {(XMat k).det - MvPolynomial.C 1})

/-! ### Module 4: Localization of `QuotDetSubOne (k + 2)` at `M00` & Primality of `M00` -/

private noncomputable def M00A (k : ℕ) : MatPoly k :=
  ((XMat k).submatrix Fin.succ Fin.succ).det

private noncomputable def detIdeal (k : ℕ) : Ideal (MatPoly k) :=
  Ideal.span {(XMat k).det - MvPolynomial.C 1}

private noncomputable def detMinorIdeal (k : ℕ) : Ideal (MatPoly k) :=
  Ideal.span {(XMat k).det - MvPolynomial.C 1, M00A k}

private def QRing (k : ℕ) : Type := MatPoly k ⧸ detIdeal k

private noncomputable instance (k : ℕ) : CommRing (QRing k) :=
  inferInstanceAs (CommRing (MatPoly k ⧸ detIdeal k))

private noncomputable def mkQRing (k : ℕ) : MatPoly k →+* QRing k :=
  Ideal.Quotient.mk (detIdeal k)

private def QMinorRing (k : ℕ) : Type := MatPoly k ⧸ detMinorIdeal k

private noncomputable instance (k : ℕ) : CommRing (QMinorRing k) :=
  inferInstanceAs (CommRing (MatPoly k ⧸ detMinorIdeal k))

private noncomputable def mkQMinor (k : ℕ) : MatPoly k →+* QMinorRing k :=
  Ideal.Quotient.mk (detMinorIdeal k)

private lemma quot_away_M00_psi_det (k : ℕ) (uB : (Localization.Away (M00B k))ˣ)
    (huB : (uB : Localization.Away (M00B k)) = algebraMap (BPoly k) (Localization.Away (M00B k)) (M00B k)) :
    let L_B := Localization.Away (M00B k)
    let ι_B : BPoly k →+* L_B := algebraMap (BPoly k) L_B
    let ψ : MatPoly k →+* L_B :=
      MvPolynomial.eval₂Hom (ι_B.comp MvPolynomial.C) fun p =>
        if hp : p = (0, 0) then (uB⁻¹ : L_Bˣ).1 * ι_B (1 - gB k)
        else ι_B (MvPolynomial.X ⟨p, hp⟩)
    ψ (M00A k) = ι_B (M00B k) ∧ ψ ((XMat k).det - MvPolynomial.C 1) = 0 := by
  classical
  intro L_B ι_B ψ
  have hψ_M00 : ψ (M00A k) = ι_B (M00B k) := by
    change ψ ((XMat k).submatrix Fin.succ Fin.succ).det = ι_B (YB k).det
    rw [map_det_eq, map_det_eq]
    congr 1; apply Matrix.ext; intro i j
    have hne : (i.succ, j.succ) ≠ (0, 0) := fun h => Fin.succ_ne_zero i (congrArg Prod.fst h)
    dsimp only [Matrix.map_apply, Matrix.submatrix_apply, XMat, YB, ψ]
    rw [MvPolynomial.eval₂Hom_X', dif_neg hne]
  refine ⟨hψ_M00, ?_⟩
  have hexp := det_expand_row0_col0 (XMat k)
  have hXdet : (XMat k).det = (XMat k) 0 0 * M00A k +
      ∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
        ((-1 : MatPoly k) ^ (j.succ : ℕ) * (-1 : MatPoly k) ^ (i : ℕ) *
          (XMat k) 0 j.succ * (XMat k) i.succ 0) *
          (((XMat k).submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det := by
    change (XMat k).det = (XMat k) 0 0 * ((XMat k).submatrix Fin.succ Fin.succ).det + _
    linear_combination hexp
  have hψ_minor : ∀ i j : Fin (k + 1),
      ψ ((((XMat k).submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det) =
        ι_B (((YB k).submatrix i.succAbove j.succAbove).det) := by
    intro i j
    rw [map_det_eq, map_det_eq]
    congr 1; apply Matrix.ext; intro r c
    have hne : ((i.succAbove r).succ, (j.succAbove c).succ) ≠ (0, 0) :=
      fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h)
    dsimp only [Matrix.map_apply, Matrix.submatrix_apply, XMat, YB, ψ]
    rw [MvPolynomial.eval₂Hom_X', dif_neg hne]
  rw [hXdet, map_sub, map_add, map_mul, hψ_M00]
  have hψ_00 : ψ ((XMat k) 0 0) = (uB⁻¹ : L_Bˣ).1 * ι_B (1 - gB k) := by
    dsimp only [XMat, ψ]
    rw [MvPolynomial.eval₂Hom_X', dif_pos rfl]
  have hψ_sum : ψ (∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
      ((-1 : MatPoly k) ^ (j.succ : ℕ) * (-1 : MatPoly k) ^ (i : ℕ) *
        (XMat k) 0 j.succ * (XMat k) i.succ 0) *
        (((XMat k).submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det) =
      ι_B (gB k) := by
    simp only [gB, map_sum, map_mul, map_pow, map_neg, map_one, hψ_minor]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hne1 : ((0 : Fin (k + 2)), j.succ) ≠ (0, 0) := fun h => Fin.succ_ne_zero j (congrArg Prod.snd h)
    have hne2 : (i.succ, (0 : Fin (k + 2))) ≠ (0, 0) := fun h => Fin.succ_ne_zero i (congrArg Prod.fst h)
    have hv1 : ψ ((XMat k) 0 j.succ) = ι_B (MvPolynomial.X ⟨(0, j.succ), hne1⟩) := by
      dsimp only [XMat, ψ]; rw [MvPolynomial.eval₂Hom_X', dif_neg hne1]
    have hv2 : ψ ((XMat k) i.succ 0) = ι_B (MvPolynomial.X ⟨(i.succ, 0), hne2⟩) := by
      dsimp only [XMat, ψ]; rw [MvPolynomial.eval₂Hom_X', dif_neg hne2]
    rw [hv1, hv2]
  rw [hψ_00, hψ_sum]
  have hC1 : ψ (MvPolynomial.C 1) = 1 := by
    rw [map_one (MvPolynomial.C : ℂ →+* MatPoly k), map_one]
  rw [hC1, ← huB]
  rw [mul_right_comm, uB.inv_mul, one_mul, map_sub, map_one, sub_add_cancel, sub_self]

private lemma quot_away_M00_equiv (k : ℕ) :
    Nonempty (Localization.Away (mkQRing k (M00A k)) ≃+*
      Localization.Away (M00B k)) := by
  classical
  let I : Ideal (MatPoly k) := detIdeal k
  let mk : MatPoly k →+* QRing k := mkQRing k
  let m₀ : QRing k := mk (M00A k)
  let L_R := Localization.Away m₀
  let L_B := Localization.Away (M00B k)
  let ι_R : QRing k →+* L_R := algebraMap (QRing k) L_R
  let ι_B : BPoly k →+* L_B := algebraMap (BPoly k) L_B
  have hunit_B : IsUnit (ι_B (M00B k)) := IsLocalization.Away.algebraMap_isUnit (M00B k)
  obtain ⟨uB, huB⟩ := hunit_B
  let ψ : MatPoly k →+* L_B :=
    MvPolynomial.eval₂Hom (ι_B.comp MvPolynomial.C) fun p =>
      if hp : p = (0, 0) then (uB⁻¹ : L_Bˣ).1 * ι_B (1 - gB k)
      else ι_B (MvPolynomial.X ⟨p, hp⟩)
  obtain ⟨hψ_M00, hψ_det⟩ := quot_away_M00_psi_det k uB huB
  let ψbar : QRing k →+* L_B :=
    Ideal.Quotient.lift I ψ fun f hf => by
      dsimp only [I, detIdeal] at hf
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨q, rfl⟩ := hf
      rw [map_mul, hψ_det, zero_mul]
  have hψbar_m0 : IsUnit (ψbar m₀) := by
    change IsUnit (ψ (M00A k))
    rw [hψ_M00, ← huB]
    exact uB.isUnit
  let F : L_R →+* L_B := Localization.awayLift ψbar m₀ hψbar_m0
  let φ : BPoly k →+* L_R :=
    MvPolynomial.eval₂Hom (ι_R.comp (mk.comp MvPolynomial.C)) fun p => ι_R (mk (MvPolynomial.X p.1))
  have hφ_M00 : φ (M00B k) = ι_R m₀ := by
    change φ (YB k).det = ι_R (mk ((XMat k).submatrix Fin.succ Fin.succ).det)
    rw [map_det_eq, map_det_eq, map_det_eq]
    congr 1; apply Matrix.ext; intro i j
    dsimp only [Matrix.map_apply, Matrix.submatrix_apply, YB, XMat, φ]
    rw [MvPolynomial.eval₂Hom_X']
  have hφ_unit : IsUnit (φ (M00B k)) := by
    rw [hφ_M00]
    exact IsLocalization.Away.algebraMap_isUnit m₀
  let G : L_B →+* L_R := Localization.awayLift φ (M00B k) hφ_unit
  have hF_apply : ∀ a : MatPoly k, F (ι_R (mk a)) = ψ a := fun a => awayLift_apply ψbar m₀ hψbar_m0 (mk a)
  have hG_apply : ∀ b : BPoly k, G (ι_B b) = φ b := fun b => awayLift_apply φ (M00B k) hφ_unit b
  have hGF : G.comp F = RingHom.id L_R := by
    apply IsLocalization.ringHom_ext (Submonoid.powers m₀)
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change G (F (ι_R (mk (MvPolynomial.C c)))) = ι_R (mk (MvPolynomial.C c))
      rw [hF_apply, show ψ (MvPolynomial.C c) = ι_B (MvPolynomial.C c) from MvPolynomial.eval₂Hom_C _ _ c,
        hG_apply]
      exact MvPolynomial.eval₂Hom_C _ _ c
    · intro p
      change G (F (ι_R (mk (MvPolynomial.X p)))) = ι_R (mk (MvPolynomial.X p))
      rw [hF_apply]
      by_cases hp : p = (0, 0)
      · subst hp
        have hψ0 : ψ (MvPolynomial.X (0, 0)) = (uB⁻¹ : L_Bˣ).1 * ι_B (1 - gB k) := by
          dsimp only [ψ]; rw [MvPolynomial.eval₂Hom_X', dif_pos rfl]
        rw [hψ0, map_mul]
        have hG_inv : G (uB⁻¹ : L_Bˣ).1 * ι_R m₀ = 1 := by
          rw [← hφ_M00, ← hG_apply (M00B k), ← map_mul, ← huB, uB.inv_mul, map_one]
        have hG_gB : G (ι_B (1 - gB k)) = ι_R (mk (MvPolynomial.C 1 -
            ∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
              ((-1 : MatPoly k) ^ (j.succ : ℕ) * (-1 : MatPoly k) ^ (i : ℕ) *
                (XMat k) 0 j.succ * (XMat k) i.succ 0) *
                (((XMat k).submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det)) := by
          rw [hG_apply, map_sub, map_one, map_sub, map_sub]
          have hC1 : ι_R (mk (MvPolynomial.C 1)) = 1 := by
            rw [map_one (MvPolynomial.C : ℂ →+* MatPoly k), map_one, map_one]
          rw [hC1]
          congr 1
          simp only [gB, map_sum, map_mul, map_pow, map_neg, map_one]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hv1 : φ (MvPolynomial.X ⟨(0, j.succ), fun h => Fin.succ_ne_zero j (congrArg Prod.snd h)⟩) =
              ι_R (mk ((XMat k) 0 j.succ)) := MvPolynomial.eval₂Hom_X' _ _ _
          have hv2 : φ (MvPolynomial.X ⟨(i.succ, 0), fun h => Fin.succ_ne_zero i (congrArg Prod.fst h)⟩) =
              ι_R (mk ((XMat k) i.succ 0)) := MvPolynomial.eval₂Hom_X' _ _ _
          rw [hv1, hv2]
          congr 1
          rw [map_det_eq, map_det_eq, map_det_eq]
          congr 1; apply Matrix.ext; intro r c
          dsimp only [Matrix.map_apply, Matrix.submatrix_apply, YB, XMat, φ]
          exact MvPolynomial.eval₂Hom_X' _ _ _
        have hrel : ι_R (mk ((XMat k) 0 0)) * ι_R m₀ = G (ι_B (1 - gB k)) := by
          rw [hG_gB]
          have hdet0 : mk ((XMat k).det - MvPolynomial.C 1) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          have hexp := det_expand_row0_col0 (XMat k)
          have hsub : (XMat k) 0 0 * M00A k - (MvPolynomial.C 1 -
              ∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
                ((-1 : MatPoly k) ^ (j.succ : ℕ) * (-1 : MatPoly k) ^ (i : ℕ) *
                  (XMat k) 0 j.succ * (XMat k) i.succ 0) *
                  (((XMat k).submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det) =
              (XMat k).det - MvPolynomial.C 1 := by
            change (XMat k) 0 0 * ((XMat k).submatrix Fin.succ Fin.succ).det - _ = _
            linear_combination -hexp
          have hm0 : mk ((XMat k) 0 0 * M00A k) = mk (MvPolynomial.C 1 - _) :=
            sub_eq_zero.mp (by rw [← map_sub, hsub, hdet0])
          rw [← map_mul, ← map_mul, hm0]
        calc G (uB⁻¹ : L_Bˣ).1 * G (ι_B (1 - gB k))
            = G (uB⁻¹ : L_Bˣ).1 * (ι_R (mk (MvPolynomial.X (0, 0))) * ι_R m₀) := by rw [← hrel]; rfl
          _ = (G (uB⁻¹ : L_Bˣ).1 * ι_R m₀) * ι_R (mk (MvPolynomial.X (0, 0))) := by ring
          _ = ι_R (mk (MvPolynomial.X (0, 0))) := by rw [hG_inv, one_mul]
      · have hψp : ψ (MvPolynomial.X p) = ι_B (MvPolynomial.X ⟨p, hp⟩) := by
          dsimp only [ψ]; rw [MvPolynomial.eval₂Hom_X', dif_neg hp]
        rw [hψp, hG_apply]
        exact MvPolynomial.eval₂Hom_X' _ _ _
  have hFG : F.comp G = RingHom.id L_B := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (M00B k))
    apply MvPolynomial.ringHom_ext
    · intro c
      change F (G (ι_B (MvPolynomial.C c))) = ι_B (MvPolynomial.C c)
      rw [hG_apply, show φ (MvPolynomial.C c) = ι_R (mk (MvPolynomial.C c)) from MvPolynomial.eval₂Hom_C _ _ c,
        hF_apply]
      exact MvPolynomial.eval₂Hom_C _ _ c
    · intro p
      change F (G (ι_B (MvPolynomial.X p))) = ι_B (MvPolynomial.X p)
      rw [hG_apply, show φ (MvPolynomial.X p) = ι_R (mk (MvPolynomial.X p.1)) from MvPolynomial.eval₂Hom_X' _ _ p,
        hF_apply]
      dsimp only [ψ]
      rw [MvPolynomial.eval₂Hom_X', dif_neg p.2]
  exact ⟨RingEquiv.ofHomInv F G hGF hFG⟩

private lemma quot_mod_minor_schur_aux (k : ℕ) (i₀ j₀ : Fin (k + 1))
    {L0 : Type} [CommRing L0]
    (ZL : Matrix (Fin k) (Fin k) L0) [Invertible ZL]
    (B2L : Matrix (Fin 2) (Fin k) L0) (C2L : Matrix (Fin k) (Fin 2) L0)
    {S : Type} [CommRing S] (h : L0 →+* S) (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
    (hZ_eq : (fun r c => M (i₀.succAbove r).succ (j₀.succAbove c).succ) = ZL.map h)
    (hB2_eq : (fun (a : Fin 2) (c : Fin k) => M (eIdx i₀ (Sum.inl a)) (j₀.succAbove c).succ) = B2L.map h)
    (hC2_eq : (fun (r : Fin k) (b : Fin 2) => M (i₀.succAbove r).succ (eIdx j₀ (Sum.inl b))) = C2L.map h) :
    let δL : Matrix (Fin 2) (Fin 2) L0 := B2L * ⅟ ZL * C2L
    let ε : ℤˣ := Equiv.Perm.sign ((eIdx i₀).symm.trans (eIdx j₀))
    let ε1 : ℤˣ := Equiv.Perm.sign ((eIdx1 i₀).symm.trans (eIdx1 j₀))
    (ε : S) * M.det = h ZL.det *
      ((M 0 0 - h (δL 0 0)) * (M i₀.succ j₀.succ - h (δL 1 1)) -
       (M 0 j₀.succ - h (δL 0 1)) * (M i₀.succ 0 - h (δL 1 0))) ∧
    (ε1 : S) * (M.submatrix Fin.succ Fin.succ).det = h ZL.det * (M i₀.succ j₀.succ - h (δL 1 1)) := by
  intro δL ε ε1
  letI : Invertible (ZL.map h) :=
    { invOf := (⅟ ZL).map h
      invOf_mul_self := by rw [← Matrix.map_mul, invOf_mul_self, Matrix.map_one h (map_zero h) (map_one h)]
      mul_invOf_self := by rw [← Matrix.map_mul, mul_invOf_self, Matrix.map_one h (map_zero h) (map_one h)] }
  have hA2 : Matrix.fromBlocks
      (fun (a b : Fin 2) => M (eIdx i₀ (Sum.inl a)) (eIdx j₀ (Sum.inl b)))
      (B2L.map h) (C2L.map h) (ZL.map h) = M.submatrix (eIdx i₀) (eIdx j₀) := by
    ext x y
    rcases x with a | r <;> rcases y with b | c
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply]
    · simp only [Matrix.fromBlocks, Matrix.submatrix_apply, ← hB2_eq]; rfl
    · simp only [Matrix.fromBlocks, Matrix.submatrix_apply, ← hC2_eq]; rfl
    · simp only [Matrix.fromBlocks, Matrix.submatrix_apply, ← hZ_eq]; rfl
  have hprod2 : B2L.map h * ⅟ (ZL.map h) * C2L.map h = δL.map h := by
    change B2L.map h * (⅟ ZL).map h * C2L.map h = (B2L * ⅟ ZL * C2L).map h
    rw [← Matrix.map_mul, ← Matrix.map_mul]
  have h1 : (ε : S) * M.det = h ZL.det *
      ((M 0 0 - h (δL 0 0)) * (M i₀.succ j₀.succ - h (δL 1 1)) -
       (M 0 j₀.succ - h (δL 0 1)) * (M i₀.succ 0 - h (δL 1 0))) := by
    rw [← det_submatrix_two_equiv (eIdx i₀) (eIdx j₀) M, ← hA2,
      Matrix.det_fromBlocks₂₂, ← map_det_eq h ZL, hprod2, Matrix.det_fin_two]
    simp [eIdx, fIdx]
  let B1h : Matrix (Fin 1) (Fin k) S := fun _ c => (B2L.map h) 1 c
  let C1h : Matrix (Fin k) (Fin 1) S := fun r _ => (C2L.map h) r 1
  have hA1 : Matrix.fromBlocks
      (fun (_ _ : Fin 1) => M i₀.succ j₀.succ)
      B1h C1h (ZL.map h) = (M.submatrix Fin.succ Fin.succ).submatrix (eIdx1 i₀) (eIdx1 j₀) := by
    ext x y
    rcases x with a | r <;> rcases y with b | c
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply, eIdx1, fIdx1]
    · simp only [Matrix.fromBlocks, Matrix.submatrix_apply, eIdx1, fIdx1, B1h, ← hB2_eq]; rfl
    · simp only [Matrix.fromBlocks, Matrix.submatrix_apply, eIdx1, fIdx1, C1h, ← hC2_eq]; rfl
    · simp only [Matrix.fromBlocks, Matrix.submatrix_apply, eIdx1, fIdx1, ← hZ_eq]; rfl
  have h2 : (ε1 : S) * (M.submatrix Fin.succ Fin.succ).det =
      h ZL.det * (M i₀.succ j₀.succ - h (δL 1 1)) := by
    rw [← det_submatrix_two_equiv (eIdx1 i₀) (eIdx1 j₀), ← hA1,
      Matrix.det_fromBlocks₂₂, ← map_det_eq h ZL, Matrix.det_fin_one]
    congr 1
    simp only [Matrix.sub_apply]
    congr 1
    have h11 : (B1h * ⅟ (ZL.map h) * C1h) 0 0 =
        (B2L.map h * ⅟ (ZL.map h) * C2L.map h) 1 1 := by
      simp [B1h, C1h, Matrix.mul_apply]
    rw [h11, hprod2]
    rfl
  exact ⟨h1, h2⟩

private abbrev MinorRest (k : ℕ) (i₀ j₀ : Fin (k + 1)) : Type :=
  { p : Fin (k + 2) × Fin (k + 2) // p ≠ (0, 0) ∧ p ≠ (0, j₀.succ) ∧ p ≠ (i₀.succ, 0) ∧ p ≠ (i₀.succ, j₀.succ) }

private lemma quot_mod_minor_build_G (k : ℕ) (i₀ j₀ : Fin (k + 1))
    (L0 D : Type) [CommRing L0] [CommRing D] [IsDomain D]
    (dZP : MvPolynomial (MinorRest k i₀ j₀) ℂ)
    (ι0 : MvPolynomial (MinorRest k i₀ j₀) ℂ →+* L0)
    [Algebra (MvPolynomial (MinorRest k i₀ j₀) ℂ) L0]
    (hι0_alg : ι0 = algebraMap (MvPolynomial (MinorRest k i₀ j₀) ℂ) L0)
    [IsLocalization.Away dZP L0]
    (ιD : MvPolynomial (Fin 2) L0 →+* D)
    [Algebra (MvPolynomial (Fin 2) L0) D]
    (hιD_alg : ιD = algebraMap (MvPolynomial (Fin 2) L0) D)
    [IsLocalization.Away (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L0) D]
    (ut1 : Dˣ) (hut1 : (ut1 : D) = ιD (MvPolynomial.X 1))
    (ZL : Matrix (Fin k) (Fin k) L0) [Invertible ZL]
    (hdZL_unit : IsUnit ZL.det) [Invertible ZL.det]
    (δL : Matrix (Fin 2) (Fin 2) L0)
    (hSchur : ∀ {S : Type} [CommRing S] (h : L0 →+* S) (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S),
      (∀ (p : MinorRest k i₀ j₀), M p.1.1 p.1.2 = h (ι0 (MvPolynomial.X p))) →
      ((Equiv.Perm.sign ((eIdx i₀).symm.trans (eIdx j₀)) : ℤˣ) : S) * M.det = h ZL.det *
        ((M 0 0 - h (δL 0 0)) * (M i₀.succ j₀.succ - h (δL 1 1)) -
         (M 0 j₀.succ - h (δL 0 1)) * (M i₀.succ 0 - h (δL 1 0))) ∧
      ((Equiv.Perm.sign ((eIdx1 i₀).symm.trans (eIdx1 j₀)) : ℤˣ) : S) * (M.submatrix Fin.succ Fin.succ).det =
        h ZL.det * (M i₀.succ j₀.succ - h (δL 1 1)))
    (hdZP_eq : dZP = Matrix.det (fun r c : Fin k => (MvPolynomial.X (⟨((i₀.succAbove r).succ, (j₀.succAbove c).succ),
      ⟨fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
       fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
       fun h => Fin.succ_ne_zero _ (congrArg Prod.snd h),
       fun h => Fin.succAbove_ne i₀ r (Fin.succ_injective _ (congrArg Prod.fst h))⟩⟩ : MinorRest k i₀ j₀) : MvPolynomial (MinorRest k i₀ j₀) ℂ)))
    (ψ : MatPoly k →+* D)
    (hψ_C : ∀ c : ℂ, ψ (MvPolynomial.C c) = (ιD.comp MvPolynomial.C) (ι0 (MvPolynomial.C c)))
    (hψ_00 : ψ (MvPolynomial.X (0, 0)) = ιD (MvPolynomial.X 0) + (ιD.comp MvPolynomial.C) (δL 0 0))
    (hψ_01 : ψ (MvPolynomial.X (0, j₀.succ)) = ιD (MvPolynomial.X 1) + (ιD.comp MvPolynomial.C) (δL 0 1))
    (hψ_10 : ψ (MvPolynomial.X (i₀.succ, 0)) = -((ιD.comp MvPolynomial.C) (((Equiv.Perm.sign ((eIdx i₀).symm.trans (eIdx j₀)) : ℤˣ) : L0) * ⅟ ZL.det) * (ut1⁻¹ : Dˣ).1) + (ιD.comp MvPolynomial.C) (δL 1 0))
    (hψ_11 : ψ (MvPolynomial.X (i₀.succ, j₀.succ)) = (ιD.comp MvPolynomial.C) (δL 1 1))
    (hψ_rest : ∀ p : MinorRest k i₀ j₀, ψ (MvPolynomial.X p.1) = (ιD.comp MvPolynomial.C) (ι0 (MvPolynomial.X p)))
    (F : Localization.Away (mkQMinor k ((((XMat k).submatrix Fin.succ Fin.succ).submatrix i₀.succAbove j₀.succAbove).det)) →+* D)
    (hF_apply : ∀ a : MatPoly k, F (algebraMap (QMinorRing k) _ (mkQMinor k a)) = ψ a) :
    IsDomain (Localization.Away (mkQMinor k ((((XMat k).submatrix Fin.succ Fin.succ).submatrix i₀.succAbove j₀.succAbove).det))) := by
  classical
  let J : Ideal (MatPoly k) := detMinorIdeal k
  let mkQ : MatPoly k →+* QMinorRing k := mkQMinor k
  let dZA : MatPoly k := (((XMat k).submatrix Fin.succ Fin.succ).submatrix i₀.succAbove j₀.succAbove).det
  let s : QMinorRing k := mkQ dZA
  let L_Q := Localization.Away s
  let ιQ : QMinorRing k →+* L_Q := algebraMap _ _
  let P := MvPolynomial (MinorRest k i₀ j₀) ℂ
  let ι0D : L0 →+* D := ιD.comp MvPolynomial.C
  let t0 : D := ιD (MvPolynomial.X 0)
  let t1 : D := ιD (MvPolynomial.X 1)
  let ε : ℤˣ := Equiv.Perm.sign ((eIdx i₀).symm.trans (eIdx j₀))
  let p00 : Fin (k + 2) × Fin (k + 2) := (0, 0)
  let p01 : Fin (k + 2) × Fin (k + 2) := (0, j₀.succ)
  let p10 : Fin (k + 2) × Fin (k + 2) := (i₀.succ, 0)
  let p11 : Fin (k + 2) × Fin (k + 2) := (i₀.succ, j₀.succ)
  have hε_sq : ∀ {S : Type} [CommRing S] (u : ℤˣ), (u : S) * (u : S) = 1 := by
    intro S _ u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  let φP : P →+* L_Q :=
    MvPolynomial.eval₂Hom (ιQ.comp (mkQ.comp MvPolynomial.C)) fun p => ιQ (mkQ (MvPolynomial.X p.1))
  have hφP_dZ : φP dZP = ιQ s := by
    rw [hdZP_eq]
    change φP _ = ιQ (mkQ dZA)
    rw [map_det_eq, map_det_eq, map_det_eq]
    congr 1; apply Matrix.ext; intro r c
    dsimp only [Matrix.map_apply, Matrix.submatrix_apply, φP, XMat]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hφP_unit : IsUnit (φP dZP) := by
    rw [hφP_dZ]; exact IsLocalization.Away.algebraMap_isUnit s
  let φ0 : L0 →+* L_Q := IsLocalization.Away.lift dZP hφP_unit
  have hφ0_apply : ∀ a : P, φ0 (ι0 a) = φP a := fun a => by
    rw [hι0_alg]; exact IsLocalization.Away.lift_eq dZP hφP_unit a
  let xQ : Matrix (Fin (k + 2)) (Fin (k + 2)) L_Q := (XMat k).map (ιQ.comp mkQ)
  have hxQ_rest : ∀ p : MinorRest k i₀ j₀, xQ p.1.1 p.1.2 = φ0 (ι0 (MvPolynomial.X p)) := by
    rintro ⟨⟨r, c⟩, hp⟩
    rw [hφ0_apply]
    dsimp only [xQ, Matrix.map_apply, XMat, φP]
    rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
  have hxQ_Schur := hSchur (S := L_Q) φ0 xQ hxQ_rest
  have hxQ_det : xQ.det = 1 := by
    have h0 : mkQ ((XMat k).det - MvPolynomial.C 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by
        change (XMat k).det - MvPolynomial.C 1 ∈ Ideal.span {(XMat k).det - MvPolynomial.C 1, M00A k}
        exact Ideal.subset_span (Set.mem_insert _ _))
    have h1 : ιQ (mkQ ((XMat k).det)) = ιQ (mkQ (MvPolynomial.C 1)) := by
      apply sub_eq_zero.mp; rw [← map_sub, ← map_sub, h0, map_zero]
    rw [← map_det_eq (ιQ.comp mkQ) (XMat k)]
    change ιQ (mkQ (XMat k).det) = 1
    rw [h1, map_one (MvPolynomial.C : ℂ →+* MatPoly k), map_one, map_one]
  have hxQ_M00 : (xQ.submatrix Fin.succ Fin.succ).det = 0 := by
    have h0 : mkQ (M00A k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by
        change M00A k ∈ Ideal.span {(XMat k).det - MvPolynomial.C 1, M00A k}
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have h1 : (ιQ.comp mkQ) (M00A k) = 0 := by
      change ιQ (mkQ (M00A k)) = 0; rw [h0, map_zero]
    have hdet_eq : (ιQ.comp mkQ) (M00A k) = (xQ.submatrix Fin.succ Fin.succ).det :=
      map_det_eq (ιQ.comp mkQ) ((XMat k).submatrix Fin.succ Fin.succ)
    rw [← hdet_eq]; exact h1
  have hφ0_det_unit : IsUnit (φ0 ZL.det) := hdZL_unit.map φ0
  have hxQ_11 : xQ i₀.succ j₀.succ - φ0 (δL 1 1) = 0 := by
    have h2 := hxQ_Schur.2
    rw [hxQ_M00, mul_zero] at h2
    obtain ⟨u, hu⟩ := hφ0_det_unit
    have h3 : (u⁻¹ : L_Qˣ).1 * (φ0 ZL.det * (xQ i₀.succ j₀.succ - φ0 (δL 1 1))) = 0 := by
      rw [← h2, mul_zero]
    rwa [← mul_assoc, ← hu, u.inv_mul, one_mul] at h3
  let φ2 : MvPolynomial (Fin 2) L0 →+* L_Q :=
    MvPolynomial.eval₂Hom φ0 (fun a : Fin 2 => if a = 0 then xQ 0 0 - φ0 (δL 0 0) else xQ 0 j₀.succ - φ0 (δL 0 1))
  have hφ2_X1 : IsUnit (φ2 (MvPolynomial.X 1)) := by
    have h1 := hxQ_Schur.1
    rw [hxQ_det, mul_one, hxQ_11, mul_zero, zero_sub] at h1
    refine isUnit_iff_exists_inv.mpr ⟨-((ε : L_Q) * φ0 ZL.det * (xQ i₀.succ 0 - φ0 (δL 1 0))), ?_⟩
    have hX1 : φ2 (MvPolynomial.X 1) = xQ 0 j₀.succ - φ0 (δL 0 1) := by
      dsimp only [φ2]; rw [MvPolynomial.eval₂Hom_X']; simp
    rw [hX1]
    calc (xQ 0 j₀.succ - φ0 (δL 0 1)) * -((ε : L_Q) * φ0 ZL.det * (xQ i₀.succ 0 - φ0 (δL 1 0)))
        = (ε : L_Q) * (φ0 ZL.det * -((xQ 0 j₀.succ - φ0 (δL 0 1)) * (xQ i₀.succ 0 - φ0 (δL 1 0)))) := by ring
      _ = (ε : L_Q) * (ε : L_Q) := by rw [← h1]
      _ = 1 := hε_sq (S := L_Q) ε
  let G : D →+* L_Q := IsLocalization.Away.lift (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L0) hφ2_X1
  have hG_apply : ∀ b : MvPolynomial (Fin 2) L0, G (ιD b) = φ2 b := fun b => by
    rw [hιD_alg]; exact IsLocalization.Away.lift_eq (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L0) hφ2_X1 b
  have hG_ι0D : ∀ z : L0, G (ι0D z) = φ0 z := fun z => by
    change G (ιD (MvPolynomial.C z)) = φ0 z
    rw [hG_apply]; exact MvPolynomial.eval₂Hom_C _ _ z
  have hG_t0 : G t0 = xQ 0 0 - φ0 (δL 0 0) := by
    change G (ιD (MvPolynomial.X 0)) = _; rw [hG_apply, MvPolynomial.eval₂Hom_X']; simp
  have hG_t1 : G t1 = xQ 0 j₀.succ - φ0 (δL 0 1) := by
    change G (ιD (MvPolynomial.X 1)) = _; rw [hG_apply, MvPolynomial.eval₂Hom_X']; simp
  have hGF : G.comp F = RingHom.id L_Q := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change G (F (ιQ (mkQ (MvPolynomial.C c)))) = ιQ (mkQ (MvPolynomial.C c))
      rw [hF_apply, hψ_C c, hG_ι0D, hφ0_apply]
      exact MvPolynomial.eval₂Hom_C _ _ c
    · intro p
      change G (F (ιQ (mkQ (MvPolynomial.X p)))) = ιQ (mkQ (MvPolynomial.X p))
      rw [hF_apply]
      have hG_add : ∀ a b : D, G (a + b) = G a + G b := fun a b => G.map_add a b
      have hG_mul : ∀ a b : D, G (a * b) = G a * G b := fun a b => G.map_mul a b
      have hG_neg : ∀ a : D, G (-a) = -G a := fun a =>
        eq_neg_of_add_eq_zero_left (by rw [← hG_add, neg_add_cancel, G.map_zero])
      by_cases h00 : p = p00
      · subst h00
        rw [hψ_00, hG_add, hG_ι0D, hG_t0, sub_add_cancel]; rfl
      · by_cases h01 : p = p01
        · subst h01
          rw [hψ_01, hG_add, hG_ι0D, hG_t1, sub_add_cancel]; rfl
        · by_cases h10 : p = p10
          · subst h10
            rw [hψ_10, hG_add, hG_neg, hG_mul, hG_ι0D, hG_ι0D]
            have hG_ut1 : G (ut1⁻¹ : Dˣ).1 * (xQ 0 j₀.succ - φ0 (δL 0 1)) = 1 := by
              rw [← hG_t1, ← hG_mul]; dsimp only [t1]; rw [← hut1, ut1.inv_mul, G.map_one]
            have h1 := hxQ_Schur.1
            rw [hxQ_det, mul_one, hxQ_11, mul_zero, zero_sub] at h1
            have hrel : (xQ 0 j₀.succ - φ0 (δL 0 1)) * (xQ i₀.succ 0 - φ0 (δL 1 0)) =
                -(φ0 ((ε : L0) * ⅟ ZL.det)) := by
              have h2 : φ0 (⅟ ZL.det) * (ε : L_Q) =
                  -((xQ 0 j₀.succ - φ0 (δL 0 1)) * (xQ i₀.succ 0 - φ0 (δL 1 0))) := by
                calc φ0 (⅟ ZL.det) * (ε : L_Q)
                    = φ0 (⅟ ZL.det) * (φ0 ZL.det * -((xQ 0 j₀.succ - φ0 (δL 0 1)) * (xQ i₀.succ 0 - φ0 (δL 1 0)))) := by
                        rw [h1]
                  _ = φ0 (⅟ ZL.det * ZL.det) * -((xQ 0 j₀.succ - φ0 (δL 0 1)) * (xQ i₀.succ 0 - φ0 (δL 1 0))) := by
                        rw [← mul_assoc, ← φ0.map_mul]
                  _ = -((xQ 0 j₀.succ - φ0 (δL 0 1)) * (xQ i₀.succ 0 - φ0 (δL 1 0))) := by
                        rw [invOf_mul_self, φ0.map_one, one_mul]
              have h3 : φ0 ((ε : L0) * ⅟ ZL.det) = φ0 (⅟ ZL.det) * (ε : L_Q) := by
                rw [φ0.map_mul, map_intCast, mul_comm]
              rw [h3, h2, neg_neg]
            have h10_eq : -(φ0 ((ε : L0) * ⅟ ZL.det) * G (ut1⁻¹ : Dˣ).1) = xQ i₀.succ 0 - φ0 (δL 1 0) := by
              calc -(φ0 ((ε : L0) * ⅟ ZL.det) * G (ut1⁻¹ : Dˣ).1)
                  = (-(φ0 ((ε : L0) * ⅟ ZL.det))) * G (ut1⁻¹ : Dˣ).1 := (neg_mul _ _).symm
                _ = ((xQ 0 j₀.succ - φ0 (δL 0 1)) * (xQ i₀.succ 0 - φ0 (δL 1 0))) * G (ut1⁻¹ : Dˣ).1 := by
                    rw [← hrel]
                _ = (G (ut1⁻¹ : Dˣ).1 * (xQ 0 j₀.succ - φ0 (δL 0 1))) * (xQ i₀.succ 0 - φ0 (δL 1 0)) := by
                    rw [mul_comm ((xQ 0 j₀.succ - φ0 (δL 0 1)) * _) _, ← mul_assoc]
                _ = xQ i₀.succ 0 - φ0 (δL 1 0) := by rw [hG_ut1, one_mul]
            rw [h10_eq, sub_add_cancel]; rfl
          · by_cases h11 : p = p11
            · subst h11
              rw [hψ_11, hG_ι0D]
              exact (sub_eq_zero.mp hxQ_11).symm
            · rw [hψ_rest ⟨p, ⟨h00, h01, h10, h11⟩⟩, hG_ι0D, hφ0_apply]
              exact MvPolynomial.eval₂Hom_X' _ _ _
  have hF_φ0 : ∀ z : L0, F (φ0 z) = ι0D z := by
    have hcomp : F.comp φ0 = ι0D := by
      apply IsLocalization.ringHom_ext (Submonoid.powers dZP)
      apply MvPolynomial.ringHom_ext
      · intro c
        change F (φ0 (algebraMap P L0 (MvPolynomial.C c))) = ι0D (algebraMap P L0 (MvPolynomial.C c))
        rw [← hι0_alg, hφ0_apply, show φP (MvPolynomial.C c) = ιQ (mkQ (MvPolynomial.C c)) from MvPolynomial.eval₂Hom_C _ _ c,
          hF_apply, hψ_C c]
      · intro p
        change F (φ0 (algebraMap P L0 (MvPolynomial.X p))) = ι0D (algebraMap P L0 (MvPolynomial.X p))
        rw [← hι0_alg, hφ0_apply, show φP (MvPolynomial.X p) = ιQ (mkQ (MvPolynomial.X p.1)) from MvPolynomial.eval₂Hom_X' _ _ p,
          hF_apply, hψ_rest p]
    exact fun z => RingHom.congr_fun hcomp z
  have hFG : F.comp G = RingHom.id D := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L0))
    apply MvPolynomial.ringHom_ext
    · intro z
      change F (G (algebraMap (MvPolynomial (Fin 2) L0) D (MvPolynomial.C z))) =
        algebraMap (MvPolynomial (Fin 2) L0) D (MvPolynomial.C z)
      rw [← hιD_alg]
      exact (congrArg F (hG_ι0D z)).trans (hF_φ0 z)
    · intro a
      fin_cases a
      · change F (G (algebraMap (MvPolynomial (Fin 2) L0) D (MvPolynomial.X 0))) =
          algebraMap (MvPolynomial (Fin 2) L0) D (MvPolynomial.X 0)
        rw [← hιD_alg]
        change F (G t0) = t0
        rw [hG_t0, map_sub F, hF_φ0, show F (xQ 0 0) = ψ (MvPolynomial.X (0, 0)) from hF_apply (MvPolynomial.X (0, 0)),
          hψ_00, add_sub_cancel_right]
      · change F (G (algebraMap (MvPolynomial (Fin 2) L0) D (MvPolynomial.X 1))) =
          algebraMap (MvPolynomial (Fin 2) L0) D (MvPolynomial.X 1)
        rw [← hιD_alg]
        change F (G t1) = t1
        rw [hG_t1, map_sub F, hF_φ0, show F (xQ 0 j₀.succ) = ψ (MvPolynomial.X (0, j₀.succ)) from hF_apply (MvPolynomial.X (0, j₀.succ)),
          hψ_01, add_sub_cancel_right]
  exact isDomain_of_ringEquiv (RingEquiv.ofHomInv G F hFG hGF)

private lemma quot_mod_minor_of_abs (k : ℕ) (i₀ j₀ : Fin (k + 1))
    (L0 D : Type) [CommRing L0] [CommRing D] [IsDomain D]
    (dZP : MvPolynomial (MinorRest k i₀ j₀) ℂ)
    (ι0 : MvPolynomial (MinorRest k i₀ j₀) ℂ →+* L0)
    [Algebra (MvPolynomial (MinorRest k i₀ j₀) ℂ) L0]
    (hι0_alg : ι0 = algebraMap (MvPolynomial (MinorRest k i₀ j₀) ℂ) L0)
    [IsLocalization.Away dZP L0]
    (ιD : MvPolynomial (Fin 2) L0 →+* D)
    [Algebra (MvPolynomial (Fin 2) L0) D]
    (hιD_alg : ιD = algebraMap (MvPolynomial (Fin 2) L0) D)
    [IsLocalization.Away (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L0) D]
    (ut1 : Dˣ) (hut1 : (ut1 : D) = ιD (MvPolynomial.X 1))
    (ZL : Matrix (Fin k) (Fin k) L0) [Invertible ZL]
    (hZL_eq : ∀ r c : Fin k, ZL r c = ι0 (MvPolynomial.X (⟨((i₀.succAbove r).succ, (j₀.succAbove c).succ),
      ⟨fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
       fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
       fun h => Fin.succ_ne_zero _ (congrArg Prod.snd h),
       fun h => Fin.succAbove_ne i₀ r (Fin.succ_injective _ (congrArg Prod.fst h))⟩⟩ : MinorRest k i₀ j₀)))
    (hdZL_unit : IsUnit ZL.det) [Invertible ZL.det]
    (δL : Matrix (Fin 2) (Fin 2) L0)
    (hSchur : ∀ {S : Type} [CommRing S] (h : L0 →+* S) (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S),
      (∀ (p : MinorRest k i₀ j₀), M p.1.1 p.1.2 = h (ι0 (MvPolynomial.X p))) →
      ((Equiv.Perm.sign ((eIdx i₀).symm.trans (eIdx j₀)) : ℤˣ) : S) * M.det = h ZL.det *
        ((M 0 0 - h (δL 0 0)) * (M i₀.succ j₀.succ - h (δL 1 1)) -
         (M 0 j₀.succ - h (δL 0 1)) * (M i₀.succ 0 - h (δL 1 0))) ∧
      ((Equiv.Perm.sign ((eIdx1 i₀).symm.trans (eIdx1 j₀)) : ℤˣ) : S) * (M.submatrix Fin.succ Fin.succ).det =
        h ZL.det * (M i₀.succ j₀.succ - h (δL 1 1)))
    (hdZP_eq : dZP = Matrix.det (fun r c : Fin k => (MvPolynomial.X (⟨((i₀.succAbove r).succ, (j₀.succAbove c).succ),
      ⟨fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
       fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
       fun h => Fin.succ_ne_zero _ (congrArg Prod.snd h),
       fun h => Fin.succAbove_ne i₀ r (Fin.succ_injective _ (congrArg Prod.fst h))⟩⟩ : MinorRest k i₀ j₀) : MvPolynomial (MinorRest k i₀ j₀) ℂ))) :
    IsDomain (Localization.Away (mkQMinor k ((((XMat k).submatrix Fin.succ Fin.succ).submatrix i₀.succAbove j₀.succAbove).det))) := by
  classical
  let J : Ideal (MatPoly k) := detMinorIdeal k
  let mkQ : MatPoly k →+* QMinorRing k := mkQMinor k
  let dZA : MatPoly k := (((XMat k).submatrix Fin.succ Fin.succ).submatrix i₀.succAbove j₀.succAbove).det
  let s : QMinorRing k := mkQ dZA
  let p00 : Fin (k + 2) × Fin (k + 2) := (0, 0)
  let p01 : Fin (k + 2) × Fin (k + 2) := (0, j₀.succ)
  let p10 : Fin (k + 2) × Fin (k + 2) := (i₀.succ, 0)
  let p11 : Fin (k + 2) × Fin (k + 2) := (i₀.succ, j₀.succ)
  have hne01 : p00 ≠ p01 := fun h => Fin.succ_ne_zero j₀ (congrArg Prod.snd h).symm
  have hne10 : p00 ≠ p10 := fun h => Fin.succ_ne_zero i₀ (congrArg Prod.fst h).symm
  have hne11 : p00 ≠ p11 := fun h => Fin.succ_ne_zero i₀ (congrArg Prod.fst h).symm
  have hne01_10 : p01 ≠ p10 := fun h => Fin.succ_ne_zero i₀ (congrArg Prod.fst h).symm
  have hne01_11 : p01 ≠ p11 := fun h => Fin.succ_ne_zero i₀ (congrArg Prod.fst h).symm
  have hne10_11 : p10 ≠ p11 := fun h => Fin.succ_ne_zero j₀ (congrArg Prod.snd h).symm
  let Rest := MinorRest k i₀ j₀
  have hmem_Z : ∀ r c : Fin k, ((i₀.succAbove r).succ, (j₀.succAbove c).succ) ≠ p00 ∧
      ((i₀.succAbove r).succ, (j₀.succAbove c).succ) ≠ p01 ∧
      ((i₀.succAbove r).succ, (j₀.succAbove c).succ) ≠ p10 ∧
      ((i₀.succAbove r).succ, (j₀.succAbove c).succ) ≠ p11 := fun r c =>
    ⟨fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
     fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
     fun h => Fin.succ_ne_zero _ (congrArg Prod.snd h),
     fun h => Fin.succAbove_ne i₀ r (Fin.succ_injective _ (congrArg Prod.fst h))⟩
  let ι0D : L0 →+* D := ιD.comp MvPolynomial.C
  let t0 : D := ιD (MvPolynomial.X 0)
  let t1 : D := ιD (MvPolynomial.X 1)
  let ε : ℤˣ := Equiv.Perm.sign ((eIdx i₀).symm.trans (eIdx j₀))
  let ε1 : ℤˣ := Equiv.Perm.sign ((eIdx1 i₀).symm.trans (eIdx1 j₀))
  let L_Q := Localization.Away s
  let ιQ : QMinorRing k →+* L_Q := algebraMap _ _
  let val10 : D := -(ι0D ((ε : L0) * ⅟ ZL.det) * (ut1⁻¹ : Dˣ).1) + ι0D (δL 1 0)
  let ψ : MatPoly k →+* D :=
    MvPolynomial.eval₂Hom (ι0D.comp (ι0.comp MvPolynomial.C)) fun p =>
      if h00 : p = p00 then t0 + ι0D (δL 0 0)
      else if h01 : p = p01 then t1 + ι0D (δL 0 1)
      else if h10 : p = p10 then val10
      else if h11 : p = p11 then ι0D (δL 1 1)
      else ι0D (ι0 (MvPolynomial.X ⟨p, ⟨h00, h01, h10, h11⟩⟩))
  have hψ_rest : ∀ p : Rest, ((XMat k).map ψ) p.1.1 p.1.2 = ι0D (ι0 (MvPolynomial.X p)) := by
    intro p
    dsimp only [Matrix.map_apply, XMat, ψ]
    rw [MvPolynomial.eval₂Hom_X', dif_neg p.2.1, dif_neg p.2.2.1, dif_neg p.2.2.2.1, dif_neg p.2.2.2.2]
  have hψ_Schur := hSchur (S := D) ι0D ((XMat k).map ψ) hψ_rest
  have hψ_00 : ((XMat k).map ψ) 0 0 = t0 + ι0D (δL 0 0) := by
    dsimp only [Matrix.map_apply, XMat, ψ]
    rw [MvPolynomial.eval₂Hom_X', dif_pos rfl]
  have hψ_01 : ((XMat k).map ψ) 0 j₀.succ = t1 + ι0D (δL 0 1) := by
    dsimp only [Matrix.map_apply, XMat, ψ]
    rw [MvPolynomial.eval₂Hom_X', dif_neg hne01.symm, dif_pos rfl]
  have hψ_10 : ((XMat k).map ψ) i₀.succ 0 = -(ι0D ((ε : L0) * ⅟ ZL.det) * (ut1⁻¹ : Dˣ).1) + ι0D (δL 1 0) := by
    dsimp only [Matrix.map_apply, XMat, ψ]
    rw [MvPolynomial.eval₂Hom_X', dif_neg hne10.symm, dif_neg hne01_10.symm, dif_pos rfl]
  have hψ_11 : ((XMat k).map ψ) i₀.succ j₀.succ = ι0D (δL 1 1) := by
    dsimp only [Matrix.map_apply, XMat, ψ]
    rw [MvPolynomial.eval₂Hom_X', dif_neg hne11.symm, dif_neg hne01_11.symm, dif_neg hne10_11.symm, dif_pos rfl]
  have hε_sq : ∀ {S : Type} [CommRing S] (u : ℤˣ), (u : S) * (u : S) = 1 := by
    intro S _ u
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hψ_M00 : ψ (M00A k) = 0 := by
    have h2 := hψ_Schur.2
    rw [hψ_11, sub_self, mul_zero] at h2
    have h3 : (ε1 : D) * ((ε1 : D) * (((XMat k).map ψ).submatrix Fin.succ Fin.succ).det) = 0 := by
      rw [h2, mul_zero]
    rw [← mul_assoc, hε_sq (S := D) ε1, one_mul] at h3
    change ψ ((XMat k).submatrix Fin.succ Fin.succ).det = 0
    rw [map_det_eq]
    exact h3
  have hψ_det : ψ ((XMat k).det - MvPolynomial.C 1) = 0 := by
    have h1 := hψ_Schur.1
    rw [hψ_00, hψ_01, hψ_10, hψ_11] at h1
    simp only [sub_self, mul_zero, add_sub_cancel_right, zero_sub, mul_neg, neg_neg] at h1
    have hdet_eq : (ε : D) * ((XMat k).map ψ).det = (ε : D) := by
      rw [h1, map_mul, map_intCast]; dsimp only [t1]; rw [← hut1]
      calc ι0D ZL.det * ((ut1 : D) * ((ε : D) * ι0D (⅟ ZL.det) * (ut1⁻¹ : Dˣ).1))
          = (ε : D) * (ι0D (ZL.det * ⅟ ZL.det)) * ((ut1 : D) * (ut1⁻¹ : Dˣ).1) := by
            rw [map_mul]; ring
        _ = (ε : D) := by rw [mul_invOf_self, map_one, ut1.mul_inv, mul_one, mul_one]
    have hdet1 : ((XMat k).map ψ).det = 1 := by
      have h' : (ε : D) * ((ε : D) * ((XMat k).map ψ).det) = (ε : D) * (ε : D) :=
        congrArg ((ε : D) * ·) hdet_eq
      rwa [← mul_assoc, hε_sq (S := D) ε, one_mul] at h'
    rw [map_sub, map_det_eq, hdet1, map_one (MvPolynomial.C : ℂ →+* MatPoly k), map_one, sub_self]
  have hψ_dZ : ψ dZA = ι0D ZL.det := by
    change ψ (((XMat k).submatrix Fin.succ Fin.succ).submatrix i₀.succAbove j₀.succAbove).det = ι0D ZL.det
    rw [map_det_eq, map_det_eq]
    congr 1; ext r c
    change ((XMat k).map ψ) (i₀.succAbove r).succ (j₀.succAbove c).succ = ι0D (ZL r c)
    rw [hZL_eq r c]
    exact hψ_rest ⟨_, hmem_Z r c⟩
  let ψbar : QMinorRing k →+* D :=
    Ideal.Quotient.lift J ψ fun f hf => by
      dsimp only [J, detMinorIdeal] at hf
      rw [Ideal.mem_span_pair] at hf
      obtain ⟨a, b, rfl⟩ := hf
      rw [map_add, map_mul, map_mul, hψ_det, hψ_M00, mul_zero, mul_zero, add_zero]
  have hψbar_s : IsUnit (ψbar s) := by
    change IsUnit (ψ dZA)
    rw [hψ_dZ]
    exact hdZL_unit.map ι0D
  let F : L_Q →+* D := Localization.awayLift ψbar s hψbar_s
  exact quot_mod_minor_build_G k i₀ j₀ L0 D dZP ι0 hι0_alg ιD hιD_alg ut1 hut1 ZL hdZL_unit δL
    hSchur hdZP_eq ψ
    (fun c => MvPolynomial.eval₂Hom_C _ _ c)
    hψ_00 hψ_01 hψ_10 hψ_11 hψ_rest F
    (fun a => awayLift_apply ψbar s hψbar_s (mkQ a))


private lemma quot_mod_minor_away_isDomain (k : ℕ) (i₀ j₀ : Fin (k + 1)) :
    IsDomain (Localization.Away
      (mkQMinor k
        ((((XMat k).submatrix Fin.succ Fin.succ).submatrix i₀.succAbove j₀.succAbove).det))) := by
  classical
  let J : Ideal (MatPoly k) := detMinorIdeal k
  let mkQ : MatPoly k →+* QMinorRing k := mkQMinor k
  let dZA : MatPoly k := (((XMat k).submatrix Fin.succ Fin.succ).submatrix i₀.succAbove j₀.succAbove).det
  let s : QMinorRing k := mkQ dZA
  let p00 : Fin (k + 2) × Fin (k + 2) := (0, 0)
  let p01 : Fin (k + 2) × Fin (k + 2) := (0, j₀.succ)
  let p10 : Fin (k + 2) × Fin (k + 2) := (i₀.succ, 0)
  let p11 : Fin (k + 2) × Fin (k + 2) := (i₀.succ, j₀.succ)
  have hne01 : p00 ≠ p01 := fun h => Fin.succ_ne_zero j₀ (congrArg Prod.snd h).symm
  have hne10 : p00 ≠ p10 := fun h => Fin.succ_ne_zero i₀ (congrArg Prod.fst h).symm
  have hne11 : p00 ≠ p11 := fun h => Fin.succ_ne_zero i₀ (congrArg Prod.fst h).symm
  have hne01_10 : p01 ≠ p10 := fun h => Fin.succ_ne_zero i₀ (congrArg Prod.fst h).symm
  have hne01_11 : p01 ≠ p11 := fun h => Fin.succ_ne_zero i₀ (congrArg Prod.fst h).symm
  have hne10_11 : p10 ≠ p11 := fun h => Fin.succ_ne_zero j₀ (congrArg Prod.snd h).symm
  let Rest := { p : Fin (k + 2) × Fin (k + 2) // p ≠ p00 ∧ p ≠ p01 ∧ p ≠ p10 ∧ p ≠ p11 }
  let P := MvPolynomial Rest ℂ
  have hmem_Z : ∀ r c : Fin k, ((i₀.succAbove r).succ, (j₀.succAbove c).succ) ≠ p00 ∧
      ((i₀.succAbove r).succ, (j₀.succAbove c).succ) ≠ p01 ∧
      ((i₀.succAbove r).succ, (j₀.succAbove c).succ) ≠ p10 ∧
      ((i₀.succAbove r).succ, (j₀.succAbove c).succ) ≠ p11 := fun r c =>
    ⟨fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
     fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
     fun h => Fin.succ_ne_zero _ (congrArg Prod.snd h),
     fun h => Fin.succAbove_ne i₀ r (Fin.succ_injective _ (congrArg Prod.fst h))⟩
  have hmem_B0 : ∀ c : Fin k, (0, (j₀.succAbove c).succ) ≠ p00 ∧
      (0, (j₀.succAbove c).succ) ≠ p01 ∧
      (0, (j₀.succAbove c).succ) ≠ p10 ∧
      (0, (j₀.succAbove c).succ) ≠ p11 := fun c =>
    ⟨fun h => Fin.succ_ne_zero _ (congrArg Prod.snd h),
     fun h => Fin.succAbove_ne j₀ c (Fin.succ_injective _ (congrArg Prod.snd h)),
     fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h).symm,
     fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h).symm⟩
  have hmem_B1 : ∀ c : Fin k, (i₀.succ, (j₀.succAbove c).succ) ≠ p00 ∧
      (i₀.succ, (j₀.succAbove c).succ) ≠ p01 ∧
      (i₀.succ, (j₀.succAbove c).succ) ≠ p10 ∧
      (i₀.succ, (j₀.succAbove c).succ) ≠ p11 := fun c =>
    ⟨fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
     fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
     fun h => Fin.succ_ne_zero _ (congrArg Prod.snd h),
     fun h => Fin.succAbove_ne j₀ c (Fin.succ_injective _ (congrArg Prod.snd h))⟩
  have hmem_C0 : ∀ r : Fin k, ((i₀.succAbove r).succ, 0) ≠ p00 ∧
      ((i₀.succAbove r).succ, 0) ≠ p01 ∧
      ((i₀.succAbove r).succ, 0) ≠ p10 ∧
      ((i₀.succAbove r).succ, 0) ≠ p11 := fun r =>
    ⟨fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
     fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
     fun h => Fin.succAbove_ne i₀ r (Fin.succ_injective _ (congrArg Prod.fst h)),
     fun h => Fin.succ_ne_zero _ (congrArg Prod.snd h).symm⟩
  have hmem_C1 : ∀ r : Fin k, ((i₀.succAbove r).succ, j₀.succ) ≠ p00 ∧
      ((i₀.succAbove r).succ, j₀.succ) ≠ p01 ∧
      ((i₀.succAbove r).succ, j₀.succ) ≠ p10 ∧
      ((i₀.succAbove r).succ, j₀.succ) ≠ p11 := fun r =>
    ⟨fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
     fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h),
     fun h => Fin.succ_ne_zero _ (congrArg Prod.snd h),
     fun h => Fin.succAbove_ne i₀ r (Fin.succ_injective _ (congrArg Prod.fst h))⟩
  let ZP : Matrix (Fin k) (Fin k) P :=
    fun r c => MvPolynomial.X ⟨((i₀.succAbove r).succ, (j₀.succAbove c).succ), hmem_Z r c⟩
  let dZP : P := ZP.det
  have hdZP_ne : dZP ≠ 0 := by
    intro h0
    let ev : P →+* ℂ := MvPolynomial.eval (fun q : Rest =>
      if ∃ r : Fin k, q.1 = ((i₀.succAbove r).succ, (j₀.succAbove r).succ) then 1 else 0)
    have h1 : ev dZP = 1 := by
      change ev ZP.det = 1
      rw [map_det_eq]
      have hmat : ZP.map ev = (1 : Matrix (Fin k) (Fin k) ℂ) := by
        apply Matrix.ext; intro r c
        rw [Matrix.map_apply, show ZP r c = MvPolynomial.X _ from rfl, MvPolynomial.eval_X, Matrix.one_apply]
        by_cases hrc : r = c
        · subst hrc
          rw [if_pos rfl]
          exact if_pos ⟨r, rfl⟩
        · rw [if_neg hrc]
          refine if_neg ?_
          rintro ⟨r', hr'⟩
          have hr1 : r = r' := Fin.succAbove_right_injective (Fin.succ_injective _ (congrArg Prod.fst hr'))
          have hc1 : c = r' := Fin.succAbove_right_injective (Fin.succ_injective _ (congrArg Prod.snd hr'))
          exact hrc (hr1.trans hc1.symm)
      rw [hmat, Matrix.det_one]
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  let L0 := Localization.Away dZP
  letI : CommRing L0 := inferInstanceAs (CommRing (Localization.Away dZP))
  haveI : IsDomain L0 := isDomain_localization_away hdZP_ne
  let ι0 : P →+* L0 := algebraMap P L0
  let D := Localization.Away (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L0)
  letI : CommRing D := inferInstanceAs (CommRing (Localization.Away (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L0)))
  have hX1_ne : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L0) ≠ 0 := MvPolynomial.X_ne_zero _
  haveI : IsDomain D := isDomain_localization_away hX1_ne
  let ιD : MvPolynomial (Fin 2) L0 →+* D := algebraMap _ _
  let ι0D : L0 →+* D := ιD.comp MvPolynomial.C
  let t0 : D := ιD (MvPolynomial.X 0)
  let t1 : D := ιD (MvPolynomial.X 1)
  have ht1_unit : IsUnit t1 := IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨ut1, hut1⟩ := ht1_unit
  let ZL : Matrix (Fin k) (Fin k) L0 := ZP.map ι0
  have hdZL_unit : IsUnit ZL.det := by
    rw [← map_det_eq ι0 ZP]
    exact IsLocalization.Away.algebraMap_isUnit dZP
  letI : Invertible ZL.det := hdZL_unit.invertible
  letI : Invertible ZL := Matrix.invertibleOfDetInvertible ZL
  let B2L : Matrix (Fin 2) (Fin k) L0 := fun a c =>
    if a = 0 then ι0 (MvPolynomial.X ⟨(0, (j₀.succAbove c).succ), hmem_B0 c⟩)
    else ι0 (MvPolynomial.X ⟨(i₀.succ, (j₀.succAbove c).succ), hmem_B1 c⟩)
  let C2L : Matrix (Fin k) (Fin 2) L0 := fun r b =>
    if b = 0 then ι0 (MvPolynomial.X ⟨((i₀.succAbove r).succ, 0), hmem_C0 r⟩)
    else ι0 (MvPolynomial.X ⟨((i₀.succAbove r).succ, j₀.succ), hmem_C1 r⟩)
  let δL : Matrix (Fin 2) (Fin 2) L0 := B2L * ⅟ ZL * C2L
  let ε : ℤˣ := Equiv.Perm.sign ((eIdx i₀).symm.trans (eIdx j₀))
  let ε1 : ℤˣ := Equiv.Perm.sign ((eIdx1 i₀).symm.trans (eIdx1 j₀))
  have hSchur : ∀ {S : Type} [CommRing S] (h : L0 →+* S) (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S),
      (∀ (p : Rest), M p.1.1 p.1.2 = h (ι0 (MvPolynomial.X p))) →
      (ε : S) * M.det = h ZL.det *
        ((M 0 0 - h (δL 0 0)) * (M i₀.succ j₀.succ - h (δL 1 1)) -
         (M 0 j₀.succ - h (δL 0 1)) * (M i₀.succ 0 - h (δL 1 0))) ∧
      (ε1 : S) * (M.submatrix Fin.succ Fin.succ).det = h ZL.det * (M i₀.succ j₀.succ - h (δL 1 1)) := by
    intro S _ h M hM
    have hZ_eq : (fun r c => M (i₀.succAbove r).succ (j₀.succAbove c).succ) = ZL.map h := by
      ext r c; exact hM ⟨_, hmem_Z r c⟩
    have hB2_eq : (fun (a : Fin 2) (c : Fin k) => M (eIdx i₀ (Sum.inl a)) (j₀.succAbove c).succ) = B2L.map h := by
      ext a c; fin_cases a
      · exact hM ⟨_, hmem_B0 c⟩
      · exact hM ⟨_, hmem_B1 c⟩
    have hC2_eq : (fun (r : Fin k) (b : Fin 2) => M (i₀.succAbove r).succ (eIdx j₀ (Sum.inl b))) = C2L.map h := by
      ext r b; fin_cases b
      · exact hM ⟨_, hmem_C0 r⟩
      · exact hM ⟨_, hmem_C1 r⟩
    exact quot_mod_minor_schur_aux k i₀ j₀ ZL B2L C2L h M hZ_eq hB2_eq hC2_eq
  exact quot_mod_minor_of_abs k i₀ j₀ L0 D dZP ι0 rfl ιD rfl ut1 hut1 ZL (fun _ _ => rfl) hdZL_unit δL hSchur rfl
private lemma quot_mod_minor_isDomain (k : ℕ) :
    IsDomain (QMinorRing k) := by
  let J : Ideal (MatPoly k) := detMinorIdeal k
  let mkQ : MatPoly k →+* QMinorRing k := mkQMinor k
  let s : Fin (k + 1) × Fin (k + 1) → QMinorRing k := fun p =>
    mkQ ((((XMat k).submatrix Fin.succ Fin.succ).submatrix p.1.succAbove p.2.succAbove).det)
  let a : Fin (k + 1) × Fin (k + 1) → QMinorRing k := fun p =>
    mkQ ((-1 : MatPoly k) ^ (p.2.succ : ℕ) * (-1 : MatPoly k) ^ (p.1 : ℕ) *
      (XMat k) 0 p.2.succ * (XMat k) p.1.succ 0)
  have hsum : ∑ p : Fin (k + 1) × Fin (k + 1), a p * s p = 1 := by
    rw [Fintype.sum_prod_type_right]
    have hexp := det_expand_row0_col0 (XMat k)
    have h1 : mkQ ((XMat k).det - (XMat k) 0 0 * ((XMat k).submatrix Fin.succ Fin.succ).det) = 1 := by
      have hdet0 : mkQ ((XMat k).det - MvPolynomial.C 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      have hM0 : mkQ (((XMat k).submatrix Fin.succ Fin.succ).det) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [M00A]))
      rw [map_sub, map_mul, hM0, mul_zero, sub_zero]
      have hdet1 : mkQ (XMat k).det = mkQ (MvPolynomial.C 1) :=
        sub_eq_zero.mp (by rw [← map_sub]; exact hdet0)
      rw [hdet1]; simp
    rw [← h1, hexp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_mul]
  let ev : MatPoly k →+* ℂ := MvPolynomial.eval (fun p => X0 k p.1 p.2)
  have hev_det : ev ((XMat k).det - MvPolynomial.C 1) = 0 := by
    rw [map_sub, map_det_eq]
    have hmat : (XMat k).map ev = X0 k := by ext i j; simp [XMat, ev]
    rw [hmat, X0_det_eq_one, MvPolynomial.eval_C, sub_self]
  have hev_M00 : ev (M00A k) = 0 := by
    change ev ((XMat k).submatrix Fin.succ Fin.succ).det = 0
    rw [map_det_eq]
    have hmat : ((XMat k).submatrix Fin.succ Fin.succ).map ev = Y0 k := by
      ext i j; simp [XMat, ev, ← X0_submatrix_succ]
    rw [hmat, Y0_det_eq_zero]
  let evQ : QMinorRing k →+* ℂ :=
    Ideal.Quotient.lift J ev fun f hf => by
      dsimp only [J, detMinorIdeal] at hf
      rw [Ideal.mem_span_pair] at hf
      obtain ⟨u, v, rfl⟩ := hf
      rw [map_add, map_mul, map_mul, hev_det, hev_M00, mul_zero, mul_zero, add_zero]
  have hevQ_s_ne : ∀ p : Fin (k + 1) × Fin (k + 1), evQ (s p) ≠ 0 := by
    intro p
    change ev ((((XMat k).submatrix Fin.succ Fin.succ).submatrix p.1.succAbove p.2.succAbove).det) ≠ 0
    rw [map_det_eq]
    have hmat : (((XMat k).submatrix Fin.succ Fin.succ).submatrix p.1.succAbove p.2.succAbove).map ev =
        (Y0 k).submatrix p.1.succAbove p.2.succAbove := by
      ext r c; simp [XMat, ev, ← X0_submatrix_succ]
    rw [hmat]
    exact Y0_minor_det_ne_zero k p.1 p.2
  refine isDomain_of_localization_away Finset.univ ⟨(0, 0), Finset.mem_univ _⟩ s a hsum ?_ ?_
  · intro p _
    exact quot_mod_minor_away_isDomain k p.1 p.2
  · intro p _ q _ h0
    let lift_p : Localization.Away (s p) →+* ℂ :=
      Localization.awayLift evQ (s p) (isUnit_iff_ne_zero.mpr (hevQ_s_ne p))
    have h1 := congrArg lift_p h0
    rw [map_zero] at h1
    have h2 : lift_p (algebraMap _ _ (s q)) = evQ (s q) :=
      awayLift_apply evQ (s p) (isUnit_iff_ne_zero.mpr (hevQ_s_ne p)) (s q)
    rw [h2] at h1
    exact hevQ_s_ne q h1

private lemma prime_M00_in_quot (k : ℕ) :
    Prime (Ideal.Quotient.mk (detIdeal k) (M00A k)) := by
  haveI : IsDomain (MatPoly k ⧸ detIdeal k) := quotDetSubOne_isDomain k
  let I : Ideal (MatPoly k) := detIdeal k
  let R := MatPoly k ⧸ I
  let mkI : MatPoly k →+* R := Ideal.Quotient.mk I
  let m₀ : R := mkI (M00A k)
  let J : Ideal (MatPoly k) := detMinorIdeal k
  have hm0_ne : m₀ ≠ 0 := by
    intro h0
    have hmem : M00A k ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h0
    dsimp only [I, detIdeal] at hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    let evI : MatPoly k →+* ℂ := MvPolynomial.eval (fun p => if p.1 = p.2 then 1 else 0)
    have h1 := congrArg evI hq
    have hdet : evI ((XMat k).det - MvPolynomial.C 1) = 0 := by
      rw [map_sub, map_det_eq]
      have hmat : (XMat k).map evI = (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) := by
        ext i j; simp [XMat, evI, Matrix.one_apply]
      rw [hmat, Matrix.det_one, MvPolynomial.eval_C, sub_self]
    have hM : evI (M00A k) = 1 := by
      change evI ((XMat k).submatrix Fin.succ Fin.succ).det = 1
      rw [map_det_eq]
      have hmat : ((XMat k).submatrix Fin.succ Fin.succ).map evI = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
        ext i j
        simp only [Matrix.map_apply, Matrix.submatrix_apply, XMat, evI, MvPolynomial.eval_X, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
          simp [hij, this]
      rw [hmat, Matrix.det_one]
    rw [hM, map_mul, hdet, zero_mul] at h1
    exact one_ne_zero h1
  let F0 : R →+* (MatPoly k ⧸ J) :=
    Ideal.Quotient.lift I (Ideal.Quotient.mk J) fun f hf => by
      dsimp only [I, detIdeal] at hf
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨q, rfl⟩ := hf
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right q J (Ideal.subset_span (by simp)))
  let F : (R ⧸ Ideal.span {m₀}) →+* (MatPoly k ⧸ J) :=
    Ideal.Quotient.lift (Ideal.span {m₀}) F0 fun r hr => by
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨q, rfl⟩ := hr
      rw [map_mul]
      have h0 : F0 m₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [h0, zero_mul]
  let mkR : R →+* (R ⧸ Ideal.span {m₀}) := Ideal.Quotient.mk (Ideal.span {m₀})
  let G : (MatPoly k ⧸ J) →+* (R ⧸ Ideal.span {m₀}) :=
    Ideal.Quotient.lift J (mkR.comp mkI) fun f hf => by
      dsimp only [J, detMinorIdeal] at hf
      rw [Ideal.mem_span_pair] at hf
      obtain ⟨a, b, rfl⟩ := hf
      have h1 : mkI ((XMat k).det - MvPolynomial.C 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have h2 : mkR (mkI (M00A k)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      change mkR (mkI (a * ((XMat k).det - MvPolynomial.C 1) + b * M00A k)) = 0
      rw [map_add mkI, map_mul mkI, map_mul mkI, h1, mul_zero, zero_add, map_mul mkR, h2, mul_zero]
  have hGF : G.comp F = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply Ideal.Quotient.ringHom_ext
    exact RingHom.ext fun _ => rfl
  have hFG : F.comp G = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    exact RingHom.ext fun _ => rfl
  haveI : IsDomain (MatPoly k ⧸ J) := quot_mod_minor_isDomain k
  haveI : IsDomain (R ⧸ Ideal.span {m₀}) :=
    isDomain_of_ringEquiv (RingEquiv.ofHomInv G F hFG hGF)
  have hspan_prime : (Ideal.span {m₀}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime (Ideal.span {m₀})).mp inferInstance
  exact (Ideal.span_singleton_prime hm0_ne).mp hspan_prime

private lemma ufd_quotDetSubOne_one :
    ∃ (_ : IsDomain (QuotDetSubOne 1)), UniqueFactorizationMonoid (QuotDetSubOne 1) := by
  let A := MvPolynomial (Fin 1 × Fin 1) ℂ
  let f : A := Matrix.det (fun (i : Fin 1) => fun (j : Fin 1) => (MvPolynomial.X (i, j) : A)) - MvPolynomial.C 1
  have hf_eq : f = MvPolynomial.X (0, 0) - MvPolynomial.C 1 := by
    simp [f, Matrix.det_fin_one]
  let ev : A →+* ℂ := MvPolynomial.eval (fun _ => 1)
  have hev_f : ev f = 0 := by
    rw [hf_eq, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]
  let mk : A →+* QuotDetSubOne 1 := Ideal.Quotient.mk (Ideal.span {f})
  let F : QuotDetSubOne 1 →+* ℂ :=
    Ideal.Quotient.lift (Ideal.span {f}) ev fun g hg => by
      rw [Ideal.mem_span_singleton] at hg
      obtain ⟨q, rfl⟩ := hg
      rw [map_mul, hev_f, zero_mul]
  let G : ℂ →+* QuotDetSubOne 1 := mk.comp MvPolynomial.C
  have hGF : G.comp F = RingHom.id (QuotDetSubOne 1) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change mk (MvPolynomial.C (ev (MvPolynomial.C c))) = mk (MvPolynomial.C c)
      rw [MvPolynomial.eval_C]
    · intro p
      rcases p with ⟨i, j⟩
      fin_cases i; fin_cases j
      change mk (MvPolynomial.C (ev (MvPolynomial.X (0, 0)))) = mk (MvPolynomial.X (0, 0))
      rw [MvPolynomial.eval_X]
      symm
      apply sub_eq_zero.mp
      rw [← map_sub, ← hf_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hFG : F.comp G = RingHom.id ℂ := by
    ext c
    change ev (MvPolynomial.C c) = c
    rw [MvPolynomial.eval_C]
  let e : ℂ ≃+* QuotDetSubOne 1 := RingEquiv.ofHomInv G F hFG hGF
  haveI : IsDomain (QuotDetSubOne 1) := isDomain_of_ringEquiv e
  exact ⟨inferInstance, ufm_of_ringEquiv e⟩

private lemma ufd_quotDetSubOne_succ_succ (k : ℕ) :
    ∃ (_ : IsDomain (QuotDetSubOne (k + 2))),
      UniqueFactorizationMonoid (QuotDetSubOne (k + 2)) := by
  have hdom : IsDomain (QRing k) := quotDetSubOne_isDomain k
  haveI : IsDomain (QRing k) := hdom
  haveI : IsNoetherianRing (MatPoly k) := mvPolynomial_isNoetherianRing
  haveI : IsNoetherianRing (QRing k) :=
    isNoetherianRing_of_surjective _ _ (mkQRing k) Ideal.Quotient.mk_surjective
  let m₀ : QRing k := mkQRing k (M00A k)
  have hm₀_prime : Prime m₀ := prime_M00_in_quot k
  haveI : IsDomain (Localization.Away m₀) := isDomain_localization_away hm₀_prime.ne_zero
  haveI : UniqueFactorizationMonoid (BPoly k) := mvPolynomial_ufm
  haveI : IsDomain (Localization.Away (M00B k)) := isDomain_localization_away (M00B_ne_zero k)
  haveI : UniqueFactorizationMonoid (Localization.Away (M00B k)) :=
    ufm_localization_away (M00B_ne_zero k)
  obtain ⟨e⟩ := quot_away_M00_equiv k
  have hufd_loc : UniqueFactorizationMonoid (Localization.Away m₀) := ufm_of_ringEquiv e.symm
  have hufd : UniqueFactorizationMonoid (QRing k) :=
    ufm_of_prime_localization_away hm₀_prime hufd_loc
  exact ⟨hdom, hufd⟩

end FateX37

/--
Let $R=\mathbb{C}[x_{11},x_{12},\dots,x_{1n},x_{21},x_{22},\dots,
x_{2n},\dots,x_{n1},x_{n2},\dots,x_{nn}]/(\det(x_{ij})-1)$,
show that $R$ is a unique factorization domain.
-/
theorem ufd_quotDetSubOne (n : ℕ) (h : n ≥ 1) : ∃ (h : IsDomain (QuotDetSubOne n)),
    UniqueFactorizationMonoid (QuotDetSubOne n) := by
  match n with
  | 0 => omega
  | 1 => exact FateX37.ufd_quotDetSubOne_one
  | k + 2 => exact FateX37.ufd_quotDetSubOne_succ_succ k
