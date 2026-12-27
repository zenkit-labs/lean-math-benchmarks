import Mathlib

/-- Let $R$ be a UFD with two nonassociate prime elements $p$ and $q$ such that every prime
element is an associate of either $p$ or $q$.  Prove that $R$ is a PID. -/
theorem isPrincipalIdealRing_of_associated_or_associated {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {p q : R} (hp : Prime p) (hq : Prime q) (hpq : ¬ Associated p q)
    (h : ∀ {x : R}, Prime x → Associated x p ∨ Associated x q) :
    IsPrincipalIdealRing R := by
  classical
  have hprod : ∀ s : Multiset R, (∀ r ∈ s, Irreducible r) →
      ∃ a b : ℕ, Associated s.prod (p ^ a * q ^ b) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      exact ⟨0, 0, by simp⟩
    | cons r s ih =>
      intro hs
      have hr : Prime r :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp (hs r (Multiset.mem_cons_self r s))
      rcases ih (fun t ht => hs t (Multiset.mem_cons_of_mem ht)) with ⟨a, b, hab⟩
      rcases h hr with hrp | hrq
      · refine ⟨a + 1, b, ?_⟩
        rw [Multiset.prod_cons]
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hrp.mul_mul hab
      · refine ⟨a, b + 1, ?_⟩
        rw [Multiset.prod_cons]
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hrq.mul_mul hab
  have hfact : ∀ x : R, x ≠ 0 → ∃ a b : ℕ, Associated x (p ^ a * q ^ b) := by
    intro x hx
    rcases hprod (UniqueFactorizationMonoid.factors x)
      (fun r hr => UniqueFactorizationMonoid.irreducible_of_factor r hr) with ⟨a, b, hab⟩
    exact ⟨a, b, (UniqueFactorizationMonoid.factors_prod hx).symm.trans hab⟩
  have hcop : IsCoprime p q := by
    have hpq_ne : p + q ≠ 0 := by
      intro h0
      apply hpq
      refine ⟨-1, ?_⟩
      have : p = -q := eq_neg_of_add_eq_zero_left h0
      simp [this]
    rcases hfact (p + q) hpq_ne with ⟨a, b, hab⟩
    have ha : a = 0 := by
      by_contra ha0
      have hp_dvd : p ∣ p ^ a * q ^ b :=
        dvd_mul_of_dvd_left (dvd_pow_self p ha0) _
      have hp_dvd_sum : p ∣ p + q := hab.dvd_iff_dvd_right.mpr hp_dvd
      have hp_dvd_q : p ∣ q := (dvd_add_right (dvd_refl p)).mp hp_dvd_sum
      rcases hp_dvd_q with ⟨c, hc⟩
      have hq_irr : Irreducible q := hq.irreducible
      rcases hq_irr.isUnit_or_isUnit hc with hup | huc
      · exact hp.not_unit hup
      · exact hpq ⟨huc.unit, by simp [hc]⟩
    have hb : b = 0 := by
      by_contra hb0
      have hq_dvd : q ∣ p ^ a * q ^ b :=
        dvd_mul_of_dvd_right (dvd_pow_self q hb0) _
      have hq_dvd_sum : q ∣ p + q := hab.dvd_iff_dvd_right.mpr hq_dvd
      have hq_dvd_p : q ∣ p := (dvd_add_left (dvd_refl q)).mp hq_dvd_sum
      rcases hq_dvd_p with ⟨c, hc⟩
      have hp_irr : Irreducible p := hp.irreducible
      rcases hp_irr.isUnit_or_isUnit hc with huq | huc
      · exact hq.not_unit huq
      · exact hpq (Associated.symm ⟨huc.unit, by simp [hc]⟩)
    subst ha
    subst hb
    simp only [pow_zero, mul_one] at hab
    rcases hab with ⟨u, hu⟩
    refine ⟨(u : R), (u : R), ?_⟩
    linear_combination hu
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · subst hI
    exact ⟨⟨0, by ext z; simp [Ideal.mem_span_singleton]⟩⟩
  · have hne : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hI
      exact le_antisymm (fun x hx => by simp [hall x hx]) bot_le
    rcases hne with ⟨x, hxI, hx0⟩
    rcases hfact x hx0 with ⟨ax, bx, ⟨ux, hux⟩⟩
    have hmem_ab : p ^ ax * q ^ bx ∈ I := by
      have : p ^ ax * q ^ bx = (ux : R) * x := by
        rw [← hux, mul_comm]
      rw [this]
      exact I.mul_mem_left _ hxI
    have hA : ∃ a : ℕ, ∃ b : ℕ, p ^ a * q ^ b ∈ I := ⟨ax, bx, hmem_ab⟩
    have hB : ∃ b : ℕ, ∃ a : ℕ, p ^ a * q ^ b ∈ I := ⟨bx, ax, hmem_ab⟩
    let a₀ := Nat.find hA
    let b₀ := Nat.find hB
    rcases Nat.find_spec hA with ⟨b₁, hb₁⟩
    rcases Nat.find_spec hB with ⟨a₁, ha₁⟩
    have ha_le : a₀ ≤ a₁ := Nat.find_min' hA ⟨b₀, ha₁⟩
    have hb_le : b₀ ≤ b₁ := Nat.find_min' hB ⟨a₀, hb₁⟩
    have hgen_mem : p ^ a₀ * q ^ b₀ ∈ I := by
      rcases (hcop.pow (m := a₁ - a₀) (n := b₁ - b₀)) with ⟨r, s, hrs⟩
      have heq : p ^ a₀ * q ^ b₀ = r * (p ^ a₁ * q ^ b₀) + s * (p ^ a₀ * q ^ b₁) := by
        have hpa : p ^ a₀ * p ^ (a₁ - a₀) = p ^ a₁ := by
          rw [← pow_add, Nat.add_sub_cancel' ha_le]
        have hqb : q ^ b₀ * q ^ (b₁ - b₀) = q ^ b₁ := by
          rw [← pow_add, Nat.add_sub_cancel' hb_le]
        calc
          p ^ a₀ * q ^ b₀ = (r * p ^ (a₁ - a₀) + s * q ^ (b₁ - b₀)) * (p ^ a₀ * q ^ b₀) := by
            rw [hrs, one_mul]
          _ = r * ((p ^ a₀ * p ^ (a₁ - a₀)) * q ^ b₀) + s * (p ^ a₀ * (q ^ b₀ * q ^ (b₁ - b₀))) := by
            ring
          _ = r * (p ^ a₁ * q ^ b₀) + s * (p ^ a₀ * q ^ b₁) := by
            rw [hpa, hqb]
      rw [heq]
      exact I.add_mem (I.mul_mem_left r ha₁) (I.mul_mem_left s hb₁)
    refine ⟨⟨p ^ a₀ * q ^ b₀, le_antisymm ?_ ?_⟩⟩
    · intro y hy
      by_cases hy0 : y = 0
      · subst hy0
        exact Submodule.zero_mem _
      · rcases hfact y hy0 with ⟨ay, by_, ⟨uy, huy⟩⟩
        have hmem_y : p ^ ay * q ^ by_ ∈ I := by
          have : p ^ ay * q ^ by_ = (uy : R) * y := by rw [← huy, mul_comm]
          rw [this]
          exact I.mul_mem_left _ hy
        have hay : a₀ ≤ ay := Nat.find_min' hA ⟨by_, hmem_y⟩
        have hby : b₀ ≤ by_ := Nat.find_min' hB ⟨ay, hmem_y⟩
        change y ∈ Ideal.span {p ^ a₀ * q ^ b₀}
        rw [Ideal.mem_span_singleton]
        refine ⟨(↑uy⁻¹ : R) * p ^ (ay - a₀) * q ^ (by_ - b₀), ?_⟩
        have hpa : p ^ a₀ * p ^ (ay - a₀) = p ^ ay := by
          rw [← pow_add, Nat.add_sub_cancel' hay]
        have hqb : q ^ b₀ * q ^ (by_ - b₀) = q ^ by_ := by
          rw [← pow_add, Nat.add_sub_cancel' hby]
        calc
          y = (↑uy⁻¹ : R) * (y * (uy : R)) := by
            rw [mul_left_comm, Units.inv_mul, mul_one]
          _ = (↑uy⁻¹ : R) * (p ^ ay * q ^ by_) := by rw [huy]
          _ = (↑uy⁻¹ : R) * ((p ^ a₀ * p ^ (ay - a₀)) * (q ^ b₀ * q ^ (by_ - b₀))) := by
            rw [hpa, hqb]
          _ = p ^ a₀ * q ^ b₀ * ((↑uy⁻¹ : R) * p ^ (ay - a₀) * q ^ (by_ - b₀)) := by ring
    · change Ideal.span {p ^ a₀ * q ^ b₀} ≤ I
      rw [Ideal.span_singleton_le_iff_mem]
      exact hgen_mem
