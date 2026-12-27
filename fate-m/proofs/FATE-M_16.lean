import Mathlib

/--
Suppose $R$ is an integral domain, show that for two element $r_1,r_2\in R$, the principal ideals $r_1R=r_2R$ iff there exists $u\in R^\times$ s.t. $r_1=ur_2$.
-/
theorem Ideal.span_eq_iff_associated {R : Type*} [CommRing R] [IsDomain R] (r₁ r₂ : R) :
    Ideal.span {r₁} = Ideal.span {r₂} ↔ ∃ u : R, IsUnit u ∧ r₁ = u * r₂ := by
  constructor
  · intro h
    have h₁ : r₁ ∈ Ideal.span ({r₂} : Set R) := by
      rw [← h]
      exact Ideal.subset_span (Set.mem_singleton r₁)
    have h₂ : r₂ ∈ Ideal.span ({r₁} : Set R) := by
      rw [h]
      exact Ideal.subset_span (Set.mem_singleton r₂)
    rw [Ideal.mem_span_singleton] at h₁ h₂
    rcases h₁ with ⟨a, ha⟩
    rcases h₂ with ⟨b, hb⟩
    by_cases hr₁ : r₁ = 0
    · have hr₂ : r₂ = 0 := by
        rw [hb, hr₁, zero_mul]
      refine ⟨1, isUnit_one, ?_⟩
      rw [hr₁, hr₂, mul_zero]
    · have hr₂ : r₂ ≠ 0 := by
        intro hz
        apply hr₁
        rw [ha, hz, zero_mul]
      have hab : a * b = 1 := by
        have e : r₂ * (a * b) = r₂ * 1 := by
          calc r₂ * (a * b) = (r₂ * a) * b := (mul_assoc r₂ a b).symm
            _ = r₁ * b := by rw [← ha]
            _ = r₂ := hb.symm
            _ = r₂ * 1 := by rw [mul_one]
        exact mul_left_cancel₀ hr₂ e
      have hunit : IsUnit a :=
        ⟨⟨a, b, hab, by rw [mul_comm b a, hab]⟩, rfl⟩
      refine ⟨a, hunit, ?_⟩
      rw [ha, mul_comm]
  · rintro ⟨u, hu, rfl⟩
    rcases hu with ⟨v, rfl⟩
    ext x
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨(v : R) * c, ?_⟩
      ac_rfl
    · rintro ⟨c, rfl⟩
      refine ⟨((v⁻¹ : Rˣ) : R) * c, ?_⟩
      have hv : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := by simp
      calc r₂ * c = ((v : R) * ((v⁻¹ : Rˣ) : R)) * (r₂ * c) := by
            rw [hv, one_mul]
        _ = ((v : R) * r₂) * (((v⁻¹ : Rˣ) : R) * c) := by ac_rfl
