import Mathlib

open Polynomial
/--Let $R=\mathbb{Z}+x\mathbb{Q}[x]\subset \mathbb{Q}[x]$be the set of polynomials in x with rational coefficients
whose constant term is an integer. Prove that $R$ is not a U.F.D.-/
theorem not_uniqueFactorizationMonoid_adjoin_int : ¬ UniqueFactorizationMonoid
    (Algebra.adjoin ℤ ({f | ∃ h : ℚ[X], f = X * h} : Set ℚ[X])) := by
  intro hUFD
  set R := Algebra.adjoin ℤ ({f | ∃ h : ℚ[X], f = X * h} : Set ℚ[X])
  have hcoeff0 : ∀ f ∈ R, ∃ n : ℤ, f.coeff 0 = (n : ℚ) := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem g hg =>
      rcases hg with ⟨h, rfl⟩
      exact ⟨0, by simp⟩
    | algebraMap n =>
      refine ⟨n, ?_⟩
      rw [eq_intCast]
      have hC : (n : ℚ[X]) = C (n : ℚ) := (map_intCast (C : ℚ →+* ℚ[X]) n).symm
      rw [hC, Polynomial.coeff_C_zero]
    | add x y _ _ hx hy =>
      rcases hx with ⟨m, hm⟩
      rcases hy with ⟨n, hn⟩
      exact ⟨m + n, by simp [hm, hn]⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨m, hm⟩
      rcases hy with ⟨n, hn⟩
      exact ⟨m * n, by simp [Polynomial.mul_coeff_zero, hm, hn]⟩
  have h2_nu : ¬ IsUnit (2 : R) := by
    intro hu
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
    have hval : (2 : ℚ[X]) * (u : ℚ[X]) = 1 := congrArg Subtype.val hu
    have hc : ((2 : ℚ[X]) * (u : ℚ[X])).coeff 0 = (1 : ℚ[X]).coeff 0 :=
      congrArg (fun p => p.coeff 0) hval
    obtain ⟨n, hn⟩ := hcoeff0 u.1 u.2
    have h2n : (2 : ℚ) * (n : ℚ) = 1 := by
      simpa [Polynomial.mul_coeff_zero, hn] using hc
    have h2nZ : (2 : ℤ) * n = 1 := by exact_mod_cast h2n
    omega
  let seq : ℕ → R := fun k =>
    ⟨X * C ((2 : ℚ)⁻¹ ^ k), Algebra.subset_adjoin ⟨C ((2 : ℚ)⁻¹ ^ k), rfl⟩⟩
  have hseq_ne : ∀ k, seq k ≠ 0 := by
    intro k h0
    have hc := congrArg (fun (p : R) => p.1.coeff 1) h0
    simp [seq] at hc
  have hseq_dvd : ∀ k, DvdNotUnit (seq (k + 1)) (seq k) := by
    intro k
    refine ⟨hseq_ne (k + 1), (2 : R), h2_nu, ?_⟩
    ext1
    change X * C ((2 : ℚ)⁻¹ ^ k) = X * C ((2 : ℚ)⁻¹ ^ (k + 1)) * 2
    have h2eq : (2 : ℚ[X]) = C (2 : ℚ) := (map_ofNat (C : ℚ →+* ℚ[X]) 2).symm
    rw [h2eq, mul_assoc, ← map_mul, pow_succ, mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), mul_one]
  have hwf : WellFounded (DvdNotUnit : R → R → Prop) := wellFounded_dvdNotUnit
  obtain ⟨y, ⟨k, rfl⟩, hmin⟩ := hwf.has_min (Set.range seq) (Set.range_nonempty seq)
  exact hmin (seq (k + 1)) ⟨k + 1, rfl⟩ (hseq_dvd k)
