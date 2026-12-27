import Mathlib

/--
Addictive group of $\mathbb{Q}$ is not cyclic.
-/
theorem Rat.not_isAddCyclic : ¬ (IsAddCyclic ℚ) := by
  intro h
  rcases h.exists_zsmul_surjective with ⟨g, hg⟩
  rcases hg (g / 2) with ⟨n, hn⟩
  have hn' : (n : ℚ) * g = g / 2 := by
    simpa [zsmul_eq_mul] using hn
  have hg0 : g = 0 := by
    by_contra hgne
    have hzero : ((2 * (n : ℚ) - 1) * g) = 0 := by
      nlinarith
    have hcoef : (2 * (n : ℚ) - 1) = 0 := (mul_eq_zero.mp hzero).resolve_right hgne
    have hcoefZ : 2 * n - 1 = 0 := by
      exact_mod_cast hcoef
    omega
  rcases hg 1 with ⟨m, hm⟩
  change m • g = 1 at hm
  rw [zsmul_eq_mul, hg0] at hm
  simp at hm
