import Mathlib

open Polynomial

/-- Prove that $\frac{x^{p}-1}{x-1}$ is irreducible in $\mathbb{Z}[x].$ -/
theorem irreducible_X_pow_p_sub_one_div_X_sub_one (p : ℕ) [hp : Fact (Nat.Prime p)] :
    Irreducible (((Polynomial.X : ℤ[X]) ^ p - 1) /ₘ (Polynomial.X - 1)) := by
  have hq : (Polynomial.X - 1 : ℤ[X]).Monic := by
    simpa using (Polynomial.monic_X_sub_C (1 : ℤ))
  rw [← Polynomial.cyclotomic_prime_mul_X_sub_one ℤ p]
  rw [mul_comm (Polynomial.cyclotomic p ℤ) (Polynomial.X - 1)]
  rw [Polynomial.mul_divByMonic_cancel_left _ hq]
  exact cyclotomic.irreducible (Nat.Prime.pos hp.out)
