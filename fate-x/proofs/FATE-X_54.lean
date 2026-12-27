import Mathlib

/--
Let \( A \) be a $\mathbb{Q}$-algebra.
Suppose that \( x \in A \) and \( D \in \operatorname{Der}(A) \) are such that \( Dx = 1 \) and \( \bigcap_{n=1}^{\infty} x^n A = (0) \).
Show that \( x \) is a non-zero-divisor of \( A \).
-/
theorem not_zero_divisor_of_hausdorff_of_der_eq_one (A : Type) [CommRing A] [Algebra ℚ A]
    (x : A) (D : Derivation ℤ A A) (h_dx : D x = 1) (h_hausdorff : IsHausdorff (Ideal.span {x}) A) :
    x ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff]
  intro y hy
  have hdiv : ∀ n : ℕ, ∃ z : A, y = x ^ n * z := by
    intro n
    induction n with
    | zero => exact ⟨y, by simp⟩
    | succ n ih =>
      rcases ih with ⟨z, rfl⟩
      have h0 : x ^ (n + 1) * z = 0 := by
        calc
          x ^ (n + 1) * z = (x ^ n * z) * x := by ring
          _ = 0 := hy
      have hd : D (x ^ (n + 1) * z) = 0 := by rw [h0, map_zero]
      rw [Derivation.leibniz, Derivation.leibniz_pow, h_dx] at hd
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one] at hd
      have h1 : ((n + 1 : ℕ) : A) * (x ^ n * z) = x ^ (n + 1) * (-D z) := by
        linear_combination hd
      refine ⟨algebraMap ℚ A ((n + 1 : ℚ)⁻¹) * (-D z), ?_⟩
      have hinv : algebraMap ℚ A ((n + 1 : ℚ)⁻¹) * ((n + 1 : ℕ) : A) = 1 := by
        calc
          algebraMap ℚ A ((n + 1 : ℚ)⁻¹) * ((n + 1 : ℕ) : A)
              = algebraMap ℚ A ((n + 1 : ℚ)⁻¹) * algebraMap ℚ A ((n + 1 : ℕ) : ℚ) := by
                simp
          _ = algebraMap ℚ A (((n + 1 : ℚ)⁻¹) * ((n + 1 : ℕ) : ℚ)) := by
                rw [← map_mul]
          _ = algebraMap ℚ A 1 := by
                congr 1
                push_cast
                exact inv_mul_cancel₀ (by positivity)
          _ = 1 := map_one _
      calc
        x ^ n * z = (algebraMap ℚ A ((n + 1 : ℚ)⁻¹) * ((n + 1 : ℕ) : A)) * (x ^ n * z) := by
          rw [hinv, one_mul]
        _ = algebraMap ℚ A ((n + 1 : ℚ)⁻¹) * (((n + 1 : ℕ) : A) * (x ^ n * z)) := by ring
        _ = algebraMap ℚ A ((n + 1 : ℚ)⁻¹) * (x ^ (n + 1) * (-D z)) := by rw [h1]
        _ = x ^ (n + 1) * (algebraMap ℚ A ((n + 1 : ℚ)⁻¹) * (-D z)) := by ring
  have hmem : y ∈ (⨅ n : ℕ, (Ideal.span {x}) ^ n • (⊤ : Submodule A A)) := by
    rw [Submodule.mem_iInf]
    intro n
    rcases hdiv n with ⟨z, rfl⟩
    have hx : x ^ n ∈ (Ideal.span {x}) ^ n := by
      rw [Ideal.span_singleton_pow]
      exact Ideal.subset_span rfl
    simpa [smul_eq_mul] using Submodule.smul_mem_smul hx (Submodule.mem_top : z ∈ (⊤ : Submodule A A))
  rw [h_hausdorff.iInf_pow_smul] at hmem
  simpa using hmem
