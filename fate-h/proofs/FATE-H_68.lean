import Mathlib

open Ideal
/-
Let $A$ be a Noetherian ring and let $x \in A$ be an element which is
neither a unit nor a zero-divisor. Prove that the ideals $xA$ and $x^nA$
for $n = 1, 2, \dots$ have the same prime divisors:
\[
\operatorname{Ass}_A(A/xA) = \operatorname{Ass}_A(A/x^nA).
\]
-/
theorem associatedPrimes_quot_span_eq_quot_span_pow {A : Type} [CommRing A] [IsNoetherianRing A]
    (x : A) (hx : x ∈ nonZeroDivisors A) (hx' : ¬ IsUnit x) (n : ℕ) (h : n ≥ 1) :
    associatedPrimes A (A ⧸ span {x}) = associatedPrimes A (A ⧸ span {x ^ n}) := by
  have exact_ass : ∀ {M N P : Type} [AddCommGroup M] [Module A M]
      [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
      (f : M →ₗ[A] N) (g : N →ₗ[A] P),
      Function.Injective f → LinearMap.ker g = LinearMap.range f →
      associatedPrimes A N ⊆ associatedPrimes A M ∪ associatedPrimes A P := by
    intro M N P _ _ _ _ _ _ f g hf hker I hI
    obtain ⟨hIprime, y, hIeq⟩ := hI
    by_cases hcase : ∃ a : A, a • y ≠ 0 ∧ a • y ∈ LinearMap.range f
    · left
      obtain ⟨a, hay_ne, m, hfm⟩ := hcase
      refine ⟨hIprime, m, ?_⟩
      ext r
      simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      constructor
      · intro hr
        have h1 : r • f m = 0 := by
          rw [hfm, smul_smul, mul_comm, ← smul_smul]
          have : r • y = 0 := by
            rw [hIeq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hr
            exact hr
          rw [this, smul_zero]
        rw [← map_smul, ← map_zero f] at h1
        exact hf h1
      · intro hr
        have h1 : (r * a) • y = 0 := by
          rw [mul_smul, ← hfm, ← map_smul, hr, map_zero]
        have hra : r * a ∈ I := by
          rw [hIeq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          exact h1
        rcases hIprime.mem_or_mem hra with hrI | haI
        · exact hrI
        · exfalso
          rw [hIeq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at haI
          exact hay_ne haI
    · right
      push_neg at hcase
      refine ⟨hIprime, g y, ?_⟩
      ext r
      simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      constructor
      · intro hr
        rw [hIeq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hr
        rw [← map_smul, hr, map_zero]
      · intro hr
        rw [← map_smul] at hr
        have hmem : r • y ∈ LinearMap.range f := by
          rw [← hker, LinearMap.mem_ker]
          exact hr
        have hry0 : r • y = 0 := by
          by_contra hne
          exact hcase r hne hmem
        rw [hIeq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact hry0
  have pow_nzd : ∀ k : ℕ, x ^ k ∈ nonZeroDivisors A := fun k => pow_mem hx k
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [pow_one]
    | succ m =>
      have hk : m + 1 ≥ 1 := by omega
      have ih' := ih hk
      have hle : span ({x ^ (m + 2)} : Set A) ≤ span ({x ^ (m + 1)} : Set A) := by
        rw [Ideal.span_singleton_le_span_singleton]
        exact ⟨x, by rw [pow_succ]⟩
      let f_raw : A →ₗ[A] A ⧸ span ({x ^ (m + 2)} : Set A) :=
        (Submodule.mkQ (span ({x ^ (m + 2)} : Set A))).comp (LinearMap.mulLeft A (x ^ (m + 1)))
      have hf_ker : span ({x} : Set A) ≤ LinearMap.ker f_raw := by
        rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
        change Submodule.Quotient.mk (x ^ (m + 1) * x) = (0 : A ⧸ span ({x ^ (m + 2)} : Set A))
        rw [← pow_succ, Submodule.Quotient.mk_eq_zero]
        exact Ideal.subset_span rfl
      let f : (A ⧸ span ({x} : Set A)) →ₗ[A] (A ⧸ span ({x ^ (m + 2)} : Set A)) :=
        Submodule.liftQ (span ({x} : Set A)) f_raw hf_ker
      let g : (A ⧸ span ({x ^ (m + 2)} : Set A)) →ₗ[A] (A ⧸ span ({x ^ (m + 1)} : Set A)) :=
        Submodule.liftQ (span ({x ^ (m + 2)} : Set A))
          (Submodule.mkQ (span ({x ^ (m + 1)} : Set A)))
          (fun a ha => by
            rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact hle ha)
      have hf_inj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [LinearMap.mem_ker] at hq
        change Submodule.Quotient.mk (x ^ (m + 1) * a) = (0 : A ⧸ span ({x ^ (m + 2)} : Set A)) at hq
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hq
        obtain ⟨b, hb⟩ := hq
        have hmul : x ^ (m + 1) * (a - x * b) = 0 := by
          have : x ^ (m + 1) * a = x ^ (m + 1) * (x * b) := by
            calc x ^ (m + 1) * a = x ^ (m + 2) * b := hb
              _ = x ^ (m + 1) * (x * b) := by rw [pow_succ]; ring
          linear_combination this
        have hab : a - x * b = 0 := by
          have := (pow_nzd (m + 1)) (a - x * b) (by rw [mul_comm]; exact hmul)
          exact this
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        exact ⟨b, sub_eq_zero.mp hab⟩
      have hker : LinearMap.ker g = LinearMap.range f := by
        ext q
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [LinearMap.mem_ker, LinearMap.mem_range]
        change Submodule.Quotient.mk a = (0 : A ⧸ span ({x ^ (m + 1)} : Set A)) ↔ _
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨b, rfl⟩
          refine ⟨Submodule.Quotient.mk b, rfl⟩
        · rintro ⟨q', hq'⟩
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
          change Submodule.Quotient.mk (x ^ (m + 1) * b) =
            (Submodule.Quotient.mk a : A ⧸ span ({x ^ (m + 2)} : Set A)) at hq'
          rw [Submodule.Quotient.eq, Ideal.mem_span_singleton] at hq'
          obtain ⟨c, hc⟩ := hq'
          refine ⟨b - x * c, ?_⟩
          have : x ^ (m + 1) * b - a = x ^ (m + 1) * (x * c) := by
            calc x ^ (m + 1) * b - a = x ^ (m + 2) * c := hc
              _ = x ^ (m + 1) * (x * c) := by rw [pow_succ]; ring
          linear_combination -this
      apply Set.Subset.antisymm
      · exact associatedPrimes.subset_of_injective f hf_inj
      · intro I hI
        have := exact_ass f g hf_inj hker hI
        rcases this with h1 | h2
        · exact h1
        · exact ih'.symm ▸ h2
