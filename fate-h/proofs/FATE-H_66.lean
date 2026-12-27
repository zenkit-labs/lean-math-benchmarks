import Mathlib

open Polynomial

private lemma two_mul_lt_two_pow {n : ℕ} (hn : n ≥ 3) : 2 * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    rw [pow_succ]
    omega

/--Prove that, if $n \geq 3$, then $x^{2^n}+x+1$ is \emph{reducible} in $\mathbb{F}_2$.-/
theorem not_irreducible_X_pow_two_pow_add_X_add_C_one {n : ℕ} (hn : n ≥ 3) :
    ¬ Irreducible (X ^ 2 ^ n + X + C 1 : (ZMod 2)[X]) := by
  intro hIrr
  set P : (ZMod 2)[X] := X ^ 2 ^ n + X + C 1
  have hP_ne : P ≠ 0 := hIrr.ne_zero
  have h2n_gt1 : 1 < 2 ^ n := by
    have h : 2 ^ 0 < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact h
  have hP_deg : P.natDegree = 2 ^ n := by
    have hX1_deg : (X + C 1 : (ZMod 2)[X]).natDegree ≤ 1 := by
      calc
        (X + C 1 : (ZMod 2)[X]).natDegree
            ≤ max (X : (ZMod 2)[X]).natDegree (C (1 : ZMod 2)).natDegree := natDegree_add_le _ _
        _ ≤ 1 := by simp
    have hlt : (X + C 1 : (ZMod 2)[X]).natDegree < (X ^ 2 ^ n : (ZMod 2)[X]).natDegree := by
      rw [natDegree_X_pow]
      omega
    have hP_eq : P = X ^ 2 ^ n + (X + C 1) := by ring
    rw [hP_eq, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  haveI : Fact (Irreducible P) := ⟨hIrr⟩
  let K := AdjoinRoot P
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have h2_zero : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hadd_self : ∀ x : K, x + x = 0 := by
    intro x
    calc
      x + x = (2 : K) * x := by ring
      _ = 0 := by rw [h2_zero, zero_mul]
  let α : K := AdjoinRoot.root P
  have hα_root : α ^ 2 ^ n + α + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root P
    simpa [P, α] using h
  have hα_pow : α ^ 2 ^ n = α + 1 := by
    have := hadd_self (α + 1)
    linear_combination hα_root - this
  have hα_fix : α ^ (2 ^ (2 * n)) = α := by
    have hpow : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by
      rw [two_mul, pow_add]
    rw [hpow, pow_mul, hα_pow, add_pow_char_pow, one_pow, hα_pow]
    have h11 : (1 : K) + 1 = 0 := hadd_self 1
    linear_combination h11
  have hK_fix : ∀ y : K, y ^ (2 ^ (2 * n)) = y := by
    intro y
    induction y using AdjoinRoot.induction_on with
    | ih f =>
      rw [← AdjoinRoot.aeval_eq]
      induction f using Polynomial.induction_on' with
      | h_add f g ihf ihg =>
        rw [map_add, add_pow_char_pow, ihf, ihg]
      | h_monomial k c =>
        rw [aeval_monomial, mul_pow]
        have hc : c ^ (2 ^ (2 * n)) = c := by
          fin_cases c
          · exact zero_pow (by positivity)
          · exact one_pow _
        have hcK : (algebraMap (ZMod 2) K c) ^ (2 ^ (2 * n)) = algebraMap (ZMod 2) K c := by
          rw [← map_pow, hc]
        have hαk : (α ^ k) ^ (2 ^ (2 * n)) = α ^ k := by
          rw [← pow_mul, mul_comm, pow_mul, hα_fix]
        change (algebraMap (ZMod 2) K c) ^ (2 ^ (2 * n)) * (α ^ k) ^ (2 ^ (2 * n)) =
          algebraMap (ZMod 2) K c * α ^ k
        rw [hcK, hαk]
  let e : K ≃ (Fin P.natDegree → ZMod 2) :=
    (AdjoinRoot.powerBasis hP_ne).basis.equivFun.toEquiv
  letI : Fintype K := Fintype.ofEquiv (Fin P.natDegree → ZMod 2) e.symm
  have hcardK : Fintype.card K = 2 ^ (2 ^ n) := by
    rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin, hP_deg]
  let Q : K[X] := X ^ (2 ^ (2 * n)) - X
  have h22n_gt1 : 1 < 2 ^ (2 * n) := by
    have h : 2 ^ 0 < 2 ^ (2 * n) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact h
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : K[X] => p.coeff (2 ^ (2 * n))) h0
    simp only [Q, coeff_sub, coeff_X_pow_self, coeff_X, coeff_zero] at hcoeff
    rw [if_neg (by omega : 1 ≠ 2 ^ (2 * n)), sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hQ_deg : Q.natDegree ≤ 2 ^ (2 * n) := by
    calc
      Q.natDegree ≤ max (X ^ (2 ^ (2 * n)) : K[X]).natDegree (X : K[X]).natDegree :=
        natDegree_sub_le _ _
      _ ≤ 2 ^ (2 * n) := by
        rw [natDegree_X_pow, natDegree_X]
        omega
  have hsub : (Finset.univ : Finset K) ⊆ Q.roots.toFinset := by
    intro y _
    rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot.def]
    simp [Q, hK_fix y]
  have hle : Fintype.card K ≤ 2 ^ (2 * n) := by
    calc
      Fintype.card K = (Finset.univ : Finset K).card := rfl
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := card_roots' Q
      _ ≤ 2 ^ (2 * n) := hQ_deg
  rw [hcardK] at hle
  have hle' : 2 ^ n ≤ 2 * n := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
  have hlt : 2 * n < 2 ^ n := two_mul_lt_two_pow hn
  omega
