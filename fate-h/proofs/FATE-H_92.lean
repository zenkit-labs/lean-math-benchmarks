import Mathlib

/--
Let \( R \) be a Dedekind domain. Show the following:

If \( P_1, \dots, P_n \in \operatorname{Spec}(R) \) are pairwise distinct, non-zero prime ideals
and \( e_1, \dots, e_n \) are non-negative integers, there exists \( a \in R \setminus \{0\} \) such that
\[
(a) = P_1^{e_1} \cdots P_n^{e_n} \cdot J,
\]
with \( J \subseteq R \) an ideal in whose factorization none of the \( P_i \) appear.
-/
theorem exists_factor_principal_ideal (R : Type) [CommRing R] [IsDedekindDomain R]
    (n : ℕ) (p : (Fin n) → PrimeSpectrum R) (h_nonzero : ∀ i, (p i).asIdeal ≠ ⊥)
    (h_inj : Function.Injective p) (e : (Fin n) → ℕ) :
    ∃ (a : R) (J : Ideal R), a ≠ 0 ∧ Ideal.span {a} = J * ∏ (i : Fin n), (p i).1 ^ (e i) ∧
    (∀ (i : Fin n), ¬ ∃ (K : Ideal R), J = K * (p i).1) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, ⊤, one_ne_zero, by simp, fun i => Fin.elim0 i⟩
  · have hmax : ∀ i, ((p i).asIdeal).IsMaximal :=
      fun i => (p i).isPrime.isMaximal (h_nonzero i)
    have hcop : Pairwise (fun i j => IsCoprime (p i).asIdeal (p j).asIdeal) := by
      intro i j hij
      rw [Ideal.isCoprime_iff_sup_eq]
      have hne : (p i).asIdeal ≠ (p j).asIdeal := fun h => hij (h_inj (PrimeSpectrum.ext h))
      by_contra htop
      have h1 : (p i).asIdeal = (p i).asIdeal ⊔ (p j).asIdeal :=
        (hmax i).eq_of_le htop le_sup_left
      have h2 : (p j).asIdeal ≤ (p i).asIdeal := h1.symm ▸ le_sup_right
      exact hne ((hmax j).eq_of_le (hmax i).ne_top h2).symm
    have hex : ∀ i, ∃ x : R, x ∈ (p i).asIdeal ^ (e i) ∧ x ∉ (p i).asIdeal ^ (e i + 1) := by
      intro i
      haveI : (p i).asIdeal.IsPrime := (p i).isPrime
      have hlt : (p i).asIdeal ^ (e i + 1) < (p i).asIdeal ^ (e i) :=
        Ideal.pow_succ_lt_pow (h_nonzero i) (e i)
      exact SetLike.exists_of_lt hlt
    choose x hx_mem hx_not using hex
    have hcop_pow : Pairwise (fun i j => IsCoprime ((p i).asIdeal ^ (e i + 1)) ((p j).asIdeal ^ (e j + 1))) :=
      fun i j hij => (hcop hij).pow
    obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal hcop_pow x
    have ha_mem : ∀ i, a ∈ (p i).asIdeal ^ (e i) := by
      intro i
      have hsub : a - x i ∈ (p i).asIdeal ^ (e i) :=
        Ideal.pow_le_pow_right (Nat.le_succ _) (ha i)
      have hadd := Ideal.add_mem _ hsub (hx_mem i)
      simpa using hadd
    have ha_not : ∀ i, a ∉ (p i).asIdeal ^ (e i + 1) := by
      intro i hmem
      have hsub := Ideal.sub_mem _ hmem (ha i)
      exact hx_not i (by simpa using hsub)
    have ha0 : a ≠ 0 := by
      intro h0
      have hmem : a ∈ (p ⟨0, Nat.pos_of_ne_zero hn⟩).asIdeal ^ (e ⟨0, Nat.pos_of_ne_zero hn⟩ + 1) := by
        rw [h0]; exact Submodule.zero_mem _
      exact ha_not ⟨0, Nat.pos_of_ne_zero hn⟩ hmem
    have hcop_e : Pairwise (Function.onFun IsCoprime fun i => (p i).asIdeal ^ (e i)) :=
      fun i j hij => (hcop hij).pow
    have hdvd : (∏ i : Fin n, (p i).asIdeal ^ (e i)) ∣ Ideal.span {a} := by
      refine Fintype.prod_dvd_of_coprime hcop_e fun i => ?_
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact ha_mem i
    rcases hdvd with ⟨J, hJ⟩
    refine ⟨a, J, ha0, by rw [hJ, mul_comm], ?_⟩
    intro i ⟨K, hK⟩
    have hle : Ideal.span {a} ≤ (p i).asIdeal ^ (e i + 1) := by
      rw [← Ideal.dvd_iff_le]
      refine ⟨K * ∏ j ∈ Finset.univ.erase i, (p j).1 ^ (e j), ?_⟩
      have hprod : ∏ j : Fin n, (p j).1 ^ (e j) =
          (p i).1 ^ (e i) * ∏ j ∈ Finset.univ.erase i, (p j).1 ^ (e j) :=
        (Finset.mul_prod_erase Finset.univ (fun j => (p j).1 ^ (e j)) (Finset.mem_univ i)).symm
      change Ideal.span {a} = (p i).1 ^ (e i + 1) * (K * ∏ j ∈ Finset.univ.erase i, (p j).1 ^ (e j))
      rw [hJ, hK]
      change (∏ j : Fin n, (p j).1 ^ (e j)) * (K * (p i).1) = _
      rw [hprod, pow_succ]
      ring
    exact ha_not i ((Ideal.span_singleton_le_iff_mem _).mp hle)
