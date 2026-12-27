import Mathlib

open Nat

def f {m : ℕ} (n : Finset.Icc 1 m → ℤ) (x : Equiv.Perm (Finset.Icc 1 m)) : ℤ := ∑ i, x i * n i

private lemma sum_Icc_one_mul_two (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (j : ℤ)) * 2 = (m : ℤ) * ((m : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega]
      rw [Finset.sum_insert]
      · push_cast
        nlinarith [ih]
      · simp only [Finset.mem_Icc]
        omega

private lemma dvd_sum_Icc_one {m : ℕ} (hm : Odd m) :
    (m : ℤ) ∣ ∑ j ∈ Finset.Icc 1 m, (j : ℤ) := by
  rcases hm with ⟨k, hk⟩
  subst hk
  use (k : ℤ) + 1
  have h2 := sum_Icc_one_mul_two (2 * k + 1)
  push_cast at h2 ⊢
  linarith

private lemma card_Icc_one (m : ℕ) : (Finset.Icc 1 m).card = m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega]
      rw [Finset.card_insert_of_notMem]
      · simp [ih]
      · simp

private lemma fintype_card_Icc_one (m : ℕ) :
    Fintype.card (Finset.Icc 1 m) = m := by
  rw [Fintype.card_coe, card_Icc_one]

private lemma perm_apply_sum_eq {m : ℕ} (i j : Finset.Icc 1 m) :
    (∑ a : Equiv.Perm (Finset.Icc 1 m), ((a i : Finset.Icc 1 m) : ℤ)) =
      (∑ a : Equiv.Perm (Finset.Icc 1 m), ((a j : Finset.Icc 1 m) : ℤ)) := by
  classical
  let σ : Equiv.Perm (Finset.Icc 1 m) := Equiv.swap i j
  let e : Equiv.Perm (Finset.Icc 1 m) ≃ Equiv.Perm (Finset.Icc 1 m) :=
    { toFun := fun a => a * σ
      invFun := fun a => a * σ⁻¹
      left_inv := by intro a; simp [mul_assoc]
      right_inv := by intro a; simp [mul_assoc] }
  have hσ : σ j = i := by simp [σ]
  calc
    (∑ a : Equiv.Perm (Finset.Icc 1 m), ((a i : Finset.Icc 1 m) : ℤ))
        = ∑ a : Equiv.Perm (Finset.Icc 1 m), ((a (σ j) : Finset.Icc 1 m) : ℤ) := by rw [hσ]
    _ = ∑ a : Equiv.Perm (Finset.Icc 1 m), (((a * σ) j : Finset.Icc 1 m) : ℤ) := by
          simp
    _ = ∑ a : Equiv.Perm (Finset.Icc 1 m), (((e a) j : Finset.Icc 1 m) : ℤ) := rfl
    _ = ∑ a : Equiv.Perm (Finset.Icc 1 m), ((a j : Finset.Icc 1 m) : ℤ) := by
          exact Equiv.sum_comp e (fun b : Equiv.Perm (Finset.Icc 1 m) =>
            ((b j : Finset.Icc 1 m) : ℤ))

private lemma subtype_sum_Icc (m : ℕ) :
    (∑ j : Finset.Icc 1 m, ((j : Finset.Icc 1 m) : ℤ)) =
      (∑ j ∈ Finset.Icc 1 m, (j : ℤ)) := by
  rw [Finset.univ_eq_attach]
  simpa using (Finset.sum_attach (s := Finset.Icc 1 m) (f := fun x : ℕ => (x : ℤ)))

private lemma sum_perm_apply {m : ℕ} (hm : 0 < m) (i : Finset.Icc 1 m) :
    (∑ a : Equiv.Perm (Finset.Icc 1 m), ((a i : Finset.Icc 1 m) : ℤ)) =
      ((m - 1)! : ℤ) * ∑ j : Finset.Icc 1 m, ((j : Finset.Icc 1 m) : ℤ) := by
  classical
  let α : Type := Finset.Icc 1 m
  let T : α → ℤ := fun j => ∑ a : Equiv.Perm α, ((a j : α) : ℤ)
  let S : ℤ := ∑ j : α, ((j : α) : ℤ)
  have hconst : ∀ j : α, T j = T i := by
    intro j
    exact perm_apply_sum_eq j i
  have hcardα : Fintype.card α = m := by
    simpa [α] using fintype_card_Icc_one m
  have hsumT : (∑ j : α, T j) = (m : ℤ) * T i := by
    trans ∑ j : α, T i
    · exact Finset.sum_congr rfl (by intro j _; exact hconst j)
    · have : (∑ j : α, T i) = (Fintype.card α : ℤ) * T i := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [this, hcardα]
  have hsumT' : (∑ j : α, T j) =
      ((Fintype.card (Equiv.Perm α) : ℤ) * S) := by
    dsimp [T, S]
    rw [Finset.sum_comm]
    calc
      (∑ a : Equiv.Perm α, ∑ j : α, ((a j : α) : ℤ))
          = ∑ a : Equiv.Perm α, ∑ j : α, ((j : α) : ℤ) := by
            refine Finset.sum_congr rfl ?_
            intro a _
            exact Equiv.sum_comp a (fun j : α => ((j : α) : ℤ))
      _ = (Fintype.card (Equiv.Perm α) : ℤ) * ∑ j : α, ((j : α) : ℤ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have heq : (m : ℤ) * T i = ((m ! : ℕ) : ℤ) * S := by
    rw [← hsumT, hsumT']
    have hcardperm : Fintype.card (Equiv.Perm α) = m ! := by
      rw [Fintype.card_perm, hcardα]
    rw [hcardperm]
  have hfac : ((m ! : ℕ) : ℤ) = (m : ℤ) * ((m - 1)! : ℤ) := by
    have hm1 : m - 1 + 1 = m := by omega
    calc
      ((m ! : ℕ) : ℤ) = (((m - 1 + 1)! : ℕ) : ℤ) := by rw [hm1]
      _ = (((m - 1 + 1) * (m - 1)! : ℕ) : ℤ) := by rw [Nat.factorial_succ]
      _ = (m : ℤ) * ((m - 1)! : ℤ) := by rw [hm1]; push_cast; ring
  have hmz : (m : ℤ) ≠ 0 := by omega
  have hT : T i = ((m - 1)! : ℤ) * S := by
    apply mul_left_cancel₀ hmz
    rw [heq, hfac]
    ring
  exact hT

private lemma dvd_sum_f {m : ℕ} (hm : Odd m) (n : Finset.Icc 1 m → ℤ) :
    (m ! : ℤ) ∣ ∑ a : Equiv.Perm (Finset.Icc 1 m), f n a := by
  classical
  have hmpos : 0 < m := by
    rcases hm with ⟨k, hk⟩
    omega
  let α : Type := Finset.Icc 1 m
  let S : ℤ := ∑ j : α, ((j : α) : ℤ)
  have hS_int : S = ∑ j ∈ Finset.Icc 1 m, (j : ℤ) := by
    dsimp [S]
    simpa [α] using subtype_sum_Icc m
  have hS_dvd : (m : ℤ) ∣ S := by
    rw [hS_int]; exact dvd_sum_Icc_one hm
  rcases hS_dvd with ⟨q, hq⟩
  have hsum : (∑ a : Equiv.Perm α, f n a) =
      ((m - 1)! : ℤ) * S * (∑ i : α, n i) := by
    dsimp [f]
    rw [Finset.sum_comm]
    trans ∑ i : α, (∑ a : Equiv.Perm α, ((a i : α) : ℤ)) * n i
    · refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.sum_mul]
    · trans ∑ i : α, ((((m - 1)! : ℤ) * S) * n i)
      · refine Finset.sum_congr rfl ?_
        intro i _
        rw [sum_perm_apply hmpos i]
      · rw [← Finset.mul_sum]
  have hfacNat : m ! = m * (m - 1)! := by
    have hm1 : m - 1 + 1 = m := by omega
    calc
      m ! = (m - 1 + 1)! := by rw [hm1]
      _ = (m - 1 + 1) * (m - 1)! := by rw [Nat.factorial_succ]
      _ = m * (m - 1)! := by rw [hm1]
  have hfac : ((m ! : ℕ) : ℤ) = (m : ℤ) * ((m - 1)! : ℤ) := by
    rw [hfacNat]; push_cast; ring
  refine ⟨q * ∑ i : α, n i, ?_⟩
  rw [hsum, hq, hfac]
  ring

private lemma sum_range_mul_two (M : ℕ) :
    (∑ r ∈ Finset.range M, (r : ℤ)) * 2 = (M : ℤ) * ((M : ℤ) - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith

/--
Let $n_1, n_2, \dots , n_m$ be integers where $m>1$ is odd. Let $x = (x_1, \dots , x_m)$ denote a permutation of the integers $1, 2, \cdots , m$. Let $f(x) = x_1n_1 + x_2n_2 + ... + x_mn_m$. Show that for some distinct permutations $a$, $b$ the difference $f(a) - f(b)$ is a multiple of $m!$.
-/
theorem imo_2001_p4 (m : ℕ) (h_m_pos: m > 1) (h_m_odd: Odd m) (n : Finset.Icc 1 m → ℤ):
    ∃ a b : Equiv.Perm (Finset.Icc 1 m), a ≠ b ∧ ↑(m !) ∣ (f n a - f n b) := by
  classical
  by_contra hno
  push_neg at hno
  let M : ℕ := Nat.factorial m
  have hM_pos : 0 < M := Nat.factorial_pos m
  have hM_pos_int : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
  have h2_dvd_M : 2 ∣ M := Nat.dvd_factorial (by omega) (by omega)
  let g : Equiv.Perm (Finset.Icc 1 m) → Fin M := fun a =>
    ⟨(f n a % (M : ℤ)).toNat, by
      have h1 : 0 ≤ f n a % (M : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : f n a % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM_pos_int
      omega⟩
  have hg_val : ∀ a, ((g a).val : ℤ) = f n a % (M : ℤ) := by
    intro a
    have h1 : 0 ≤ f n a % (M : ℤ) := Int.emod_nonneg _ (by omega)
    exact Int.toNat_of_nonneg h1
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hmod : f n a % (M : ℤ) = f n b % (M : ℤ) := by
      rw [← hg_val a, ← hg_val b, hab]
    have hdvd : (M : ℤ) ∣ f n a - f n b := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    exact hno a b hne hdvd
  have hcard_eq : Fintype.card (Equiv.Perm (Finset.Icc 1 m)) = Fintype.card (Fin M) := by
    rw [Fintype.card_perm, fintype_card_Icc_one, Fintype.card_fin]
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩
  let e : Equiv.Perm (Finset.Icc 1 m) ≃ Fin M := Equiv.ofBijective g hg_bij
  have hsum_g : (∑ a : Equiv.Perm (Finset.Icc 1 m), ((g a).val : ℤ)) =
      ∑ r ∈ Finset.range M, (r : ℤ) := by
    have h1 : (∑ a : Equiv.Perm (Finset.Icc 1 m), ((e a).val : ℤ)) =
        ∑ x : Fin M, (x.val : ℤ) := Equiv.sum_comp e (fun x : Fin M => (x.val : ℤ))
    have h2 : (∑ x : Fin M, (x.val : ℤ)) = ∑ r ∈ Finset.range M, (r : ℤ) :=
      Fin.sum_univ_eq_sum_range (fun r : ℕ => (r : ℤ)) M
    simpa [e] using h1.trans h2
  have hdvd_diff : (M : ℤ) ∣
      (∑ a : Equiv.Perm (Finset.Icc 1 m), f n a) -
      (∑ a : Equiv.Perm (Finset.Icc 1 m), ((g a).val : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro a _
    rw [hg_val a]
    refine ⟨f n a / (M : ℤ), ?_⟩
    have hdm := Int.mul_ediv_add_emod (f n a) (M : ℤ)
    linarith
  have hdvd_sum : (M : ℤ) ∣ ∑ a : Equiv.Perm (Finset.Icc 1 m), f n a :=
    dvd_sum_f h_m_odd n
  have hdvd_range : (M : ℤ) ∣ ∑ r ∈ Finset.range M, (r : ℤ) := by
    rw [← hsum_g]
    have h := dvd_sub hdvd_sum hdvd_diff
    simpa using h
  rcases hdvd_range with ⟨q, hq⟩
  have hsr := sum_range_mul_two M
  rw [hq] at hsr
  have hcancel : 2 * q = (M : ℤ) - 1 := by
    have : (M : ℤ) * (2 * q) = (M : ℤ) * ((M : ℤ) - 1) := by linarith
    exact mul_left_cancel₀ (by omega : (M : ℤ) ≠ 0) this
  rcases h2_dvd_M with ⟨t, ht⟩
  have ht_int : (M : ℤ) = 2 * (t : ℤ) := by exact_mod_cast ht
  omega
