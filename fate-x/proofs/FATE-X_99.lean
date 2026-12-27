import Mathlib

-- ==================== FX99_Mod1_LNDSlice.lean ====================

/-!
# FX99 Module 1: Locally Nilpotent Derivations, Exponential Automorphisms, and the Slice Theorem

Proves the pure-algebra Miracle Lemma for `fate-x::99`:
If `A` is a commutative `ℂ`-algebra equipped with `n` `ℂ`-linearly independent, pairwise commuting,
locally nilpotent `ℂ`-derivations `D : Fin n → Derivation ℂ A A` whose common kernel is `ℂ · 1`,
then `Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)`.
-/

namespace FX99Mod1

section LNDCore

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- A `ℂ`-derivation `D : Derivation ℂ A A` is locally nilpotent if every element is killed by some
iterate `D^[m]`. -/
def IsLND (D : Derivation ℂ A A) : Prop :=
  ∀ a : A, ∃ m : ℕ, (D^[m]) a = 0

lemma iterate_add_apply (D : Derivation ℂ A A) (a b : A) :
    ∀ k : ℕ, (D^[k]) (a + b) = (D^[k]) a + (D^[k]) b
  | 0 => rfl
  | k + 1 => by
    simp only [Function.iterate_succ_apply', map_add, iterate_add_apply D a b k]

lemma iterate_smul_apply (D : Derivation ℂ A A) (c : ℂ) (a : A) :
    ∀ k : ℕ, (D^[k]) (c • a) = c • (D^[k]) a
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_smul_apply D c a k, D.map_smul, Function.iterate_succ_apply']

lemma iterate_zero_apply (D : Derivation ℂ A A) :
    ∀ k : ℕ, (D^[k]) 0 = 0
  | 0 => rfl
  | k + 1 => by simp only [Function.iterate_succ_apply', iterate_zero_apply D k, map_zero]

lemma iterate_sum_apply {ι : Type*} (D : Derivation ℂ A A) (s : Finset ι) (f : ι → A) (k : ℕ) :
    (D^[k]) (∑ i ∈ s, f i) = ∑ i ∈ s, (D^[k]) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterate_zero_apply]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, iterate_add_apply, ih, Finset.sum_insert hx]

lemma deriv_sum_apply {ι : Type*} {B : Type*} [CommRing B] [Algebra ℂ B]
    (s : Finset ι) (f : ι → Derivation ℂ B B) (a : B) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply, ih]

lemma iterate_eq_zero_of_le {D : Derivation ℂ A A} {a : A} {m n : ℕ}
    (hm : (D^[m]) a = 0) (hmn : m ≤ n) : (D^[n]) a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, Function.iterate_add_apply, hm, iterate_zero_apply]

lemma iterate_leibniz (D : Derivation ℂ A A) (a b : A) :
    ∀ k : ℕ, (D^[k]) (a * b) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) • ((D^[j]) a * (D^[k - j]) b)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_leibniz D a b k, map_sum]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        D ((Nat.choose k j : ℂ) • ((D^[j]) a * (D^[k - j]) b)) =
        (Nat.choose k j : ℂ) • ((D^[j + 1]) a * (D^[k - j]) b) +
        (Nat.choose k j : ℂ) • ((D^[j]) a * (D^[k - j + 1]) b) := by
      intro j _
      rw [D.map_smul, D.leibniz, smul_add, Function.iterate_succ_apply', Function.iterate_succ_apply',
        smul_eq_mul, smul_eq_mul, add_comm]
      congr 2; rw [mul_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsum1 : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) • ((D^[j + 1]) a * (D^[k - j]) b) =
        ∑ j ∈ Finset.range (k + 2),
          (if j = 0 then (0 : ℂ) else (Nat.choose k (j - 1) : ℂ)) • ((D^[j]) a * (D^[k + 1 - j]) b) := by
      symm
      rw [Finset.sum_range_succ', if_pos rfl, zero_smul, add_zero]
      apply Finset.sum_congr rfl; intro j _
      rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub]
    have hsum2 : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) • ((D^[j]) a * (D^[k - j + 1]) b) =
        ∑ j ∈ Finset.range (k + 2),
          (if j = k + 1 then (0 : ℂ) else (Nat.choose k j : ℂ)) • ((D^[j]) a * (D^[k + 1 - j]) b) := by
      symm
      rw [Finset.sum_range_succ, if_pos rfl, zero_smul, add_zero]
      apply Finset.sum_congr rfl; intro j hj
      have hj_lt : j < k + 1 := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
      have hsub : k + 1 - j = k - j + 1 := by omega
      rw [hsub]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← add_smul]
    congr 1
    by_cases hj0 : j = 0
    · subst hj0; simp
    · by_cases hjk : j = k + 1
      · subst hjk; simp
      · rw [if_neg hj0, if_neg hjk]
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]

lemma iterate_mul_of_ker {D : Derivation ℂ A A} {b : A} (hb : D b = 0) (a : A) :
    ∀ k : ℕ, (D^[k]) (b * a) = b * (D^[k]) a
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_mul_of_ker hb a k, D.leibniz, hb,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero, Function.iterate_succ_apply']

lemma iterate_pow_of_deriv_one {D : Derivation ℂ A A} {x : A} (hx : D x = 1) :
    ∀ (k m : ℕ), (D^[k]) (x ^ m) =
      if k ≤ m then (Nat.descFactorial m k : ℂ) • x ^ (m - k) else 0 := by
  intro k
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    rw [Function.iterate_succ_apply', ih m]
    by_cases hk : k ≤ m
    · rw [if_pos hk, D.map_smul]
      by_cases hk1 : k + 1 ≤ m
      · rw [if_pos hk1]
        have hpow : D (x ^ (m - k)) = ((m - k : ℕ) : ℂ) • x ^ (m - (k + 1)) := by
          have h1 : m - k = (m - (k + 1)) + 1 := by omega
          rw [h1]
          clear h1 hk hk1 ih
          induction (m - (k + 1)) with
          | zero => simp [hx]
          | succ r ihr =>
            rw [pow_succ, D.leibniz, ihr, hx, smul_eq_mul, smul_eq_mul, mul_one,
              Algebra.smul_def, Algebra.smul_def]
            push_cast
            ring
        rw [hpow, smul_smul]
        congr 1
        rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
      · rw [if_neg hk1]
        have hmeq : m - k = 0 := by omega
        rw [hmeq, pow_zero, D.map_one_eq_zero, smul_zero]
    · rw [if_neg hk, if_neg (by omega), map_zero]

lemma iterate_smul_complex_eq (c : ℂ) (D : Derivation ℂ A A) (a : A) :
    ∀ k : ℕ, ((c • D)^[k]) a = (c ^ k) • (D^[k]) a
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_smul_complex_eq c D a k,
      Derivation.smul_apply, D.map_smul, smul_smul, ← pow_succ', Function.iterate_succ_apply']

lemma iterate_smul_ker_eq {D : Derivation ℂ A A} {b : A} (hb : D b = 0) (a : A) :
    ∀ k : ℕ, ((b • D)^[k]) a = b ^ k * (D^[k]) a
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_smul_ker_eq hb a k,
      Derivation.smul_apply, smul_eq_mul, D.leibniz,
      show D (b ^ k) = 0 by
        induction k with
        | zero => simp
        | succ m ih => rw [pow_succ, D.leibniz, ih, hb]; simp,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero, Function.iterate_succ_apply', pow_succ]
    ring

lemma IsLND.smul_complex {D : Derivation ℂ A A} (hD : IsLND D) (c : ℂ) : IsLND (c • D) := by
  intro a
  obtain ⟨m, hm⟩ := hD a
  exact ⟨m, by rw [iterate_smul_complex_eq, hm, smul_zero]⟩

lemma IsLND.neg {D : Derivation ℂ A A} (hD : IsLND D) : IsLND (-D) := by
  have h : (-D : Derivation ℂ A A) = (-1 : ℂ) • D := by simp
  rw [h]; exact hD.smul_complex (-1)

lemma IsLND.smul_ker {D : Derivation ℂ A A} (hD : IsLND D) {b : A} (hb : D b = 0) :
    IsLND (b • D) := by
  intro a
  obtain ⟨m, hm⟩ := hD a
  exact ⟨m, by rw [iterate_smul_ker_eq hb, hm, mul_zero]⟩

lemma IsLND.zero : IsLND (0 : Derivation ℂ A A) := fun _ => ⟨1, rfl⟩

lemma iterate_comm_apply {D₁ D₂ : Derivation ℂ A A}
    (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) :
    ∀ (k₁ k₂ : ℕ) (a : A), (D₁^[k₁]) ((D₂^[k₂]) a) = (D₂^[k₂]) ((D₁^[k₁]) a) := by
  have h1 : ∀ (k₂ : ℕ) (a : A), D₁ ((D₂^[k₂]) a) = (D₂^[k₂]) (D₁ a) := by
    intro k₂
    induction k₂ with
    | zero => intro _; rfl
    | succ k₂ ih =>
      intro a
      rw [Function.iterate_succ_apply', hcomm, ih, Function.iterate_succ_apply']
  intro k₁
  induction k₁ with
  | zero => intro _ _; rfl
  | succ k₁ ih =>
    intro k₂ a
    rw [Function.iterate_succ_apply', ih, h1, Function.iterate_succ_apply']

lemma iterate_add_of_comm {D₁ D₂ : Derivation ℂ A A}
    (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) (a : A) :
    ∀ k : ℕ, ((D₁ + D₂)^[k]) a =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) • (D₁^[j]) ((D₂^[k - j]) a)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_add_of_comm hcomm a k, map_sum]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (D₁ + D₂) ((Nat.choose k j : ℂ) • (D₁^[j]) ((D₂^[k - j]) a)) =
        (Nat.choose k j : ℂ) • (D₁^[j + 1]) ((D₂^[k - j]) a) +
        (Nat.choose k j : ℂ) • (D₁^[j]) ((D₂^[k - j + 1]) a) := by
      intro j _
      rw [Derivation.map_smul, Derivation.add_apply, smul_add, Function.iterate_succ_apply']
      congr 1
      have hstep := (iterate_comm_apply hcomm j 1 ((D₂^[k - j]) a)).symm
      simp only [Function.iterate_one] at hstep
      rw [hstep, ← Function.iterate_succ_apply' D₂ (k - j) a]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsum1 : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) • (D₁^[j + 1]) ((D₂^[k - j]) a) =
        ∑ j ∈ Finset.range (k + 2),
          (if j = 0 then (0 : ℂ) else (Nat.choose k (j - 1) : ℂ)) • (D₁^[j]) ((D₂^[k + 1 - j]) a) := by
      symm
      rw [Finset.sum_range_succ', if_pos rfl, zero_smul, add_zero]
      apply Finset.sum_congr rfl; intro j _
      rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub]
    have hsum2 : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) • (D₁^[j]) ((D₂^[k - j + 1]) a) =
        ∑ j ∈ Finset.range (k + 2),
          (if j = k + 1 then (0 : ℂ) else (Nat.choose k j : ℂ)) • (D₁^[j]) ((D₂^[k + 1 - j]) a) := by
      symm
      rw [Finset.sum_range_succ, if_pos rfl, zero_smul, add_zero]
      apply Finset.sum_congr rfl; intro j hj
      have hj_lt : j < k + 1 := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
      have hsub : k + 1 - j = k - j + 1 := by omega
      rw [hsub]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← add_smul]
    congr 1
    by_cases hj0 : j = 0
    · subst hj0; simp
    · by_cases hjk : j = k + 1
      · subst hjk; simp
      · rw [if_neg hj0, if_neg hjk]
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]

lemma IsLND.add_of_comm {D₁ D₂ : Derivation ℂ A A} (h₁ : IsLND D₁) (h₂ : IsLND D₂)
    (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) : IsLND (D₁ + D₂) := by
  intro a
  obtain ⟨m₂, hm₂⟩ := h₂ a
  have hex : ∀ j ∈ Finset.range m₂, ∃ m, (D₁^[m]) ((D₂^[j]) a) = 0 := fun j _ => h₁ _
  choose mf hmf using hex
  let M₁ : ℕ := (Finset.range m₂).sup fun j => if hj : j ∈ Finset.range m₂ then mf j hj else 0
  refine ⟨M₁ + m₂, ?_⟩
  rw [iterate_add_of_comm hcomm a (M₁ + m₂)]
  apply Finset.sum_eq_zero; intro j _
  by_cases hjm : m₂ ≤ M₁ + m₂ - j
  · rw [iterate_eq_zero_of_le hm₂ hjm, iterate_zero_apply, smul_zero]
  · have hlt : M₁ + m₂ - j < m₂ := Nat.lt_of_not_le hjm
    have hmem : M₁ + m₂ - j ∈ Finset.range m₂ := Finset.mem_range.mpr hlt
    have hleM : mf (M₁ + m₂ - j) hmem ≤ M₁ := by
      have := Finset.le_sup (f := fun i => if hi : i ∈ Finset.range m₂ then mf i hi else 0) hmem
      dsimp only at this; rw [dif_pos hmem] at this; exact this
    have hle_j : mf (M₁ + m₂ - j) hmem ≤ j := by omega
    rw [iterate_eq_zero_of_le (hmf (M₁ + m₂ - j) hmem) hle_j, smul_zero]

/-- Exponential map of a locally nilpotent `ℂ`-derivation `D`. -/
noncomputable def expLNDFun (D : Derivation ℂ A A) (hD : IsLND D) (a : A) : A :=
  letI := Classical.decPred fun m => (D^[m]) a = 0
  ∑ k ∈ Finset.range (Nat.find (hD a)), ((Nat.factorial k : ℂ)⁻¹) • (D^[k]) a

lemma expLNDFun_eq_sum_of_ge (D : Derivation ℂ A A) (hD : IsLND D) {a : A} {N : ℕ}
    (hN : (D^[N]) a = 0) :
    expLNDFun D hD a = ∑ k ∈ Finset.range N, ((Nat.factorial k : ℂ)⁻¹) • (D^[k]) a := by
  classical
  unfold expLNDFun
  set m := Nat.find (hD a)
  have hm : (D^[m]) a = 0 := Nat.find_spec (hD a)
  have hle : m ≤ N := Nat.find_min' (hD a) hN
  rw [← Finset.sum_subset (Finset.range_mono hle)]
  intro k _ hkm
  have hmk : m ≤ k := Nat.le_of_not_lt (by simpa using hkm)
  rw [iterate_eq_zero_of_le hm hmk, smul_zero]

lemma expLNDFun_add (D : Derivation ℂ A A) (hD : IsLND D) (a b : A) :
    expLNDFun D hD (a + b) = expLNDFun D hD a + expLNDFun D hD b := by
  obtain ⟨ma, hma⟩ := hD a
  obtain ⟨mb, hmb⟩ := hD b
  let N := max ma mb
  have haN : (D^[N]) a = 0 := iterate_eq_zero_of_le hma (le_max_left _ _)
  have hbN : (D^[N]) b = 0 := iterate_eq_zero_of_le hmb (le_max_right _ _)
  have habN : (D^[N]) (a + b) = 0 := by rw [iterate_add_apply, haN, hbN, add_zero]
  rw [expLNDFun_eq_sum_of_ge D hD habN, expLNDFun_eq_sum_of_ge D hD haN,
    expLNDFun_eq_sum_of_ge D hD hbN, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [iterate_add_apply, smul_add]

lemma expLNDFun_smul (D : Derivation ℂ A A) (hD : IsLND D) (c : ℂ) (a : A) :
    expLNDFun D hD (c • a) = c • expLNDFun D hD a := by
  obtain ⟨m, hm⟩ := hD a
  have hcm : (D^[m]) (c • a) = 0 := by rw [iterate_smul_apply, hm, smul_zero]
  rw [expLNDFun_eq_sum_of_ge D hD hcm, expLNDFun_eq_sum_of_ge D hD hm, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [iterate_smul_apply, smul_comm]

lemma expLNDFun_one (D : Derivation ℂ A A) (hD : IsLND D) :
    expLNDFun D hD 1 = 1 := by
  have h1 : (D^[1]) 1 = 0 := by simp
  rw [expLNDFun_eq_sum_of_ge D hD h1]
  simp

lemma expLNDFun_mul (D : Derivation ℂ A A) (hD : IsLND D) (a b : A) :
    expLNDFun D hD (a * b) = expLNDFun D hD a * expLNDFun D hD b := by
  obtain ⟨ma, hma⟩ := hD a
  obtain ⟨mb, hmb⟩ := hD b
  have hab : (D^[ma + mb]) (a * b) = 0 := by
    rw [iterate_leibniz]
    apply Finset.sum_eq_zero; intro j _
    by_cases h : ma ≤ j
    · rw [iterate_eq_zero_of_le hma h, zero_mul, smul_zero]
    · have h2 : mb ≤ ma + mb - j := by omega
      rw [iterate_eq_zero_of_le hmb h2, mul_zero, smul_zero]
  rw [expLNDFun_eq_sum_of_ge D hD hab, expLNDFun_eq_sum_of_ge D hD hma,
    expLNDFun_eq_sum_of_ge D hD hmb, Finset.sum_mul_sum]
  have hLHS : ∑ k ∈ Finset.range (ma + mb), ((Nat.factorial k : ℂ)⁻¹) • (D^[k]) (a * b) =
      ∑ k ∈ Finset.range (ma + mb), ∑ j ∈ Finset.range (k + 1),
        (((Nat.factorial j : ℂ)⁻¹) • (D^[j]) a) * (((Nat.factorial (k - j) : ℂ)⁻¹) • (D^[k - j]) b) := by
    apply Finset.sum_congr rfl; intro k _
    rw [iterate_leibniz, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [smul_smul, smul_mul_smul_comm]
    congr 1
    have hfac : (Nat.choose k j : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (k - j) : ℂ) =
        (Nat.factorial k : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hfj : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfkj : (Nat.factorial (k - j) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
    have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfj, hfkj, hfk]
    linear_combination hfac
  rw [hLHS]
  let f : ℕ × ℕ → A := fun p =>
    (((Nat.factorial p.1 : ℂ)⁻¹) • (D^[p.1]) a) * (((Nat.factorial p.2 : ℂ)⁻¹) • (D^[p.2]) b)
  have hsum_anti : ∑ k ∈ Finset.range (ma + mb), ∑ j ∈ Finset.range (k + 1), f (j, k - j) =
      ∑ p ∈ (Finset.range (ma + mb) ×ˢ Finset.range (ma + mb)).filter (fun p => p.1 + p.2 < ma + mb), f p := by
    have h1 : ∀ k, ∑ j ∈ Finset.range (k + 1), f (j, k - j) =
        ∑ p ∈ Finset.antidiagonal k, f p := fun k =>
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f (i, j)) k).symm
    simp_rw [h1]
    have hdisj : Set.PairwiseDisjoint (Finset.range (ma + mb) : Set ℕ) Finset.antidiagonal := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_antidiagonal] at hp₁ hp₂
      exact hne (hp₁.symm.trans hp₂)
    rw [← Finset.sum_biUnion hdisj]
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨k, hk, hij⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨_, hij⟩; exact ⟨i + j, hij, rfl⟩
  rw [show (∑ k ∈ Finset.range (ma + mb), ∑ j ∈ Finset.range (k + 1),
        (((Nat.factorial j : ℂ)⁻¹) • (D^[j]) a) * (((Nat.factorial (k - j) : ℂ)⁻¹) • (D^[k - j]) b)) =
      ∑ k ∈ Finset.range (ma + mb), ∑ j ∈ Finset.range (k + 1), f (j, k - j) from rfl, hsum_anti]
  rw [show (∑ x ∈ Finset.range ma, ∑ y ∈ Finset.range mb,
        ((Nat.factorial x : ℂ)⁻¹ • (D^[x]) a) * ((Nat.factorial y : ℂ)⁻¹ • (D^[y]) b)) =
      ∑ p ∈ Finset.range ma ×ˢ Finset.range mb, f p by rw [Finset.sum_product]]
  symm
  apply Finset.sum_subset
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro p _ hnot
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnot
    rcases hnot with h1 | h2
    · simp only [f, iterate_eq_zero_of_le hma h1, smul_zero, zero_mul]
    · simp only [f, iterate_eq_zero_of_le hmb h2, smul_zero, mul_zero]

lemma expLNDFun_comp_of_comm {D₁ D₂ : Derivation ℂ A A} (h₁ : IsLND D₁) (h₂ : IsLND D₂)
    (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) (a : A) :
    expLNDFun D₁ h₁ (expLNDFun D₂ h₂ a) = expLNDFun (D₁ + D₂) (h₁.add_of_comm h₂ hcomm) a := by
  obtain ⟨m₂, hm₂⟩ := h₂ a
  have hex : ∀ j ∈ Finset.range m₂, ∃ m, (D₁^[m]) ((D₂^[j]) a) = 0 := fun j _ => h₁ _
  choose mf hmf using hex
  let M₁ : ℕ := (Finset.range m₂).sup fun j => if hj : j ∈ Finset.range m₂ then mf j hj else 0
  have hkill : ∀ j, j < m₂ → (D₁^[M₁]) ((D₂^[j]) a) = 0 := by
    intro j hj
    have hmem : j ∈ Finset.range m₂ := Finset.mem_range.mpr hj
    have hle : mf j hmem ≤ M₁ := by
      have := Finset.le_sup (f := fun i => if hi : i ∈ Finset.range m₂ then mf i hi else 0) hmem
      dsimp only at this; rw [dif_pos hmem] at this; exact this
    exact iterate_eq_zero_of_le (hmf j hmem) hle
  have h12 : ((D₁ + D₂)^[M₁ + m₂]) a = 0 := by
    rw [iterate_add_of_comm hcomm a (M₁ + m₂)]
    apply Finset.sum_eq_zero; intro j _
    by_cases h : m₂ ≤ M₁ + m₂ - j
    · rw [iterate_eq_zero_of_le hm₂ h, iterate_zero_apply, smul_zero]
    · exact by rw [iterate_eq_zero_of_le (hkill (M₁ + m₂ - j) (by omega)) (by omega), smul_zero]
  have hD₁_exp : (D₁^[M₁]) (expLNDFun D₂ h₂ a) = 0 := by
    rw [expLNDFun_eq_sum_of_ge D₂ h₂ hm₂, iterate_sum_apply]
    apply Finset.sum_eq_zero; intro j hj
    rw [iterate_smul_apply, hkill j (Finset.mem_range.mp hj), smul_zero]
  rw [expLNDFun_eq_sum_of_ge D₁ h₁ hD₁_exp, expLNDFun_eq_sum_of_ge D₂ h₂ hm₂,
    expLNDFun_eq_sum_of_ge (D₁ + D₂) (h₁.add_of_comm h₂ hcomm) h12]
  have hiter_sum_k : ∀ k : ℕ, (D₁^[k]) (∑ j ∈ Finset.range m₂, ((Nat.factorial j : ℂ)⁻¹) • (D₂^[j]) a) =
      ∑ j ∈ Finset.range m₂, ((Nat.factorial j : ℂ)⁻¹) • (D₁^[k]) ((D₂^[j]) a) := by
    intro k
    rw [iterate_sum_apply]
    apply Finset.sum_congr rfl; intro j _; rw [iterate_smul_apply]
  simp_rw [hiter_sum_k, Finset.smul_sum, smul_smul]
  let f : ℕ × ℕ → A := fun p =>
    (((Nat.factorial p.1 : ℂ)⁻¹) * ((Nat.factorial p.2 : ℂ)⁻¹)) • (D₁^[p.1]) ((D₂^[p.2]) a)
  rw [show (∑ k ∈ Finset.range M₁, ∑ j ∈ Finset.range m₂,
        ((Nat.factorial k : ℂ)⁻¹ * (Nat.factorial j : ℂ)⁻¹) • (D₁^[k]) ((D₂^[j]) a)) =
      ∑ p ∈ Finset.range M₁ ×ˢ Finset.range m₂, f p by
    rw [Finset.sum_product]]
  have hRHS : ∑ k ∈ Finset.range (M₁ + m₂), ((Nat.factorial k : ℂ)⁻¹) • ((D₁ + D₂)^[k]) a =
      ∑ k ∈ Finset.range (M₁ + m₂), ∑ j ∈ Finset.range (k + 1), f (j, k - j) := by
    apply Finset.sum_congr rfl; intro k _
    rw [iterate_add_of_comm hcomm a k, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [smul_smul]
    congr 1
    have hfac : (Nat.choose k j : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (k - j) : ℂ) =
        (Nat.factorial k : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hfj : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfkj : (Nat.factorial (k - j) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
    have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfj, hfkj, hfk]
    linear_combination hfac
  rw [hRHS]
  have hsum_anti : ∑ k ∈ Finset.range (M₁ + m₂), ∑ j ∈ Finset.range (k + 1), f (j, k - j) =
      ∑ p ∈ (Finset.range (M₁ + m₂) ×ˢ Finset.range (M₁ + m₂)).filter (fun p => p.1 + p.2 < M₁ + m₂), f p := by
    have h1 : ∀ k, ∑ j ∈ Finset.range (k + 1), f (j, k - j) =
        ∑ p ∈ Finset.antidiagonal k, f p := fun k =>
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f (i, j)) k).symm
    simp_rw [h1]
    have hdisj : Set.PairwiseDisjoint (Finset.range (M₁ + m₂) : Set ℕ) Finset.antidiagonal := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_antidiagonal] at hp₁ hp₂
      exact hne (hp₁.symm.trans hp₂)
    rw [← Finset.sum_biUnion hdisj]
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨k, hk, hij⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨_, hij⟩; exact ⟨i + j, hij, rfl⟩
  rw [hsum_anti]
  apply Finset.sum_subset
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro p _ hnot
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnot
    rcases hnot with h1 | h2
    · by_cases hp2 : p.2 < m₂
      · simp only [f, iterate_eq_zero_of_le (hkill p.2 hp2) h1, smul_zero]
      · simp only [f, iterate_eq_zero_of_le hm₂ (Nat.le_of_not_lt hp2), iterate_zero_apply, smul_zero]
    · simp only [f, iterate_eq_zero_of_le hm₂ h2, iterate_zero_apply, smul_zero]

lemma expLNDFun_zero (a : A) : expLNDFun (0 : Derivation ℂ A A) IsLND.zero a = a := by
  have h1 : ((0 : Derivation ℂ A A)^[1]) a = 0 := rfl
  rw [expLNDFun_eq_sum_of_ge 0 IsLND.zero h1]
  simp

/-- The exponential `ℂ`-algebra automorphism `exp(D) : A ≃ₐ[ℂ] A` of a locally nilpotent
`ℂ`-derivation `D`. -/
noncomputable def expLND (D : Derivation ℂ A A) (hD : IsLND D) : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom
    { toFun := expLNDFun D hD
      map_one' := expLNDFun_one D hD
      map_mul' := expLNDFun_mul D hD
      map_zero' := by
        change expLNDFun D hD 0 = 0
        have h0 : (D^[1]) 0 = 0 := by simp
        rw [expLNDFun_eq_sum_of_ge D hD h0]; simp
      map_add' := expLNDFun_add D hD
      commutes' := fun c => by
        change expLNDFun D hD (algebraMap ℂ A c) = algebraMap ℂ A c
        rw [Algebra.algebraMap_eq_smul_one, expLNDFun_smul, expLNDFun_one] }
    { toFun := expLNDFun (-D) hD.neg
      map_one' := expLNDFun_one (-D) hD.neg
      map_mul' := expLNDFun_mul (-D) hD.neg
      map_zero' := by
        change expLNDFun (-D) hD.neg 0 = 0
        have h0 : ((-D)^[1]) 0 = 0 := by simp
        rw [expLNDFun_eq_sum_of_ge (-D) hD.neg h0]; simp
      map_add' := expLNDFun_add (-D) hD.neg
      commutes' := fun c => by
        change expLNDFun (-D) hD.neg (algebraMap ℂ A c) = algebraMap ℂ A c
        rw [Algebra.algebraMap_eq_smul_one, expLNDFun_smul, expLNDFun_one] }
    (by
      ext a
      change expLNDFun D hD (expLNDFun (-D) hD.neg a) = a
      rw [expLNDFun_comp_of_comm hD hD.neg (fun x => by simp)]
      have h0 : D + (-D) = 0 := add_neg_cancel D
      have h1 : ((D + (-D))^[1]) a = 0 := by rw [Function.iterate_one, h0]; rfl
      rw [expLNDFun_eq_sum_of_ge _ _ h1]; simp)
    (by
      ext a
      change expLNDFun (-D) hD.neg (expLNDFun D hD a) = a
      rw [expLNDFun_comp_of_comm hD.neg hD (fun x => by simp)]
      have h0 : (-D) + D = 0 := neg_add_cancel D
      have h1 : (((-D) + D)^[1]) a = 0 := by rw [Function.iterate_one, h0]; rfl
      rw [expLNDFun_eq_sum_of_ge _ _ h1]; simp)

lemma expLND_apply (D : Derivation ℂ A A) (hD : IsLND D) (a : A) :
    expLND D hD a = expLNDFun D hD a := rfl

lemma expLND_mul_of_comm {D₁ D₂ : Derivation ℂ A A} (h₁ : IsLND D₁) (h₂ : IsLND D₂)
    (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) :
    expLND D₁ h₁ * expLND D₂ h₂ = expLND (D₁ + D₂) (h₁.add_of_comm h₂ hcomm) := by
  ext a
  change expLNDFun D₁ h₁ (expLNDFun D₂ h₂ a) = expLNDFun (D₁ + D₂) _ a
  exact expLNDFun_comp_of_comm h₁ h₂ hcomm a

lemma expLND_comm_of_comm {D₁ D₂ : Derivation ℂ A A} (h₁ : IsLND D₁) (h₂ : IsLND D₂)
    (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) :
    expLND D₁ h₁ * expLND D₂ h₂ = expLND D₂ h₂ * expLND D₁ h₁ := by
  rw [expLND_mul_of_comm h₁ h₂ hcomm,
    expLND_mul_of_comm h₂ h₁ (fun a => (hcomm a).symm)]
  ext a
  have hadd : D₁ + D₂ = D₂ + D₁ := add_comm D₁ D₂
  obtain ⟨m, hm⟩ := (h₁.add_of_comm h₂ hcomm) a
  have hm' : ((D₂ + D₁)^[m]) a = 0 := by rwa [← hadd]
  rw [expLND_apply, expLND_apply, expLNDFun_eq_sum_of_ge _ _ hm,
    expLNDFun_eq_sum_of_ge _ _ hm']
  simp only [hadd]

/-- Every nonzero LND `D` admits an element `a` with `D a ≠ 0` and `D (D a) = 0`. -/
lemma exists_deriv_ne_zero_sq_zero {D : Derivation ℂ A A} (hD : IsLND D) (hne : D ≠ 0) :
    ∃ a : A, D a ≠ 0 ∧ D (D a) = 0 := by
  classical
  have hex : ∃ x : A, D x ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hne (Derivation.ext hall)
  obtain ⟨x, hx⟩ := hex
  set m := Nat.find (hD x)
  have hm : (D^[m]) x = 0 := Nat.find_spec (hD x)
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have : m = 0 ∨ m = 1 := by omega
    rcases this with hm0 | hm1
    · rw [hm0] at hm; exact hx (by rw [show x = 0 from hm, map_zero])
    · rw [hm1] at hm; exact hx hm
  refine ⟨(D^[m - 2]) x, ?_, ?_⟩
  · have hlt : m - 1 < m := by omega
    have hne1 : (D^[m - 1]) x ≠ 0 := Nat.find_min (hD x) hlt
    rwa [show m - 1 = (m - 2) + 1 by omega, Function.iterate_succ_apply'] at hne1
  · have h1 : D (D ((D^[m - 2]) x)) = (D^[(m - 2) + 1 + 1]) x := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [h1, show m - 2 + 1 + 1 = m by omega]
    exact hm

lemma expLND_eq_one_iff {D : Derivation ℂ A A} (hD : IsLND D) :
    expLND D hD = 1 ↔ D = 0 := by
  constructor
  · intro h1
    by_contra hne
    obtain ⟨a, ha1, ha2⟩ := exists_deriv_ne_zero_sq_zero hD hne
    have h2 : (D^[2]) a = 0 := ha2
    have hev : expLND D hD a = a := by
      have := AlgEquiv.congr_fun h1 a; simpa using this
    rw [expLND_apply, expLNDFun_eq_sum_of_ge D hD h2, Finset.sum_range_succ, Finset.sum_range_one] at hev
    simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      Function.iterate_one, Nat.factorial_one] at hev
    have : D a = 0 := by linear_combination hev
    exact ha1 this
  · intro h0; subst h0
    ext a; exact expLNDFun_zero a

/-- Vector-valued polynomial vanishing for all `t : ℂ` has all coefficients zero. -/
private lemma poly_vec_coeff_eq_zero {N : ℕ} (c : ℕ → A)
    (h0 : ∀ t : ℂ, ∑ k ∈ Finset.range N, (t ^ k) • c k = 0) :
    ∀ k < N, c k = 0 := by
  intro k hk
  by_contra hne
  let b := Basis.ofVectorSpace ℂ A
  have hrepr_ne : b.repr (c k) ≠ 0 := fun h => hne (b.repr.injective (by simpa using h))
  have hex_i : ∃ i, b.repr (c k) i ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hrepr_ne (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex_i
  let φ : A →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp b.repr.toLinearMap
  let p : Polynomial ℂ := ∑ j ∈ Finset.range N, Polynomial.C (φ (c j)) * Polynomial.X ^ j
  have hp_eval : ∀ t : ℂ, p.eval t = 0 := by
    intro t
    have h1 := congr_arg φ (h0 t)
    rw [map_sum, map_zero] at h1
    simp only [map_smul, smul_eq_mul] at h1
    rw [← h1]
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    apply Finset.sum_congr rfl; intro j _; ring
  have hp_zero : p = 0 := by
    by_contra hp0
    have hfin : (p.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have huniv : Set.univ ⊆ (p.roots.toFinset : Set ℂ) := by
      intro t _
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hp_eval t))
    exact Set.infinite_univ (hfin.subset huniv)
  have hcoeff : p.coeff k = φ (c k) := by
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range N) k, if_pos (Finset.mem_range.mpr hk)]
  rw [hp_zero, Polynomial.coeff_zero] at hcoeff
  exact hi hcoeff.symm

/-- If `exp(t • D₁)` and `exp(s • D₂)` commute for all `t, s : ℂ`, then `D₁` and `D₂` commute. -/
lemma comm_of_expLND_smul_comm {D₁ D₂ : Derivation ℂ A A} (h₁ : IsLND D₁) (h₂ : IsLND D₂)
    (hcomm : ∀ t s : ℂ, expLND (t • D₁) (h₁.smul_complex t) * expLND (s • D₂) (h₂.smul_complex s) =
      expLND (s • D₂) (h₂.smul_complex s) * expLND (t • D₁) (h₁.smul_complex t)) :
    ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a) := by
  intro a
  obtain ⟨m₁, hm₁⟩ := h₁ a
  obtain ⟨m₂, hm₂⟩ := h₂ a
  have hex1 : ∀ j ∈ Finset.range m₂, ∃ m, (D₁^[m]) ((D₂^[j]) a) = 0 := fun j _ => h₁ _
  choose mf1 hmf1 using hex1
  let M₁ : ℕ := max (max m₁ 2) ((Finset.range m₂).sup fun j => if hj : j ∈ Finset.range m₂ then mf1 j hj else 0)
  have hex2 : ∀ i ∈ Finset.range m₁, ∃ m, (D₂^[m]) ((D₁^[i]) a) = 0 := fun i _ => h₂ _
  choose mf2 hmf2 using hex2
  let M₂ : ℕ := max (max m₂ 2) ((Finset.range m₁).sup fun i => if hi : i ∈ Finset.range m₁ then mf2 i hi else 0)
  have hkill1 : ∀ j < m₂, (D₁^[M₁]) ((D₂^[j]) a) = 0 := by
    intro j hj
    have hmem : j ∈ Finset.range m₂ := Finset.mem_range.mpr hj
    have hle : mf1 j hmem ≤ M₁ := le_trans (by
      have := Finset.le_sup (f := fun i => if hi : i ∈ Finset.range m₂ then mf1 i hi else 0) hmem
      simpa [hmem] using this) (le_max_right _ _)
    exact iterate_eq_zero_of_le (hmf1 j hmem) hle
  have hkill2 : ∀ i < m₁, (D₂^[M₂]) ((D₁^[i]) a) = 0 := by
    intro i hi
    have hmem : i ∈ Finset.range m₁ := Finset.mem_range.mpr hi
    have hle : mf2 i hmem ≤ M₂ := le_trans (by
      have := Finset.le_sup (f := fun j => if hj : j ∈ Finset.range m₁ then mf2 j hj else 0) hmem
      simpa [hmem] using this) (le_max_right _ _)
    exact iterate_eq_zero_of_le (hmf2 i hmem) hle
  -- Expand both sides of `(exp(t • D₁) * exp(s • D₂)) a - (exp(s • D₂) * exp(t • D₁)) a = 0` as polynomial in `t`, then in `s`!
  have hts : ∀ t s : ℂ,
      ∑ i ∈ Finset.range M₁, (t ^ i) •
        (∑ j ∈ Finset.range M₂, (s ^ j) •
          (((Nat.factorial i : ℂ)⁻¹ * (Nat.factorial j : ℂ)⁻¹) •
            ((D₁^[i]) ((D₂^[j]) a) - (D₂^[j]) ((D₁^[i]) a)))) = 0 := by
    intro t s
    have heq := AlgEquiv.congr_fun (hcomm t s) a
    change expLNDFun (t • D₁) (h₁.smul_complex t) (expLNDFun (s • D₂) (h₂.smul_complex s) a) =
      expLNDFun (s • D₂) (h₂.smul_complex s) (expLNDFun (t • D₁) (h₁.smul_complex t) a) at heq
    have hm₂M : ((s • D₂)^[M₂]) a = 0 := by
      rw [iterate_smul_complex_eq, iterate_eq_zero_of_le hm₂ (le_trans (le_max_left _ _) (le_max_left _ _)), smul_zero]
    have hm₁M : ((t • D₁)^[M₁]) a = 0 := by
      rw [iterate_smul_complex_eq, iterate_eq_zero_of_le hm₁ (le_trans (le_max_left _ _) (le_max_left _ _)), smul_zero]
    have hLkill : ((t • D₁)^[M₁]) (expLNDFun (s • D₂) (h₂.smul_complex s) a) = 0 := by
      rw [expLNDFun_eq_sum_of_ge _ _ (by rw [iterate_smul_complex_eq, hm₂, smul_zero]),
        iterate_sum_apply]
      apply Finset.sum_eq_zero; intro j hj
      rw [iterate_smul_apply, iterate_smul_complex_eq, iterate_smul_complex_eq, iterate_smul_apply,
        hkill1 j (Finset.mem_range.mp hj), smul_zero, smul_zero, smul_zero]
    have hRkill : ((s • D₂)^[M₂]) (expLNDFun (t • D₁) (h₁.smul_complex t) a) = 0 := by
      rw [expLNDFun_eq_sum_of_ge _ _ (by rw [iterate_smul_complex_eq, hm₁, smul_zero]),
        iterate_sum_apply]
      apply Finset.sum_eq_zero; intro i hi
      rw [iterate_smul_apply, iterate_smul_complex_eq, iterate_smul_complex_eq, iterate_smul_apply,
        hkill2 i (Finset.mem_range.mp hi), smul_zero, smul_zero, smul_zero]
    rw [expLNDFun_eq_sum_of_ge _ _ hLkill, expLNDFun_eq_sum_of_ge _ _ hm₂M,
      expLNDFun_eq_sum_of_ge _ _ hRkill, expLNDFun_eq_sum_of_ge _ _ hm₁M] at heq
    have hL : ∑ i ∈ Finset.range M₁, (Nat.factorial i : ℂ)⁻¹ •
        ((t • D₁)^[i]) (∑ j ∈ Finset.range M₂, (Nat.factorial j : ℂ)⁻¹ • ((s • D₂)^[j]) a) =
        ∑ i ∈ Finset.range M₁, (t ^ i) • ∑ j ∈ Finset.range M₂, (s ^ j) •
          (((Nat.factorial i : ℂ)⁻¹ * (Nat.factorial j : ℂ)⁻¹) • (D₁^[i]) ((D₂^[j]) a)) := by
      apply Finset.sum_congr rfl; intro i _
      rw [iterate_sum_apply, Finset.smul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [iterate_smul_apply, iterate_smul_complex_eq, iterate_smul_complex_eq, iterate_smul_apply,
        smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    have hR : ∑ j ∈ Finset.range M₂, (Nat.factorial j : ℂ)⁻¹ •
        ((s • D₂)^[j]) (∑ i ∈ Finset.range M₁, (Nat.factorial i : ℂ)⁻¹ • ((t • D₁)^[i]) a) =
        ∑ i ∈ Finset.range M₁, (t ^ i) • ∑ j ∈ Finset.range M₂, (s ^ j) •
          (((Nat.factorial i : ℂ)⁻¹ * (Nat.factorial j : ℂ)⁻¹) • (D₂^[j]) ((D₁^[i]) a)) := by
      have hswap : ∀ f : ℕ → ℕ → A, ∑ j ∈ Finset.range M₂, ∑ i ∈ Finset.range M₁, f i j =
          ∑ i ∈ Finset.range M₁, ∑ j ∈ Finset.range M₂, f i j := fun f => Finset.sum_comm
      trans ∑ j ∈ Finset.range M₂, ∑ i ∈ Finset.range M₁,
          (t ^ i * s ^ j * ((Nat.factorial i : ℂ)⁻¹ * (Nat.factorial j : ℂ)⁻¹)) • (D₂^[j]) ((D₁^[i]) a)
      · apply Finset.sum_congr rfl; intro j _
        rw [iterate_sum_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [iterate_smul_apply, iterate_smul_complex_eq, iterate_smul_complex_eq, iterate_smul_apply,
          smul_smul, smul_smul, smul_smul]
        congr 1; ring
      · rw [hswap]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [smul_smul, smul_smul]
    rw [hL, hR] at heq
    have hsub := sub_eq_zero.mpr heq
    rw [← Finset.sum_sub_distrib] at hsub
    rw [← hsub]
    apply Finset.sum_congr rfl; intro i _
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro j _
    rw [← smul_sub, ← smul_sub]
  have h1_s : ∀ s : ℂ, ∑ j ∈ Finset.range M₂, (s ^ j) •
      (((Nat.factorial 1 : ℂ)⁻¹ * (Nat.factorial j : ℂ)⁻¹) •
        ((D₁^[1]) ((D₂^[j]) a) - (D₂^[j]) ((D₁^[1]) a))) = 0 := fun s =>
    poly_vec_coeff_eq_zero _ (fun t => hts t s) 1 (lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h11 := poly_vec_coeff_eq_zero _ h1_s 1 (lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) (le_max_left _ _)))
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, mul_one, one_smul, Function.iterate_one] at h11
  exact sub_eq_zero.mp h11

end LNDCore

section SliceAndMiracle

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The kernel of a `ℂ`-derivation `D : Derivation ℂ A A` as a `ℂ`-subalgebra of `A`. -/
def kerSubalgebra (D : Derivation ℂ A A) : Subalgebra ℂ A where
  carrier := {a : A | D a = 0}
  mul_mem' {a b} ha hb := by
    change D (a * b) = 0
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by
    change D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  algebraMap_mem' c := by
    change D (algebraMap ℂ A c) = 0
    exact Derivation.map_algebraMap D c

/-- **Slice Theorem**: If `D` is an LND on `A` and `D x = 1`, then `A ≃ₐ[ℂ] Polynomial (ker D)`. -/
theorem slice_algEquiv {D : Derivation ℂ A A} (hD : IsLND D) {x : A} (hx : D x = 1) :
    Nonempty (A ≃ₐ[ℂ] Polynomial (kerSubalgebra D)) := by
  let K := kerSubalgebra D
  let ψ : Polynomial K →ₐ[ℂ] A :=
    (Polynomial.aeval (R := K) (A := A) x).restrictScalars ℂ
  have hψ_eval : ∀ p : Polynomial K, ψ p = ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : A) * x ^ k := by
    intro p
    change Polynomial.aeval (R := K) (A := A) x p = _
    rw [Polynomial.aeval_eq_sum_range]
    apply Finset.sum_congr rfl; intro k _
    rfl
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp_ne
    set d := p.natDegree
    have hcoeff_ne : (p.coeff d : A) ≠ 0 := by
      intro h0
      exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne (Subtype.ext h0)
    have hDd : (D^[d]) (ψ p) = ((Nat.factorial d : ℂ) • (p.coeff d : A)) := by
      rw [hψ_eval p, iterate_sum_apply, Finset.sum_range_succ]
      have hprev : ∑ k ∈ Finset.range d, (D^[d]) ((p.coeff k : A) * x ^ k) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have hkd : k < d := Finset.mem_range.mp hk
        rw [iterate_mul_of_ker (p.coeff k).2, iterate_pow_of_deriv_one hx d k,
          if_neg (by omega), mul_zero]
      rw [hprev, zero_add, iterate_mul_of_ker (p.coeff d).2, iterate_pow_of_deriv_one hx d d,
        if_pos le_rfl, Nat.sub_self, pow_zero, Nat.descFactorial_self,
        Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hp, iterate_zero_apply] at hDd
    have hfac_ne : (Nat.factorial d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have h0 : (p.coeff d : A) = 0 := by
      have := congr_arg (fun z : A => ((Nat.factorial d : ℂ)⁻¹) • z) hDd.symm
      simpa [smul_smul, inv_mul_cancel₀ hfac_ne] using this
    exact hcoeff_ne h0
  have hψ_surj : Function.Surjective ψ := by
    intro a
    obtain ⟨m, hm⟩ := hD a
    induction m generalizing a with
    | zero =>
      have ha0 : a = 0 := hm
      exact ⟨0, by rw [map_zero, ha0]⟩
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have hDa : D a = 0 := hm
        refine ⟨Polynomial.C ⟨a, hDa⟩, ?_⟩
        change Polynomial.aeval (R := K) (A := A) x (Polynomial.C ⟨a, hDa⟩) = a
        rw [Polynomial.aeval_C]; rfl
      · have hker : D ((D^[m]) a) = 0 := by
          rwa [← Function.iterate_succ_apply' D m a]
        let b : K := ⟨(D^[m]) a, hker⟩
        let a' : A := a - ((Nat.factorial m : ℂ)⁻¹) • ((b : A) * x ^ m)
        have hDa' : (D^[m]) a' = 0 := by
          have hsub : a' = a + (-(((Nat.factorial m : ℂ)⁻¹) • ((b : A) * x ^ m))) := sub_eq_add_neg _ _
          have hneg : ∀ y : A, (D^[m]) (-y) = -(D^[m]) y := by
            intro y
            have := iterate_smul_apply D (-1) y m
            simp only [neg_smul, one_smul] at this
            exact this
          rw [hsub, iterate_add_apply, hneg, iterate_smul_apply, iterate_mul_of_ker b.2,
            iterate_pow_of_deriv_one hx m m, if_pos le_rfl, Nat.sub_self, pow_zero,
            Nat.descFactorial_self, Algebra.smul_def, Algebra.smul_def, mul_one]
          have hfac_ne : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hmul : (algebraMap ℂ A (Nat.factorial m : ℂ)⁻¹) * ((b : A) * algebraMap ℂ A (Nat.factorial m : ℂ)) = (b : A) := by
            rw [mul_left_comm, ← map_mul, inv_mul_cancel₀ hfac_ne, map_one, mul_one]
          rw [hmul]
          exact add_neg_cancel _
        obtain ⟨q, hq⟩ := ih a' hDa'
        refine ⟨q + Polynomial.C (((Nat.factorial m : ℂ)⁻¹) • b) * Polynomial.X ^ m, ?_⟩
        rw [map_add, hq]
        have hmon : ψ (Polynomial.C (((Nat.factorial m : ℂ)⁻¹) • b) * Polynomial.X ^ m) =
            ((Nat.factorial m : ℂ)⁻¹) • ((b : A) * x ^ m) := by
          change Polynomial.aeval (R := K) (A := A) x (Polynomial.C (((Nat.factorial m : ℂ)⁻¹) • b) * Polynomial.X ^ m) = _
          rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
          change (((Nat.factorial m : ℂ)⁻¹) • (b : A)) * x ^ m = _
          rw [smul_mul_assoc]
        rw [hmon]
        simp only [a', sub_add_cancel]
  exact ⟨(AlgEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm⟩

/-- Restricting a `ℂ`-derivation `D` that commutes with `D₀` to `kerSubalgebra D₀`. -/
def restrictKer (D₀ D : Derivation ℂ A A) (hcomm : ∀ a : A, D₀ (D a) = D (D₀ a)) :
    Derivation ℂ (kerSubalgebra D₀) (kerSubalgebra D₀) where
  toFun b := ⟨D b.1, by change D₀ (D b.1) = 0; rw [hcomm, b.2, map_zero]⟩
  map_add' b₁ b₂ := Subtype.ext (map_add D b₁.1 b₂.1)
  map_smul' c b := Subtype.ext (D.map_smul c b.1)
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' b₁ b₂ := Subtype.ext (D.leibniz b₁.1 b₂.1)

lemma restrictKer_iterate (D₀ D : Derivation ℂ A A) (hcomm : ∀ a : A, D₀ (D a) = D (D₀ a))
    (b : kerSubalgebra D₀) :
    ∀ k : ℕ, (((restrictKer D₀ D hcomm)^[k]) b : A) = (D^[k]) b.1
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congr_arg D (restrictKer_iterate D₀ D hcomm b k)

/-- Multi-index iteration of `n` pairwise commuting derivations. -/
def multiIter {n : ℕ} (D : Fin n → Derivation ℂ A A) (β : Fin n → ℕ) : A → A :=
  Fin.foldl n (fun f i => (D i)^[β i] ∘ f) id

lemma multiIter_comm_step {n : ℕ} {D : Fin n → Derivation ℂ A A}
    (hcomm : ∀ i j a, D i (D j a) = D j (D i a)) (j : Fin n) (β : Fin n → ℕ) (a : A) :
    D j (multiIter D β a) = multiIter D β (D j a) := by
  unfold multiIter
  -- Prove by induction on `k ≤ n` that `Fin.foldl k` commutes with `D j`.
  have hgen : ∀ (k : ℕ) (hk : k ≤ n) (x : A),
      D j (Fin.foldl k (fun f (i : Fin k) => (D ⟨i.1, lt_of_lt_of_le i.2 hk⟩)^[β ⟨i.1, lt_of_lt_of_le i.2 hk⟩] ∘ f) id x) =
      Fin.foldl k (fun f (i : Fin k) => (D ⟨i.1, lt_of_lt_of_le i.2 hk⟩)^[β ⟨i.1, lt_of_lt_of_le i.2 hk⟩] ∘ f) id (D j x) := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk x
      rw [Fin.foldl_succ_last]
      simp only [Function.comp_apply, Fin.val_last, Fin.coe_castSucc]
      have hstep := iterate_comm_apply (hcomm j ⟨k, hk⟩) 1 (β ⟨k, hk⟩)
      simp only [Function.iterate_one] at hstep
      rw [hstep]
      exact congr_arg ((D ⟨k, hk⟩)^[β ⟨k, hk⟩]) (ih (Nat.le_of_succ_le hk) x)
  simpa using hgen n le_rfl a

lemma multiIter_update_add {n : ℕ} {D : Fin n → Derivation ℂ A A}
    (hcomm : ∀ i j a, D i (D j a) = D j (D i a)) (j : Fin n) (β : Fin n → ℕ) (a : A) :
    multiIter D (Function.update β j (β j + 1)) a = D j (multiIter D β a) := by
  unfold multiIter
  have hgen : ∀ (k : ℕ) (hk : k ≤ n) (x : A),
      Fin.foldl k (fun f (i : Fin k) =>
        (D ⟨i.1, lt_of_lt_of_le i.2 hk⟩)^[Function.update β j (β j + 1) ⟨i.1, lt_of_lt_of_le i.2 hk⟩] ∘ f) id x =
      (if j.1 < k then (D j : A → A) else id)
        (Fin.foldl k (fun f (i : Fin k) =>
          (D ⟨i.1, lt_of_lt_of_le i.2 hk⟩)^[β ⟨i.1, lt_of_lt_of_le i.2 hk⟩] ∘ f) id x) := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro hk x
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Function.comp_apply]
      have ih' := ih (Nat.le_of_succ_le hk) x
      change ((D ⟨k, hk⟩)^[Function.update β j (β j + 1) ⟨k, hk⟩])
          (Fin.foldl k (fun f (i : Fin k) =>
            (D ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)^[Function.update β j (β j + 1) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩] ∘ f) id x) =
        (if j.1 < k + 1 then (D j : A → A) else id)
          (((D ⟨k, hk⟩)^[β ⟨k, hk⟩])
            (Fin.foldl k (fun f (i : Fin k) =>
              (D ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)^[β ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩] ∘ f) id x))
      rw [ih']
      by_cases hjk : j.1 < k
      · have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h => by have : k = j.1 := congr_arg Fin.val h; omega
        rw [if_pos hjk, if_pos (by omega), Function.update_of_ne hne]
        have hstep := iterate_comm_apply (hcomm j ⟨k, hk⟩) 1 (β ⟨k, hk⟩)
        simp only [Function.iterate_one] at hstep
        exact (hstep _).symm
      · by_cases hjeq : j.1 = k
        · have heq : (⟨k, hk⟩ : Fin n) = j := Fin.ext hjeq.symm
          rw [if_neg hjk, if_pos (by omega), id_eq, heq, Function.update_self,
            Function.iterate_succ_apply']
        · have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h => by have : k = j.1 := congr_arg Fin.val h; omega
          rw [if_neg hjk, if_neg (by omega), id_eq, id_eq, Function.update_of_ne hne]
  simpa [j.2] using hgen n le_rfl a

lemma multiIter_eq_zero_of_coord_ge {n : ℕ} {D : Fin n → Derivation ℂ A A}
    (hcomm : ∀ i j a, D i (D j a) = D j (D i a)) (j : Fin n) {a : A} {M : ℕ}
    (hM : ((D j)^[M]) a = 0) {β : Fin n → ℕ} (hβ : M ≤ β j) :
    multiIter D β a = 0 := by
  have h0 : ((D j)^[β j]) a = 0 := iterate_eq_zero_of_le hM hβ
  unfold multiIter
  have hgen : ∀ (k : ℕ) (hk : k ≤ n) (x : A),
      j.1 < k → ((D j)^[β j]) x = 0 →
      Fin.foldl k (fun f (i : Fin k) =>
        (D ⟨i.1, lt_of_lt_of_le i.2 hk⟩)^[β ⟨i.1, lt_of_lt_of_le i.2 hk⟩] ∘ f) id x = 0 := by
    intro k
    induction k with
    | zero => intro _ _ hlt; omega
    | succ k ih =>
      intro hk x hlt hx
      rw [Fin.foldl_succ_last]
      simp only [Function.comp_apply]
      change ((D ⟨k, hk⟩)^[β ⟨k, hk⟩])
        (Fin.foldl k (fun f (i : Fin k) =>
          (D ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)^[β ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩] ∘ f) id x) = 0
      by_cases hjk : j.1 < k
      · rw [ih (Nat.le_of_succ_le hk) x hjk hx, iterate_zero_apply]
      · have hjeq : (⟨k, hk⟩ : Fin n) = j := Fin.ext (show k = j.1 by omega)
        rw [hjeq]
        have hpull : ∀ (m : ℕ) (hm : m ≤ n) (y : A),
            ((D j)^[β j]) (Fin.foldl m (fun f (i : Fin m) =>
              (D ⟨i.1, lt_of_lt_of_le i.2 hm⟩)^[β ⟨i.1, lt_of_lt_of_le i.2 hm⟩] ∘ f) id y) =
            Fin.foldl m (fun f (i : Fin m) =>
              (D ⟨i.1, lt_of_lt_of_le i.2 hm⟩)^[β ⟨i.1, lt_of_lt_of_le i.2 hm⟩] ∘ f) id (((D j)^[β j]) y) := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
            intro hm y
            rw [Fin.foldl_succ_last]
            simp only [Function.comp_apply, Fin.val_last, Fin.coe_castSucc]
            rw [iterate_comm_apply (hcomm j ⟨m, hm⟩)]
            exact congr_arg ((D ⟨m, hm⟩)^[β ⟨m, hm⟩]) (ihm (Nat.le_of_succ_le hm) y)
        rw [hpull k (Nat.le_of_succ_le hk) x, hx]
        clear hpull ih hjk hjeq hlt hx
        have hzero : ∀ (m : ℕ) (hm : m ≤ n),
            Fin.foldl m (fun f (i : Fin m) =>
              (D ⟨i.1, lt_of_lt_of_le i.2 hm⟩)^[β ⟨i.1, lt_of_lt_of_le i.2 hm⟩] ∘ f) id 0 = 0 := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm
            rw [Fin.foldl_succ_last]
            simp only [Function.comp_apply]
            change ((D ⟨m, hm⟩)^[β ⟨m, hm⟩]) (Fin.foldl m (fun f (i : Fin m) =>
              (D ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩)^[β ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩] ∘ f) id 0) = 0
            rw [ihm (Nat.le_of_succ_le hm), iterate_zero_apply]
        exact hzero k (Nat.le_of_succ_le hk)
  exact hgen n le_rfl a j.2 h0

/-- **Miracle Lemma**: If a nontrivial commutative `ℂ`-algebra `A` has `n` `ℂ`-linearly independent,
pairwise commuting LNDs whose common kernel is `ℂ · 1`, then `A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ`. -/
theorem algEquiv_mvPolynomial_of_comm_lnds :
    ∀ (n : ℕ) {A : Type*} [CommRing A] [Nontrivial A] [Algebra ℂ A]
      (D : Fin n → Derivation ℂ A A),
      (∀ i, IsLND (D i)) →
      (∀ i j a, D i (D j a) = D j (D i a)) →
      LinearIndependent ℂ D →
      (∀ a : A, (∀ i, D i a = 0) → ∃ c : ℂ, a = algebraMap ℂ A c) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  intro n
  induction n with
  | zero =>
    intro A _ _ _ D _ _ _ hker
    have hsurj : Function.Surjective (algebraMap ℂ A) := by
      intro a
      obtain ⟨c, hc⟩ := hker a (fun i => i.elim0)
      exact ⟨c, hc.symm⟩
    have hinj : Function.Injective (algebraMap ℂ A) := (algebraMap ℂ A).injective
    let e₁ : ℂ ≃ₐ[ℂ] A := AlgEquiv.ofBijective (Algebra.ofId ℂ A) ⟨hinj, hsurj⟩
    let e₂ : MvPolynomial (Fin 0) ℂ ≃ₐ[ℂ] ℂ := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
    exact ⟨e₁.symm.trans e₂.symm⟩
  | succ n ih =>
    intro A _ _ _ D hLND hcomm hLI hker
    classical
    -- Step 1: `D 0 ≠ 0`, so pick `a` with `D 0 a ≠ 0`, and find multi-index `β` maximizing `∑ β i`
    -- with `multiIter D β (D 0 a) ≠ 0`.
    have hD0_ne : D 0 ≠ 0 := hLI.ne_zero 0
    have hex_a : ∃ a : A, D 0 a ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hD0_ne (Derivation.ext hall)
    obtain ⟨a, ha⟩ := hex_a
    -- Bound each coordinate `β i < M i` where `(D i)^[M i] (D 0 a) = 0`.
    have hexM : ∀ i : Fin (n + 1), ∃ m : ℕ, ((D i)^[m]) (D 0 a) = 0 := fun i => hLND i (D 0 a)
    choose M hM using hexM
    let box : Finset (Fin (n + 1) → ℕ) :=
      Fintype.piFinset fun i => Finset.range (M i + 1)
    let good : Finset (Fin (n + 1) → ℕ) :=
      box.filter fun β => multiIter D β (D 0 a) ≠ 0
    have h0_mem : (fun _ => 0) ∈ good := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩
      have hzero_iter : multiIter D (fun _ => 0) (D 0 a) = D 0 a := by
        unfold multiIter
        have hgen : ∀ (k : ℕ) (hk : k ≤ n + 1) (x : A),
            Fin.foldl k (fun f (i : Fin k) => (D ⟨i.1, lt_of_lt_of_le i.2 hk⟩)^[0] ∘ f) id x = x := by
          intro k
          induction k with
          | zero => intro _ _; rfl
          | succ k ihk =>
            intro hk x
            rw [Fin.foldl_succ_last]; exact ihk (Nat.le_of_succ_le hk) x
        exact hgen (n + 1) le_rfl (D 0 a)
      rw [hzero_iter]; exact ha
    obtain ⟨β, hβ_mem, hβ_max⟩ := Finset.exists_max_image good (fun γ => ∑ i, γ i) ⟨_, h0_mem⟩
    have hβ_ne : multiIter D β (D 0 a) ≠ 0 := (Finset.mem_filter.mp hβ_mem).2
    let y : A := multiIter D β a
    let c : A := D 0 y
    have hc_eq : c = multiIter D β (D 0 a) := multiIter_comm_step hcomm 0 β a
    have hc_ne : c ≠ 0 := by rw [hc_eq]; exact hβ_ne
    have hc_ker : ∀ i : Fin (n + 1), D i c = 0 := by
      intro i
      rw [hc_eq, ← multiIter_update_add hcomm i β (D 0 a)]
      let β' := Function.update β i (β i + 1)
      by_cases hlt : β i + 1 < M i + 1
      · by_contra hne'
        have hβ'_mem : β' ∈ good := by
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, hne'⟩
          by_cases hj : j = i
          · subst hj; simp [β', Finset.mem_range, hlt]
          · simp only [β', Function.update_of_ne hj]
            exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp hβ_mem).1 j
        have hle := hβ_max β' hβ'_mem
        have hsum_gt : ∑ j, β' j = (∑ j, β j) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j => β j) (Finset.mem_univ i)]
          have heq_er : ∑ j ∈ Finset.univ.erase i, β' j = ∑ j ∈ Finset.univ.erase i, β j :=
            Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          rw [heq_er]; simp only [β', Function.update_self]; omega
        omega
      · exact multiIter_eq_zero_of_coord_ge hcomm i (hM i) (by simp only [β', Function.update_self]; omega)
    obtain ⟨lam, hlam⟩ := hker c hc_ker
    have hlam_ne : lam ≠ 0 := fun h0 => hc_ne (by rw [hlam, h0, map_zero])
    let x₀ : A := lam⁻¹ • y
    have hx₀ : D 0 x₀ = 1 := by
      change D 0 (lam⁻¹ • y) = 1
      rw [(D 0).map_smul, show D 0 y = c from rfl, hlam, Algebra.smul_def, ← map_mul,
        inv_mul_cancel₀ hlam_ne, map_one]
    -- Step 2: Slice `A ≃ₐ[ℂ] Polynomial K` where `K = kerSubalgebra (D 0)`.
    let K := kerSubalgebra (D 0)
    obtain ⟨eSlice⟩ := slice_algEquiv (hLND 0) hx₀
    -- Step 3: Restrict `D 1, ..., D n` to `K` and verify all hypotheses of IH!
    let D' : Fin n → Derivation ℂ K K :=
      fun j => restrictKer (D 0) (D j.succ) (hcomm 0 j.succ)
    have hLND' : ∀ j : Fin n, IsLND (D' j) := by
      intro j b
      obtain ⟨m, hm⟩ := hLND j.succ b.1
      exact ⟨m, Subtype.ext (by rw [restrictKer_iterate]; exact hm)⟩
    have hcomm' : ∀ i j b, D' i (D' j b) = D' j (D' i b) := by
      intro i j b; exact Subtype.ext (hcomm i.succ j.succ b.1)
    have hker' : ∀ b : K, (∀ j : Fin n, D' j b = 0) → ∃ z : ℂ, b = algebraMap ℂ K z := by
      intro b hb
      have hall : ∀ i : Fin (n + 1), D i b.1 = 0 := by
        intro i
        refine Fin.cases ?_ ?_ i
        · exact b.2
        · intro j; exact congr_arg Subtype.val (hb j)
      obtain ⟨z, hz⟩ := hker b.1 hall
      exact ⟨z, Subtype.ext hz⟩
    have hLI' : LinearIndependent ℂ D' := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let δ : Derivation ℂ A A := ∑ j : Fin n, g j • D j.succ
      have hδ_ker : ∀ b : K, δ b.1 = 0 := by
        intro b
        have h1 : (∑ j : Fin n, g j • D' j) b = 0 := by rw [hg]; rfl
        have h2 : ((∑ j : Fin n, g j • D' j) b : A) = δ b.1 := by
          rw [deriv_sum_apply, deriv_sum_apply]
          exact map_sum K.val (fun j => (g j • D' j) b) Finset.univ
        rw [← h2, h1]; rfl
      let h : A := δ x₀
      have h_ker : ∀ i : Fin (n + 1), D i h = 0 := by
        intro i
        have hδ_comm : D i (δ x₀) = δ (D i x₀) := by
          simp only [δ, deriv_sum_apply, Derivation.smul_apply, map_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [(D i).map_smul, hcomm i j.succ x₀]
        rw [show h = δ x₀ from rfl, hδ_comm]
        have hDix_ker : D 0 (D i x₀) = 0 := by rw [hcomm 0 i x₀, hx₀, (D i).map_one_eq_zero]
        exact hδ_ker ⟨D i x₀, hDix_ker⟩
      obtain ⟨c₀, hc₀⟩ := hker h h_ker
      have hdiff_zero : δ - c₀ • D 0 = 0 := by
        let Δ : Derivation ℂ A A := δ - c₀ • D 0
        have hΔ_K : ∀ b : K, Δ b.1 = 0 := by
          intro b
          change δ b.1 - c₀ • D 0 b.1 = 0
          rw [hδ_ker b, b.2, smul_zero, sub_zero]
        have hΔ_x₀ : Δ x₀ = 0 := by
          change δ x₀ - c₀ • D 0 x₀ = 0
          rw [hx₀, show δ x₀ = h from rfl, hc₀, Algebra.algebraMap_eq_smul_one, sub_self]
        apply Derivation.ext
        intro z
        change Δ z = 0
        obtain ⟨m, hm⟩ := hLND 0 z
        induction m generalizing z with
        | zero => have : z = 0 := hm; rw [this, map_zero]
        | succ m ihm =>
          by_cases hm0 : m = 0
          · subst hm0; exact hΔ_K ⟨z, hm⟩
          · have hker_z : D 0 (((D 0)^[m]) z) = 0 := by rwa [← Function.iterate_succ_apply' (D 0) m z]
            let b : K := ⟨((D 0)^[m]) z, hker_z⟩
            let z' : A := z - ((Nat.factorial m : ℂ)⁻¹) • ((b : A) * x₀ ^ m)
            have hDz' : ((D 0)^[m]) z' = 0 := by
              have hneg : ∀ w : A, ((D 0)^[m]) (-w) = -((D 0)^[m]) w := fun w => by
                have := iterate_smul_apply (D 0) (-1) w m
                simp only [neg_smul, one_smul] at this
                exact this
              rw [show z' = z + (-(((Nat.factorial m : ℂ)⁻¹) • ((b : A) * x₀ ^ m))) from sub_eq_add_neg _ _,
                iterate_add_apply, hneg, iterate_smul_apply, iterate_mul_of_ker b.2,
                iterate_pow_of_deriv_one hx₀ m m, if_pos le_rfl, Nat.sub_self, pow_zero,
                Nat.descFactorial_self, Algebra.smul_def, Algebra.smul_def, mul_one]
              have hfac_ne : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
              have hmul : (algebraMap ℂ A (Nat.factorial m : ℂ)⁻¹) *
                  ((b : A) * algebraMap ℂ A (Nat.factorial m : ℂ)) = (b : A) := by
                rw [mul_left_comm, ← map_mul, inv_mul_cancel₀ hfac_ne, map_one, mul_one]
              rw [hmul]; exact add_neg_cancel _
            have hΔ_pow : ∀ k : ℕ, Δ (x₀ ^ k) = 0 := by
              intro k
              induction k with
              | zero => rw [pow_zero]; exact Δ.map_one_eq_zero
              | succ k ihk => rw [pow_succ, Δ.leibniz, ihk, hΔ_x₀]; simp
            have hΔ_term : Δ (((Nat.factorial m : ℂ)⁻¹) • ((b : A) * x₀ ^ m)) = 0 := by
              rw [Δ.map_smul, Δ.leibniz, hΔ_K b, hΔ_pow m]; simp
            have hΔ_z' : Δ z' = 0 := ihm z' hDz'
            have hzeq : z = z' + ((Nat.factorial m : ℂ)⁻¹) • ((b : A) * x₀ ^ m) := by simp [z']
            rw [hzeq, map_add, hΔ_z', hΔ_term, add_zero]
      let g' : Fin (n + 1) → ℂ := Fin.cons (-c₀) g
      have hsum0 : ∑ i : Fin (n + 1), g' i • D i = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [g', Fin.cons_zero, Fin.cons_succ, neg_smul]
        change -(c₀ • D 0) + δ = 0
        rw [add_comm, ← sub_eq_add_neg]
        exact hdiff_zero
      have hzero := Fintype.linearIndependent_iff.mp hLI g' hsum0
      intro j
      simpa [g'] using hzero j.succ
    -- Step 4: Apply IH to `K` (`Nontrivial K` holds since `0 ≠ 1` in `A`)!
    haveI : Nontrivial K := ⟨⟨0, 1, fun h => zero_ne_one (congr_arg Subtype.val h)⟩⟩
    obtain ⟨eK⟩ := ih D' hLND' hcomm' hLI' hker'
    -- Compose `A ≃ₐ[ℂ] Polynomial K ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ) ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ`!
    let ePoly : Polynomial K ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ) :=
      Polynomial.mapAlgEquiv eK
    let eMv : Polynomial (MvPolynomial (Fin n) ℂ) ≃ₐ[ℂ] MvPolynomial (Option (Fin n)) ℂ :=
      (MvPolynomial.optionEquivLeft ℂ (Fin n)).symm
    let eFin : MvPolynomial (Option (Fin n)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
      MvPolynomial.renameEquiv ℂ (finSuccEquiv n).symm
    exact ⟨eSlice.trans (ePoly.trans (eMv.trans eFin))⟩

end SliceAndMiracle

end FX99Mod1

-- ==================== FX99_Mod2_PolyAutGroup.lean ====================

/-!
# FX99 Module 2: Group-Theoretic Anatomy of `Aut_ℂ(ℂ[x₁, ..., xₙ])`

Establishes purely elementary group-theoretic properties of `G_n = MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ`:
1. Translation subgroup `U = {x_i ↦ x_i + v_i}` and coordinate subgroups `U_i = {x_i ↦ x_i + c}`.
2. Diagonal torus `D = {x_i ↦ t_i * x_i}` and linear automorphisms `GL_n(ℂ)`.
3. **Periodicity Centralizer Theorem**: For ANY nonzero scalars `c : Fin n → ℂ` (`∀ i, c i ≠ 0`),
   an automorphism `g` commutes with the `n` single translations `transEquiv (Pi.single i (c i))`
   IF AND ONLY IF `g ∈ U`!
4. **Coordinate Centralizer Characterization**: `U_i` is an intersection of centralizers
   (`Subgroup.centralizer S_i`), uncountable, abelian, and torsion-free!
5. **Transitivity of Conjugation**: Every two non-identity elements of `U` are conjugate in `G_n`!
-/

namespace FX99Mod2

open MvPolynomial

section PolyAut

variable {n : ℕ}

/-- Translation automorphism `X i ↦ X i + C (v i)` of `MvPolynomial (Fin n) ℂ`. -/
noncomputable def transEquiv (v : Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  AlgEquiv.ofAlgHom
    (aeval (fun i => X i + C (v i)))
    (aeval (fun i => X i + C (-v i)))
    (by
      apply algHom_ext; intro i
      simp [map_add, aeval_X, aeval_C, add_assoc])
    (by
      apply algHom_ext; intro i
      simp [map_add, aeval_X, aeval_C, add_assoc])

lemma transEquiv_X (v : Fin n → ℂ) (i : Fin n) :
    transEquiv v (X i) = X i + C (v i) := by
  simp [transEquiv]

private lemma algEquiv_C (g : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (c : ℂ) :
    g (C c) = C c :=
  g.commutes c

lemma transEquiv_zero : transEquiv (0 : Fin n → ℂ) = 1 := by
  apply AlgEquiv.ext; intro p
  change aeval (fun i => X i + C (0 : ℂ)) p = p
  simp [aeval_X_left]

lemma transEquiv_add (v w : Fin n → ℂ) :
    transEquiv (v + w) = transEquiv v * transEquiv w := by
  apply AlgEquiv.ext
  have h : (transEquiv (v + w)).toAlgHom = (transEquiv v * transEquiv w).toAlgHom := by
    apply algHom_ext; intro i
    change transEquiv (v + w) (X i) = transEquiv v (transEquiv w (X i))
    rw [transEquiv_X, transEquiv_X, map_add, transEquiv_X, algEquiv_C]
    simp only [Pi.add_apply, map_add]; ring
  intro p; exact AlgHom.congr_fun h p

lemma transEquiv_injective : Function.Injective (transEquiv (n := n)) := by
  intro v w h
  funext i
  have hX := AlgEquiv.congr_fun h (X i)
  rw [transEquiv_X, transEquiv_X] at hX
  have hC : C (v i) = C (w i) := add_left_cancel hX
  exact C_injective _ _ hC

lemma transEquiv_comm (v w : Fin n → ℂ) :
    transEquiv v * transEquiv w = transEquiv w * transEquiv v := by
  rw [← transEquiv_add, ← transEquiv_add, add_comm]

lemma transEquiv_pow (v : Fin n → ℂ) :
    ∀ k : ℕ, (transEquiv v) ^ k = transEquiv ((k : ℂ) • v)
  | 0 => by simp [transEquiv_zero]
  | k + 1 => by
    rw [pow_succ, transEquiv_pow v k, ← transEquiv_add]
    congr 1; ext i; simp [add_mul]

/-- Diagonal torus automorphism `X i ↦ C (t i : ℂ) * X i`. -/
noncomputable def diagEquiv (t : Fin n → ℂˣ) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  AlgEquiv.ofAlgHom
    (aeval (fun i => C (t i : ℂ) * X i))
    (aeval (fun i => C ((t i)⁻¹ : ℂ) * X i))
    (by
      apply algHom_ext; intro i
      simp [map_mul, aeval_X, aeval_C, ← mul_assoc, ← C_mul])
    (by
      apply algHom_ext; intro i
      simp [map_mul, aeval_X, aeval_C, ← mul_assoc, ← C_mul])

lemma diagEquiv_X (t : Fin n → ℂˣ) (i : Fin n) :
    diagEquiv t (X i) = C (t i : ℂ) * X i := by
  simp [diagEquiv]

/-- Linear automorphism induced by an invertible linear equivalence `L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)`. -/
noncomputable def linEquiv (L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  AlgEquiv.ofAlgHom
    (aeval (fun i => ∑ j : Fin n, C (L (Pi.single j 1) i) * X j))
    (aeval (fun i => ∑ j : Fin n, C (L.symm (Pi.single j 1) i) * X j))
    (by
      apply algHom_ext; intro i
      simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, map_sum, map_mul, aeval_C,
        AlgHom.id_apply]
      calc ∑ j : Fin n, C (L.symm (Pi.single j 1) i) * ∑ k : Fin n, C (L (Pi.single k 1) j) * X k
          = ∑ k : Fin n, (∑ j : Fin n, C (L.symm (Pi.single j 1) i * L (Pi.single k 1) j)) * X k := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, ← C_mul]
            exact Finset.sum_comm
        _ = ∑ k : Fin n, C ((L.symm (L (Pi.single k 1))) i) * X k := by
            apply Finset.sum_congr rfl; intro k _
            congr 1
            rw [← map_sum]
            congr 1
            have hdecomp : L (Pi.single k 1) =
                ∑ j : Fin n, (L (Pi.single k 1) j) • (Pi.single j 1 : Fin n → ℂ) := by
              ext j; simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [hdecomp]
            rw [map_sum, Finset.sum_apply]
            apply Finset.sum_congr rfl; intro j _
            rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        _ = X i := by
            simp only [LinearEquiv.symm_apply_apply, Pi.single_apply]
            simp [Finset.sum_ite_eq'])
    (by
      apply algHom_ext; intro i
      simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, map_sum, map_mul, aeval_C,
        AlgHom.id_apply]
      calc ∑ j : Fin n, C (L (Pi.single j 1) i) * ∑ k : Fin n, C (L.symm (Pi.single k 1) j) * X k
          = ∑ k : Fin n, (∑ j : Fin n, C (L (Pi.single j 1) i * L.symm (Pi.single k 1) j)) * X k := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, ← C_mul]
            exact Finset.sum_comm
        _ = ∑ k : Fin n, C ((L (L.symm (Pi.single k 1))) i) * X k := by
            apply Finset.sum_congr rfl; intro k _
            congr 1
            rw [← map_sum]
            congr 1
            have hdecomp : L.symm (Pi.single k 1) =
                ∑ j : Fin n, (L.symm (Pi.single k 1) j) • (Pi.single j 1 : Fin n → ℂ) := by
              ext j; simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [hdecomp]
            rw [map_sum, Finset.sum_apply]
            apply Finset.sum_congr rfl; intro j _
            rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        _ = X i := by
            simp only [LinearEquiv.apply_symm_apply, Pi.single_apply]
            simp [Finset.sum_ite_eq'])

lemma linEquiv_conj_trans (L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ) :
    linEquiv L * transEquiv v * (linEquiv L)⁻¹ = transEquiv (L.symm v) := by
  -- Actually check on `X i` which direction `L` acts! Let's compute directly:
  -- `(linEquiv L * transEquiv v * (linEquiv L)⁻¹) (X i) = linEquiv L (transEquiv v ((linEquiv L).symm (X i)))`
  -- `= linEquiv L (∑ j, C (L.symm (e_j) i) * (X j + C (v j)))`
  -- `= X i + C (∑ j, L.symm (e_j) i * v j) = X i + C ((L.symm v) i)`!
  apply AlgEquiv.ext
  have h : (linEquiv L * transEquiv v * (linEquiv L)⁻¹).toAlgHom = (transEquiv (L.symm v)).toAlgHom := by
    apply algHom_ext; intro i
    change linEquiv L (transEquiv v ((linEquiv L).symm (X i))) = transEquiv (L.symm v) (X i)
    have hinvX : (linEquiv L).symm (X i) = ∑ j : Fin n, C (L.symm (Pi.single j 1) i) * X j := by
      simp [linEquiv]
    rw [hinvX, map_sum, map_sum]
    have hterm : ∀ j : Fin n,
        linEquiv L (transEquiv v (C (L.symm (Pi.single j 1) i) * X j)) =
        C (L.symm (Pi.single j 1) i) * linEquiv L (X j) + C (L.symm (Pi.single j 1) i * v j) := by
      intro j
      rw [map_mul, algEquiv_C, transEquiv_X, mul_add, map_add, map_mul,
        algEquiv_C, ← C_mul, algEquiv_C]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin n, C (L.symm (Pi.single j 1) i) * linEquiv L (X j) = X i := by
      have hcomp := AlgEquiv.apply_symm_apply (linEquiv L) (X i)
      rw [hinvX, map_sum] at hcomp
      simpa [map_mul, algEquiv_C] using hcomp
    have h2 : ∑ j : Fin n, (C (L.symm (Pi.single j 1) i * v j) : MvPolynomial (Fin n) ℂ) =
        C (L.symm v i) := by
      rw [← map_sum]
      congr 1
      have hv : v = ∑ j : Fin n, v j • (Pi.single j 1 : Fin n → ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl; intro j _
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h1, h2, transEquiv_X]
  intro p; exact AlgHom.congr_fun h p

/-- Translation subgroup `U ⊆ Aut_ℂ(ℂ[x₁..xₙ])`. -/
def U_set (n : ℕ) : Set (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) :=
  Set.range (transEquiv (n := n))

/-- `i`-th coordinate translation subgroup `U_i ⊆ U`. -/
def Ui_set (n : ℕ) (i : Fin n) : Set (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) :=
  {g | ∃ c : ℂ, g = transEquiv (Pi.single i c)}

/-- A multivariate polynomial over `ℂ` invariant under `X i ↦ X i + c_i` (`c_i ≠ 0`) for all `i`
is constant! -/
lemma mvPoly_eq_C_of_periodic {p : MvPolynomial (Fin n) ℂ} {c : Fin n → ℂ} (hc : ∀ i, c i ≠ 0)
    (hper : ∀ i : Fin n, transEquiv (Pi.single i (c i)) p = p) :
    ∃ a : ℂ, p = C a := by
  refine ⟨eval 0 p, ?_⟩
  -- Prove `eval x p = eval 0 p` for all `x : Fin n → ℂ`, or directly show `p - C (eval 0 p) = 0`!
  -- Actually show for every `x : Fin n → ℂ`, `eval x p = eval 0 p` by changing one coordinate at a time!
  have heval_step : ∀ (i : Fin n) (x : Fin n → ℂ) (t : ℂ),
      eval (Function.update x i t) p = eval (Function.update x i 0) p := by
    intro i x t
    -- Consider the univariate polynomial `q(T) = eval (Function.update x i T) p`!
    let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
      aeval (fun j => if j = i then Polynomial.X else Polynomial.C (x j))
    let q : Polynomial ℂ := φ p
    have hq_eval : ∀ z : ℂ, q.eval z = eval (Function.update x i z) p := by
      intro z
      have hcomp : (Polynomial.aeval z).comp φ = aeval (R := ℂ) (Function.update x i z) := by
        apply algHom_ext; intro j
        simp only [φ, AlgHom.coe_comp, Function.comp_apply, aeval_X]
        by_cases hj : j = i
        · subst hj; simp [Function.update_self]
        · simp [hj, Function.update_of_ne hj]
      have := AlgHom.congr_fun hcomp p
      simpa [q, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, aeval_def] using this
    have hper_k : ∀ k : ℕ, q.eval ((k : ℂ) * c i) = q.eval 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hq_eval, ← ih, hq_eval]
        have hstep := congr_arg (eval (Function.update x i ((k : ℂ) * c i))) (hper i)
        -- Compute `eval y (transEquiv v p) = eval (y + v) p`.
        have htrans_eval : ∀ (v y : Fin n → ℂ),
            eval y (transEquiv v p) = eval (y + v) p := by
          intro v y
          have h1 : (aeval y).comp (transEquiv v).toAlgHom = aeval (y + v) := by
            apply algHom_ext; intro j
            simp [transEquiv_X, Pi.add_apply]
          exact AlgHom.congr_fun h1 p
        rw [htrans_eval] at hstep
        have hupd : Function.update x i ((k : ℂ) * c i) + Pi.single i (c i) =
            Function.update x i (((k + 1 : ℕ) : ℂ) * c i) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [Pi.add_apply, Function.update_self, Pi.single_eq_same, add_mul]
          · simp [Pi.add_apply, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
        rw [hupd] at hstep
        exact hstep
    have hq_const : q = Polynomial.C (q.eval 0) := by
      by_contra hne
      let r := q - Polynomial.C (q.eval 0)
      have hr_ne : r ≠ 0 := sub_ne_zero.mpr hne
      have hinf : Set.Infinite {z : ℂ | r.eval z = 0} := by
        refine Set.infinite_of_injective_forall_mem
          (f := fun k : ℕ => (k : ℂ) * c i) ?_ ?_
        · intro k₁ k₂ heq
          have h1 : (k₁ : ℂ) = (k₂ : ℂ) := mul_right_cancel₀ (hc i) heq
          exact Nat.cast_injective h1
        · intro k
          simp [r, hper_k k]
      have hfin : (r.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
      have hsub : {z : ℂ | r.eval z = 0} ⊆ (r.roots.toFinset : Set ℂ) := by
        intro z hz; exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr_ne).mpr hz)
      exact hinf (hfin.subset hsub)
    rw [← hq_eval t, ← hq_eval 0]
    conv_lhs => rw [hq_const]
    rw [Polynomial.eval_C]
  -- By induction on `k ≤ n`, `eval x p = eval 0 p` for EVERY `x : Fin n → ℂ`!
  have heval_all : ∀ x : Fin n → ℂ, eval x p = eval 0 p := by
    intro x
    have hgen : ∀ (k : ℕ) (hk : k ≤ n),
        eval (fun j : Fin n => if j.1 < k then 0 else x j) p = eval x p := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        let y : Fin n → ℂ := fun j => if j.1 < k then 0 else x j
        let i : Fin n := ⟨k, hk⟩
        have hy1 : Function.update y i 0 = fun j : Fin n => if j.1 < k + 1 then 0 else x j := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [i]
          · rw [Function.update_of_ne hj]
            have hne : j.1 ≠ k := fun h => hj (Fin.ext h)
            by_cases hlt : j.1 < k
            · simp [y, hlt, Nat.lt_succ_of_lt hlt]
            · have hnot : ¬ j.1 < k + 1 := by omega
              simp [y, hlt, hnot]
        have hy2 : Function.update y i (x i) = y := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [y, i]
          · rw [Function.update_of_ne hj]
        rw [← hy1, ← heval_step i y (x i), hy2]
        exact ih (Nat.le_of_succ_le hk)
    have hn := hgen n le_rfl
    have h0 : (fun j : Fin n => if j.1 < n then (0 : ℂ) else x j) = 0 := by
      ext j; simp [j.2]
    rw [h0] at hn
    exact hn.symm
  -- Over the infinite field `ℂ`, two `MvPolynomial`s with equal evaluations everywhere are equal!
  exact MvPolynomial.funext (fun x => by rw [heval_all x, eval_C])

/-- **Periodicity Centralizer Theorem**: For ANY `c : Fin n → ℂ` with `∀ i, c i ≠ 0`,
`g` commutes with all `n` single translations `transEquiv (Pi.single i (c i))` iff `g ∈ U_set n`! -/
theorem centralizer_single_trans_eq_U {c : Fin n → ℂ} (hc : ∀ i, c i ≠ 0)
    (g : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) :
    (∀ i : Fin n, g * transEquiv (Pi.single i (c i)) = transEquiv (Pi.single i (c i)) * g) ↔
      g ∈ U_set n := by
  constructor
  · intro hcomm
    have hconst : ∀ j : Fin n, ∃ a : ℂ, g (X j) - X j = C a := by
      intro j
      apply mvPoly_eq_C_of_periodic hc
      intro i
      have hi := AlgEquiv.congr_fun (hcomm i) (X j)
      change g (transEquiv (Pi.single i (c i)) (X j)) = transEquiv (Pi.single i (c i)) (g (X j)) at hi
      rw [transEquiv_X, map_add, algEquiv_C] at hi
      rw [map_sub, transEquiv_X, ← hi]
      ring
    choose v hv using hconst
    refine ⟨v, ?_⟩
    apply AlgEquiv.ext
    have h : (transEquiv v).toAlgHom = g.toAlgHom := by
      apply algHom_ext; intro j
      change transEquiv v (X j) = g (X j)
      rw [transEquiv_X, ← hv j]
      ring
    intro p; exact AlgHom.congr_fun h p
  · rintro ⟨v, rfl⟩ i
    exact transEquiv_comm v (Pi.single i (c i))

/-- `U_i` is the intersection of `U` with the centralizer of `D_i = {diagEquiv t | t i = 1}`! -/
theorem Ui_eq_centralizer (i : Fin n)
    (g : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) :
    g ∈ Ui_set n i ↔
      (∀ j : Fin n, g * transEquiv (Pi.single j 1) = transEquiv (Pi.single j 1) * g) ∧
      (∀ t : Fin n → ℂˣ, t i = 1 → g * diagEquiv t = diagEquiv t * g) := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun j => transEquiv_comm _ _, ?_⟩
    intro t hti
    apply AlgEquiv.ext
    have h : (transEquiv (Pi.single i c) * diagEquiv t).toAlgHom =
        (diagEquiv t * transEquiv (Pi.single i c)).toAlgHom := by
      apply algHom_ext; intro j
      change transEquiv (Pi.single i c) (diagEquiv t (X j)) = diagEquiv t (transEquiv (Pi.single i c) (X j))
      rw [diagEquiv_X, map_mul, algEquiv_C, transEquiv_X, map_add, diagEquiv_X, algEquiv_C]
      by_cases hj : j = i
      · subst hj; simp [hti, Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hj]
    intro p; exact AlgHom.congr_fun h p
  · rintro ⟨hU, hD⟩
    have hmemU : g ∈ U_set n := (centralizer_single_trans_eq_U (fun _ => one_ne_zero) g).mp hU
    rcases hmemU with ⟨v, rfl⟩
    refine ⟨v i, ?_⟩
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj; simp [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj]
      -- Test with `t = Function.update 1 j (Units.mk0 (2 : ℂ) two_ne_zero)`!
      let t : Fin n → ℂˣ := Function.update (fun _ => 1) j (Units.mk0 (2 : ℂ) two_ne_zero)
      have hti : t i = 1 := by simp [t, Ne.symm hj]
      have htj : (t j : ℂ) = 2 := by simp [t]
      have hcomm := AlgEquiv.congr_fun (hD t hti) (X j)
      change transEquiv v (diagEquiv t (X j)) = diagEquiv t (transEquiv v (X j)) at hcomm
      rw [diagEquiv_X, map_mul, algEquiv_C, transEquiv_X, map_add, diagEquiv_X,
        algEquiv_C, htj] at hcomm
      have hC : (C (2 * v j) : MvPolynomial (Fin n) ℂ) = C (v j) := by
        have h1 : C (2 : ℂ) * X j + C (2 * v j) = C (2 : ℂ) * X j + C (v j) := by
          rw [C_mul, ← mul_add]; exact hcomm
        exact add_left_cancel h1
      have hv2 : 2 * v j = v j := C_injective _ _ hC
      linear_combination hv2

/-- Transitivity of conjugation on `U \ {1}` via `linEquiv`. -/
theorem U_transitive_conjugate {u₁ u₂ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ}
    (hu₁ : u₁ ∈ U_set n) (hu₂ : u₂ ∈ U_set n) (h₁ : u₁ ≠ 1) (h₂ : u₂ ≠ 1) :
    ∃ σ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ, σ * u₁ * σ⁻¹ = u₂ := by
  rcases hu₁ with ⟨v₁, rfl⟩
  rcases hu₂ with ⟨v₂, rfl⟩
  have hv₁ : v₁ ≠ 0 := fun h0 => h₁ (by rw [h0, transEquiv_zero])
  have hv₂ : v₂ ≠ 0 := fun h0 => h₂ (by rw [h0, transEquiv_zero])
  -- Construct `L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)` with `L.symm v₁ = v₂` (i.e. `L v₂ = v₁`)!
  -- Extend `{v₁}` and `{v₂}` to bases of `Fin n → ℂ`!
  classical
  have hlin1 : LinearIndependent ℂ (fun (_ : Unit) => v₁) :=
    linearIndependent_unique (fun _ => v₁) hv₁
  have hlin2 : LinearIndependent ℂ (fun (_ : Unit) => v₂) :=
    linearIndependent_unique (fun _ => v₂) hv₂
  -- Actually simpler: build a linear equivalence sending `v₂ ↦ v₁` by splitting `ℂ ∙ v₁` and `ℂ ∙ v₂`!
  obtain ⟨K₁, hK₁⟩ := Submodule.exists_isCompl (Submodule.span ℂ {v₁})
  obtain ⟨K₂, hK₂⟩ := Submodule.exists_isCompl (Submodule.span ℂ {v₂})
  have hdim1 : Module.finrank ℂ (Submodule.span ℂ {v₁}) = 1 := finrank_span_singleton hv₁
  have hdim2 : Module.finrank ℂ (Submodule.span ℂ {v₂}) = 1 := finrank_span_singleton hv₂
  have hdimK : Module.finrank ℂ K₂ = Module.finrank ℂ K₁ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hK₁
    have h2 := Submodule.finrank_add_eq_of_isCompl hK₂
    omega
  let eK : K₂ ≃ₗ[ℂ] K₁ := LinearEquiv.ofFinrankEq K₂ K₁ hdimK
  let eS : Submodule.span ℂ {v₂} ≃ₗ[ℂ] Submodule.span ℂ {v₁} :=
    (LinearEquiv.toSpanNonzeroSingleton ℂ (Fin n → ℂ) v₂ hv₂).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton ℂ (Fin n → ℂ) v₁ hv₁)
  let eProd : (Submodule.span ℂ {v₂} × K₂) ≃ₗ[ℂ] (Submodule.span ℂ {v₁} × K₁) :=
    { toFun := fun p => (eS p.1, eK p.2)
      invFun := fun p => (eS.symm p.1, eK.symm p.2)
      map_add' := fun p q => by simp
      map_smul' := fun c p => by simp
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    (Submodule.prodEquivOfIsCompl _ _ hK₂).symm.trans
      (eProd.trans (Submodule.prodEquivOfIsCompl _ _ hK₁))
  have hLv : L v₂ = v₁ := by
    have h2mem : v₂ ∈ Submodule.span ℂ {v₂} := Submodule.subset_span (Set.mem_singleton v₂)
    have h1mem : v₁ ∈ Submodule.span ℂ {v₁} := Submodule.subset_span (Set.mem_singleton v₁)
    have hprod2 : Submodule.prodEquivOfIsCompl (Submodule.span ℂ {v₂}) K₂ hK₂ (⟨v₂, h2mem⟩, 0) = v₂ := by
      simp [Submodule.prodEquivOfIsCompl]
    have hsymm : (Submodule.prodEquivOfIsCompl (Submodule.span ℂ {v₂}) K₂ hK₂).symm v₂ = (⟨v₂, h2mem⟩, 0) :=
      (Submodule.prodEquivOfIsCompl _ _ hK₂).symm_apply_eq.mpr hprod2.symm
    have heS : eS ⟨v₂, h2mem⟩ = ⟨v₁, h1mem⟩ := by
      simp only [eS, LinearEquiv.trans_apply]
      have h2eq : LinearEquiv.toSpanNonzeroSingleton ℂ (Fin n → ℂ) v₂ hv₂ (1 : ℂ) = ⟨v₂, h2mem⟩ := by
        ext; simp [LinearEquiv.toSpanNonzeroSingleton]
      have h1eq : LinearEquiv.toSpanNonzeroSingleton ℂ (Fin n → ℂ) v₁ hv₁ (1 : ℂ) = ⟨v₁, h1mem⟩ := by
        ext; simp [LinearEquiv.toSpanNonzeroSingleton]
      rw [← h2eq, LinearEquiv.symm_apply_apply, h1eq]
    simp only [L, LinearEquiv.trans_apply, hsymm, eProd, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, heS, map_zero]
    simp [Submodule.prodEquivOfIsCompl]
  refine ⟨linEquiv L, ?_⟩
  rw [linEquiv_conj_trans, L.symm_apply_eq.mpr hLv.symm]

/-- `U_i` is uncountable. -/
lemma Ui_uncountable (i : Fin n) : ¬ (Ui_set n i).Countable := by
  intro hcnt
  have hinj : Function.Injective (fun c : ℂ => transEquiv (Pi.single i c)) := by
    intro c₁ c₂ h
    have := transEquiv_injective h
    simpa [Pi.single_eq_same] using congr_fun this i
  have hmem : ∀ c : ℂ, transEquiv (Pi.single i c) ∈ Ui_set n i := fun c => ⟨c, rfl⟩
  have hpre : (Set.univ : Set ℂ).Countable := by
    have heq : (fun c : ℂ => transEquiv (Pi.single i c)) ⁻¹' Ui_set n i = Set.univ :=
      Set.eq_univ_of_forall hmem
    rw [← heq]
    exact hcnt.preimage hinj
  haveI : Countable ℂ := Set.countable_univ_iff.mp hpre
  haveI : Countable ℝ := Function.Injective.countable Complex.ofReal_injective
  exact not_countable (α := ℝ) inferInstance

/-- `U_i` is torsion-free (`g^m = 1` with `m ≥ 1` implies `g = 1`). -/
lemma Ui_torsionFree (i : Fin n) {g : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ}
    (hg : g ∈ Ui_set n i) {m : ℕ} (hm : 0 < m) (hpow : g ^ m = 1) : g = 1 := by
  rcases hg with ⟨c, rfl⟩
  rw [transEquiv_pow, ← transEquiv_zero] at hpow
  have h0 := transEquiv_injective hpow
  have hc0 : (m : ℂ) * c = 0 := by
    have := congr_fun h0 i
    simpa [Pi.single_eq_same] using this
  have hc : c = 0 := (mul_eq_zero.mp hc0).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
  rw [hc, Pi.single_zero, transEquiv_zero]

/-- Direct-product uniqueness: if `∏ i, g i = 1` with `g i ∈ U_i`, then `∀ i, g i = 1`. -/
lemma Ui_direct_prod_eq_one {g : Fin n → MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ}
    (hg : ∀ i, g i ∈ Ui_set n i)
    (hprod : Fin.foldl n (fun acc i => acc * g i) 1 = 1) :
    ∀ i : Fin n, g i = 1 := by
  choose c hc using hg
  have hfold : ∀ (k : ℕ) (hk : k ≤ n),
      Fin.foldl k (fun acc (i : Fin k) => acc * g ⟨i.1, lt_of_lt_of_le i.2 hk⟩) 1 =
      transEquiv (fun j : Fin n => if j.1 < k then c j else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (fun _ : Fin n => (0 : ℂ)) = 0 := rfl
      simp [h0, transEquiv_zero]
    | succ k ih =>
      intro hk
      rw [Fin.foldl_succ_last]
      have ih' := ih (Nat.le_of_succ_le hk)
      change Fin.foldl k (fun acc (i : Fin k) => acc * g ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) 1 *
        g ⟨k, hk⟩ = _
      rw [ih', hc ⟨k, hk⟩, ← transEquiv_add]
      congr 1
      ext j
      by_cases hj : j = ⟨k, hk⟩
      · subst hj; simp [Pi.add_apply, Pi.single_eq_same]
      · have hne : j.1 ≠ k := fun h => hj (Fin.ext h)
        rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
        by_cases hlt : j.1 < k
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hnot : ¬ j.1 < k + 1 := by omega
          simp [hlt, hnot]
  have hn := hfold n le_rfl
  rw [hprod, ← transEquiv_zero] at hn
  have hv := transEquiv_injective hn.symm
  intro i
  have hci : c i = 0 := by
    have := congr_fun hv i
    simpa [i.2] using this
  rw [hc i, hci, Pi.single_zero, transEquiv_zero]

end PolyAut

end FX99Mod2

-- ==================== FX99_Mod3_CommonKernelAndReduction.lean ====================

/-!
# FX99 Module 3: Common Kernel Theorem and Complete Reduction of `fate-x::99`

Reduces `equiv_of_aut_equiv` (`fate-x::99`, Cantat–Regeta–Xie 2023 Theorem A) completely to the
single Theorem-B statement: every uncountable, torsion-free, abelian centralizer subgroup
`H ⊆ Aut_ℂ(A)` contains a 1-parameter unipotent subgroup `t ↦ exp(t • D)` for a nonzero LND `D`.

All algebraic machinery here is 100% elementary and proved with zero `sorry`:
1. `infinite_prime_avoiding_of_not_scalar`: partial-fraction linear independence + countable `ℂ`-rank
   of `A[d₀⁻¹] ⊂ Frac(A)` gives infinitely many `c : ℂ` with a prime `P ⊂ A` containing `b - c`
   and avoiding `d₀`.
2. `fixIdeal` & minimal-prime counting: conjugate automorphisms have equinumerous minimal primes
   over their fixed-point ideals, forcing `⋂ i, ker (D i) = ℂ · 1`.
3. `equiv_of_aut_equiv_of_lnds`: applies `FX99Mod1.algEquiv_mvPolynomial_of_comm_lnds` to conclude
   `Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)`.
-/

namespace FX99Mod3

open FX99Mod1 FX99Mod2

section PartialFractionAndPrimes

/-- In a `ℂ`-domain `K`, if `b ∈ K` is not a `ℂ`-scalar, then the rational functions
`c ↦ (b - c)⁻¹` (`c : ℂ`) are `ℂ`-linearly independent in `K`! -/
lemma linearIndependent_inv_sub_scalars {K : Type*} [Field K] [Algebra ℂ K]
    {b : K} (hb : ∀ c : ℂ, b ≠ algebraMap ℂ K c) :
    LinearIndependent ℂ (fun c : ℂ => (b - algebraMap ℂ K c)⁻¹) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum c₀ hc₀
  by_contra hg0
  have hne : ∀ c : ℂ, b - algebraMap ℂ K c ≠ 0 := fun c => sub_ne_zero.mpr (hb c)
  -- Clear denominators by multiplying by `∏ d ∈ s, (b - d)`!
  let P : Polynomial ℂ :=
    ∑ c ∈ s, Polynomial.C (g c) * ∏ d ∈ s.erase c, (Polynomial.X - Polynomial.C d)
  have hP_eval_b : Polynomial.aeval b P = 0 := by
    have hmul : (∏ d ∈ s, (b - algebraMap ℂ K d)) * (∑ c ∈ s, g c • (b - algebraMap ℂ K c)⁻¹) = 0 := by
      rw [hsum, mul_zero]
    rw [Finset.mul_sum] at hmul
    have hterm : ∀ c ∈ s, (∏ d ∈ s, (b - algebraMap ℂ K d)) * (g c • (b - algebraMap ℂ K c)⁻¹) =
        algebraMap ℂ K (g c) * ∏ d ∈ s.erase c, (b - algebraMap ℂ K d) := by
      intro c hc
      rw [← Finset.mul_prod_erase s (fun d => b - algebraMap ℂ K d) hc, Algebra.smul_def]
      have h1 : (b - algebraMap ℂ K c) * (b - algebraMap ℂ K c)⁻¹ = 1 := mul_inv_cancel₀ (hne c)
      calc (b - algebraMap ℂ K c) * (∏ d ∈ s.erase c, (b - algebraMap ℂ K d)) *
            (algebraMap ℂ K (g c) * (b - algebraMap ℂ K c)⁻¹)
          = algebraMap ℂ K (g c) * (∏ d ∈ s.erase c, (b - algebraMap ℂ K d)) *
            ((b - algebraMap ℂ K c) * (b - algebraMap ℂ K c)⁻¹) := by ring
        _ = _ := by rw [h1, mul_one]
    rw [Finset.sum_congr rfl hterm] at hmul
    simpa only [P, map_sum, map_mul, Polynomial.aeval_C, map_prod, map_sub, Polynomial.aeval_X] using hmul
  -- Evaluate `P` at `c₀`: `P.eval c₀ = g c₀ * ∏_{d ∈ s.erase c₀} (c₀ - d) ≠ 0`, so `P ≠ 0`!
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hev : P.eval c₀ = 0 := by rw [hP0, Polynomial.eval_zero]
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at hev
    rw [← Finset.add_sum_erase s _ hc₀] at hev
    have hrest : ∑ c ∈ s.erase c₀, g c * ∏ d ∈ s.erase c, (c₀ - d) = 0 := by
      apply Finset.sum_eq_zero; intro c hc
      have hc0_mem : c₀ ∈ s.erase c := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hc).symm, hc₀⟩
      rw [Finset.prod_eq_zero hc0_mem (sub_self c₀), mul_zero]
    rw [hrest, add_zero] at hev
    have hprod_ne : ∏ d ∈ s.erase c₀, (c₀ - d) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun d hd => sub_ne_zero.mpr (Finset.ne_of_mem_erase hd).symm
    exact mul_ne_zero hg0 hprod_ne hev
  -- Since `ℂ` is algebraically closed, `P` splits into linear factors, forcing `b = algebraMap ℂ K r`!
  have hsplits : P.Splits (RingHom.id ℂ) := IsAlgClosed.splits P
  have hP_fac := Polynomial.eq_prod_roots_of_splits_id hsplits
  rw [hP_fac, map_mul, Polynomial.aeval_C, map_multiset_prod] at hP_eval_b
  have hlc_ne : algebraMap ℂ K P.leadingCoeff ≠ 0 :=
    map_ne_zero_iff (algebraMap ℂ K) (algebraMap ℂ K).injective |>.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  rw [Multiset.map_map] at hP_eval_b
  have hprod0 : (P.roots.map fun r => Polynomial.aeval b (Polynomial.X - Polynomial.C r)).prod = 0 :=
    (mul_eq_zero.mp hP_eval_b).resolve_left hlc_ne
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
  obtain ⟨r, _, hr⟩ := hprod0
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hr
  exact hb r hr

/-- Any finitely generated `ℂ`-subalgebra `B` has `Module.rank ℂ B ≤ Cardinal.aleph0`, so any
`ℂ`-linearly independent family in `B` has countable index type. -/
lemma countable_of_linearIndependent_finiteType {B : Type*} [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] {ι : Type*} {v : ι → B} (hv : LinearIndependent ℂ v) :
    Countable ι := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := ℂ) (A := B)
  -- Surjection `MvPolynomial S ℂ →ₐ[ℂ] B`!
  let φ : MvPolynomial S ℂ →ₐ[ℂ] B := MvPolynomial.aeval (fun s : S => (s : B))
  have hφ_surj : Function.Surjective φ := by
    intro b
    have hb : b ∈ Algebra.adjoin ℂ (S : Set B) := by rw [hS]; trivial
    have hrange : φ.range = Algebra.adjoin ℂ (S : Set B) := by
      rw [← Algebra.map_top, ← MvPolynomial.adjoin_range_X]
      rw [AlgHom.map_adjoin]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, φ, MvPolynomial.aeval_X,
        Subtype.exists, Finset.mem_coe, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
      · intro hx; exact ⟨MvPolynomial.X ⟨x, hx⟩, ⟨x, hx, rfl⟩, by simp⟩
    rw [← hrange] at hb
    exact hb
  -- `MvPolynomial S ℂ` has a countable `ℂ`-basis `S →₀ ℕ`!
  let bMv : Basis (S →₀ ℕ) ℂ (MvPolynomial S ℂ) := MvPolynomial.basisMonomials S ℂ
  have hrank_Mv : Module.rank ℂ (MvPolynomial S ℂ) ≤ Cardinal.aleph0 := by
    rw [bMv.mk_eq_rank''.symm]
    exact Cardinal.mk_le_aleph0
  have hrank_B : Module.rank ℂ B ≤ Cardinal.aleph0 :=
    le_trans (LinearMap.rank_le_of_surjective φ.toLinearMap hφ_surj) hrank_Mv
  have hmk : Cardinal.mk ι ≤ Cardinal.aleph0 := by
    have h1 := hv.cardinal_lift_le_rank
    have h2 : Cardinal.lift (Cardinal.mk ι) ≤ Cardinal.lift Cardinal.aleph0 :=
      le_trans h1 (Cardinal.lift_le.mpr hrank_B)
    simpa [Cardinal.lift_aleph0] using h2
  exact Cardinal.mk_le_aleph0_iff.mp hmk

private lemma countable_of_linearIndependent_subalgebra {K : Type*} [Field K] [Algebra ℂ K]
    (B : Subalgebra ℂ K) [Algebra.FiniteType ℂ B] {ι : Type*} (v : ι → K)
    (hv_mem : ∀ i, v i ∈ B) (hv_li : LinearIndependent ℂ v) : Countable ι := by
  let w : ι → B := fun i => ⟨v i, hv_mem i⟩
  have hw_li : LinearIndependent ℂ w := by
    rw [linearIndependent_iff'] at hv_li ⊢
    intro s g hsum i hi
    apply hv_li s g _ i hi
    have h1 := congr_arg B.val hsum
    rw [map_zero, map_sum] at h1
    simpa [w] using h1
  exact countable_of_linearIndependent_finiteType hw_li

/-- For any finite-type `ℂ`-domain `A`, non-scalar `b ∈ A`, and nonzero `d₀ ∈ A`, there are
infinitely many `c ∈ ℂ` admitting a prime ideal `P ⊂ A` with `b - c ∈ P` and `d₀ ∉ P`. -/
theorem infinite_prime_avoiding_of_not_scalar {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A]
    {b d₀ : A} (hb : ∀ c : ℂ, b ≠ algebraMap ℂ A c) (hd₀ : d₀ ≠ 0) :
    Set.Infinite {c : ℂ | ∃ P : Ideal A, P.IsPrime ∧ b - algebraMap ℂ A c ∈ P ∧ d₀ ∉ P} := by
  classical
  let K := FractionRing A
  let ιK : A →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ A K
  have hι_inj : Function.Injective ιK := IsFractionRing.injective A K
  have hbK : ∀ c : ℂ, ιK b ≠ algebraMap ℂ K c := by
    intro c h
    have h1 : ιK b = ιK (algebraMap ℂ A c) := by simpa [ιK] using h
    exact hb c (hι_inj h1)
  -- Build finitely generated subalgebra `B = A[d₀⁻¹] ⊆ K`!
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  let T : Finset K := S.image ιK ∪ {(ιK d₀)⁻¹}
  let B : Subalgebra ℂ K := Algebra.adjoin ℂ (T : Set K)
  haveI : Algebra.FiniteType ℂ B := by
    refine ⟨⟨T.attach.image fun x => ⟨x.1, Algebra.subset_adjoin x.2⟩, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ Algebra.adjoin ℂ (T : Set K) := x.2
    -- Induction on `Algebra.adjoin_induction`!
    refine Algebra.adjoin_induction (p := fun y hy => (⟨y, hy⟩ : B) ∈ Algebra.adjoin ℂ _) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Algebra.subset_adjoin (by
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
          Subtype.exists]
        exact ⟨y, hy, rfl⟩)
    · intro r; exact Subalgebra.algebraMap_mem _ r
    · intro y₁ y₂ _ _ h₁ h₂; exact Subalgebra.add_mem _ h₁ h₂
    · intro y₁ y₂ _ _ h₁ h₂; exact Subalgebra.mul_mem _ h₁ h₂
  -- `ιK` maps `A` into `B`!
  have hA_mem_B : ∀ a : A, ιK a ∈ B := by
    intro a
    have ha : a ∈ Algebra.adjoin ℂ (S : Set A) := by rw [hS]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro s hs
      exact Algebra.subset_adjoin (by
        simp only [T, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
        exact Or.inl ⟨s, hs, rfl⟩)
    · intro r
      rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem B r
    · intro x y _ _ hx hy; rw [map_add]; exact Subalgebra.add_mem B hx hy
    · intro x y _ _ hx hy; rw [map_mul]; exact Subalgebra.mul_mem B hx hy
  let toB : A →+* B :=
    { toFun := fun a => ⟨ιK a, hA_mem_B a⟩
      map_one' := Subtype.ext (map_one ιK)
      map_mul' := fun x y => Subtype.ext (map_mul ιK x y)
      map_zero' := Subtype.ext (map_zero ιK)
      map_add' := fun x y => Subtype.ext (map_add ιK x y) }
  have hd₀_unit : IsUnit (toB d₀) := by
    have hd₀K : ιK d₀ ≠ 0 := fun h => hd₀ (hι_inj (by simpa using h))
    have hinv_mem : (ιK d₀)⁻¹ ∈ B := Algebra.subset_adjoin (by simp [T])
    exact isUnit_of_mul_eq_one (toB d₀) ⟨(ιK d₀)⁻¹, hinv_mem⟩ (Subtype.ext (mul_inv_cancel₀ hd₀K))
  -- Show the set `U := {c : ℂ | IsUnit (toB (b - algebraMap ℂ A c))}` is COUNTABLE!
  let U : Set ℂ := {c : ℂ | IsUnit (toB (b - algebraMap ℂ A c))}
  have hU_cnt : U.Countable := by
    have hmem_inv : ∀ c : U, (ιK b - algebraMap ℂ K c.1)⁻¹ ∈ B := by
      intro c
      have hmul : toB (b - algebraMap ℂ A c.1) * (c.2.unit⁻¹ : Bˣ).1 = 1 := c.2.mul_val_inv
      have hmulK : (ιK b - algebraMap ℂ K c.1) * ((c.2.unit⁻¹ : Bˣ).1 : K) = 1 := by
        have h1 := congr_arg Subtype.val hmul
        change ιK (b - algebraMap ℂ A c.1) * ((c.2.unit⁻¹ : Bˣ).1 : K) = 1 at h1
        rwa [map_sub, AlgHom.commutes] at h1
      have heq : (ιK b - algebraMap ℂ K c.1)⁻¹ = ((c.2.unit⁻¹ : Bˣ).1 : K) :=
        (eq_inv_of_mul_eq_one_right hmulK).symm
      rw [heq]; exact (c.2.unit⁻¹ : Bˣ).1.2
    have hlinK := (linearIndependent_inv_sub_scalars hbK).comp (Subtype.val : U → ℂ) Subtype.val_injective
    exact countable_of_linearIndependent_subalgebra B _ hmem_inv hlinK
  -- Hence `Uᶜ` is UNCOUNTABLE, hence INFINITE!
  have hUc_inf : Uᶜ.Infinite := by
    intro hfin
    have huniv : (Set.univ : Set ℂ).Countable := by
      rw [← Set.union_compl_self U]
      exact hU_cnt.union hfin.countable
    haveI : Countable ℂ := Set.countable_univ_iff.mp huniv
    haveI : Countable ℝ := Function.Injective.countable Complex.ofReal_injective
    exact not_countable (α := ℝ) inferInstance
  -- Every `c ∈ Uᶜ` gives a prime ideal `P ⊂ A` containing `b - c` and avoiding `d₀`!
  refine hUc_inf.mono ?_
  intro c hc
  have hne_top : Ideal.span {toB (b - algebraMap ℂ A c)} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    exact hc
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hne_top
  refine ⟨M.comap toB, hM_max.isPrime.comap toB, ?_, ?_⟩
  · exact hM_le (Ideal.subset_span (Set.mem_singleton _))
  · intro hd₀P
    exact hM_max.ne_top (Ideal.eq_top_of_isUnit_mem M hd₀P hd₀_unit)

end PartialFractionAndPrimes

section CommonKernelAndReduction

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

/-- Fixed-point ideal `I(g) = ⟨g(a) - a | a ∈ A⟩` of a `ℂ`-algebra automorphism `g`. -/
def fixIdeal (g : A ≃ₐ[ℂ] A) : Ideal A :=
  Ideal.span {x : A | ∃ a : A, x = g a - a}

omit [IsDomain A] [Algebra.FiniteType ℂ A] in
lemma fixIdeal_conj (σ g : A ≃ₐ[ℂ] A) :
    fixIdeal (σ * g * σ⁻¹) = (fixIdeal g).map σ.toRingHom := by
  unfold fixIdeal
  rw [Ideal.map_span]
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨g (σ.symm a) - σ.symm a, ⟨σ.symm a, rfl⟩, ?_⟩
    change σ (g (σ.symm a) - σ.symm a) = σ (g (σ.symm a)) - a
    rw [map_sub, AlgEquiv.apply_symm_apply]
  · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
    refine ⟨σ a, ?_⟩
    change σ (g a - a) = σ (g (σ.symm (σ a))) - σ a
    rw [map_sub, AlgEquiv.symm_apply_apply]

omit [IsDomain A] [Algebra.FiniteType ℂ A] in
/-- Conjugation by `σ : A ≃ₐ[ℂ] A` induces a bijection between minimal primes of `fixIdeal g` and
minimal primes of `fixIdeal (σ * g * σ⁻¹)`. -/
lemma minimalPrimes_fixIdeal_conj_equiv (σ g : A ≃ₐ[ℂ] A) :
    Nonempty ((fixIdeal g).minimalPrimes ≃ (fixIdeal (σ * g * σ⁻¹)).minimalPrimes) := by
  rw [fixIdeal_conj]
  -- Pushing ideals forward along the ring isomorphism `σ.toRingEquiv` preserves `≤`, `IsPrime`, and `minimalPrimes`!
  have hmap_symm : ∀ I : Ideal A, (I.map σ.toRingHom).map σ.symm.toRingHom = I := fun I => by
    rw [Ideal.map_map]
    have hcomp : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id A := by ext a; exact σ.symm_apply_apply a
    rw [hcomp, Ideal.map_id]
  have hsymm_map : ∀ I : Ideal A, (I.map σ.symm.toRingHom).map σ.toRingHom = I := fun I => by
    rw [Ideal.map_map]
    have hcomp : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id A := by ext a; exact σ.apply_symm_apply a
    rw [hcomp, Ideal.map_id]
  let eI : Ideal A ≃o Ideal A :=
    { toFun := Ideal.map σ.toRingHom
      invFun := Ideal.map σ.symm.toRingHom
      left_inv := hmap_symm
      right_inv := hsymm_map
      map_rel_iff' := fun {I J} =>
        ⟨fun h => by
          have h1 : (I.map σ.toRingHom).map σ.symm.toRingHom ≤ (J.map σ.toRingHom).map σ.symm.toRingHom :=
            Ideal.map_mono h
          rwa [hmap_symm I, hmap_symm J] at h1,
         fun h => Ideal.map_mono h⟩ }
  have hmap : ∀ I : Ideal A, eI I = I.map σ.toRingHom := fun _ => rfl
  have hprime : ∀ P : Ideal A, (eI P).IsPrime ↔ P.IsPrime := by
    intro P
    have hcomap : ∀ (τ : A ≃ₐ[ℂ] A) (Q : Ideal A), Q.map τ.toRingHom = Q.comap τ.symm.toRingHom := by
      intro τ Q; ext x
      rw [Ideal.mem_comap]
      change x ∈ Q.map τ.toRingHom ↔ τ.symm x ∈ Q
      rw [Ideal.mem_map_iff_of_surjective τ.toRingHom τ.surjective]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨τ.symm x, hx, τ.apply_symm_apply x⟩
    constructor
    · intro hP
      have h1 : (eI P).comap σ.toRingHom = P := by
        have h2 := hcomap σ.symm (eI P)
        have hsymm : σ.symm.symm = σ := rfl
        rw [hsymm] at h2
        rw [← h2]; exact hmap_symm P
      rw [← h1]; exact hP.comap σ.toRingHom
    · intro hP
      rw [hmap, hcomap σ P]; exact hP.comap σ.symm.toRingHom
  refine ⟨{
    toFun := fun P => ⟨eI P.1, by
      refine ⟨⟨(hprime P.1).mpr P.2.1.1, eI.monotone P.2.1.2⟩, ?_⟩
      intro Q hQ hle
      have hQ' : eI.symm Q ∈ {J : Ideal A | J.IsPrime ∧ fixIdeal g ≤ J} := by
        refine ⟨(hprime (eI.symm Q)).mp (by simpa using hQ.1), ?_⟩
        exact (eI.le_iff_le.mp (by simpa using hQ.2))
      have hle' : eI.symm Q ≤ P.1 := eI.le_iff_le.mp (by simpa using hle)
      have hres := eI.le_iff_le.mpr (P.2.2 hQ' hle')
      simpa using hres⟩
    invFun := fun Q => ⟨eI.symm Q.1, by
      refine ⟨⟨(hprime (eI.symm Q.1)).mp (by simpa using Q.2.1.1),
        eI.le_iff_le.mp (by simpa using Q.2.1.2)⟩, ?_⟩
      intro P hP hle
      have hP' : eI P ∈ {J : Ideal A | J.IsPrime ∧ eI (fixIdeal g) ≤ J} :=
        ⟨(hprime P).mpr hP.1, eI.monotone hP.2⟩
      have hle' : eI P ≤ Q.1 := by
        have := eI.monotone hle; simpa using this
      exact eI.le_iff_le.mp (by simpa using Q.2.2 hP' hle')⟩
    left_inv := fun P => Subtype.ext (eI.symm_apply_apply P.1)
    right_inv := fun Q => Subtype.ext (eI.apply_symm_apply Q.1) }⟩

omit [IsDomain A] [Algebra.FiniteType ℂ A] in
lemma fixIdeal_expLND_le_span {D : Derivation ℂ A A} (hD : IsLND D) {f : A} (hf : D f = 0) :
    fixIdeal (expLND (f • D) (hD.smul_ker hf)) ≤ Ideal.span {f} := by
  rw [fixIdeal, Ideal.span_le]
  rintro x ⟨a, rfl⟩
  obtain ⟨m, hm⟩ := (hD.smul_ker hf) a
  have hm1 : ((f • D)^[m + 1]) a = 0 := iterate_eq_zero_of_le hm (Nat.le_succ m)
  rw [expLND_apply, expLNDFun_eq_sum_of_ge _ _ hm1, Finset.sum_range_succ']
  simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    add_sub_cancel_right]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [iterate_smul_ker_eq hf a (k + 1), pow_succ, Algebra.smul_def]
  have hmul : algebraMap ℂ A (Nat.factorial (k + 1) : ℂ)⁻¹ * (f ^ k * f * (D^[k + 1]) a) =
      (algebraMap ℂ A (Nat.factorial (k + 1) : ℂ)⁻¹ * f ^ k * (D^[k + 1]) a) * f := by ring
  rw [hmul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f))

/-- **Common Kernel + Reduction Theorem**:
If `e : Aut_ℂ(A) ≃* Aut_ℂ(ℂ[x₁..xₙ])` (`n ≥ 1`) and for every `i : Fin n` there exists a nonzero LND
`D i` whose 1-parameter subgroup `t ↦ exp(t • D i)` maps into `U_i`, then
`Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)`! -/
theorem equiv_of_aut_equiv_of_lnds {n : ℕ} (hn : n ≥ 1)
    (e : (A ≃ₐ[ℂ] A) ≃* (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (D : Fin n → Derivation ℂ A A)
    (hLND : ∀ i, IsLND (D i))
    (hne : ∀ i, D i ≠ 0)
    (hUi : ∀ (i : Fin n) (t : ℂ), e (expLND (t • D i) ((hLND i).smul_complex t)) ∈ Ui_set n i) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  -- Step 1: `D i` and `D j` commute pairwise (from `hUi` and `comm_of_expLND_smul_comm`).
  have hcomm : ∀ i j a, D i (D j a) = D j (D i a) := by
    intro i j
    apply comm_of_expLND_smul_comm (hLND i) (hLND j)
    intro t s
    apply e.injective
    rw [map_mul, map_mul]
    rcases hUi i t with ⟨ci, hci⟩
    rcases hUi j s with ⟨cj, hcj⟩
    rw [hci, hcj, transEquiv_comm]
  -- Step 2: `D` is `ℂ`-linearly independent (from `Ui_direct_prod_eq_one` + `expLND_eq_one_iff`).
  have hLI : LinearIndependent ℂ D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Prove by induction on `k ≤ n` that `exp(∑_{i < k} g i • D i) = ∏_{i < k} exp(g i • D i)`!
    have hfold : ∀ (k : ℕ) (hk : k ≤ n),
        ∃ hsum : IsLND (Fin.foldl k (fun acc (i : Fin k) => acc + g ⟨i.1, lt_of_lt_of_le i.2 hk⟩ • D ⟨i.1, lt_of_lt_of_le i.2 hk⟩) 0),
          Fin.foldl k (fun acc (i : Fin k) => acc * expLND (g ⟨i.1, lt_of_lt_of_le i.2 hk⟩ • D ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
            ((hLND _).smul_complex _)) 1 =
          expLND _ hsum := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨IsLND.zero, ?_⟩
        symm; exact (expLND_eq_one_iff IsLND.zero).mpr rfl
      | succ k ih =>
        intro hk
        obtain ⟨hsum_k, hfold_k⟩ := ih (Nat.le_of_succ_le hk)
        have hcomm_k : ∀ a : A,
            (Fin.foldl k (fun acc (i : Fin k) => acc + g ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ • D ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) 0)
              ((g ⟨k, hk⟩ • D ⟨k, hk⟩) a) =
            (g ⟨k, hk⟩ • D ⟨k, hk⟩)
              ((Fin.foldl k (fun acc (i : Fin k) => acc + g ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ • D ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) 0) a) := by
          intro a
          have hgen : ∀ (m : ℕ) (hm : m ≤ n) (x : A),
              (Fin.foldl m (fun acc (i : Fin m) => acc + g ⟨i.1, lt_of_lt_of_le i.2 hm⟩ • D ⟨i.1, lt_of_lt_of_le i.2 hm⟩) 0)
                ((g ⟨k, hk⟩ • D ⟨k, hk⟩) x) =
              (g ⟨k, hk⟩ • D ⟨k, hk⟩)
                ((Fin.foldl m (fun acc (i : Fin m) => acc + g ⟨i.1, lt_of_lt_of_le i.2 hm⟩ • D ⟨i.1, lt_of_lt_of_le i.2 hm⟩) 0) x) := by
            intro m
            induction m with
            | zero => intro _ _; simp
            | succ m ihm =>
              intro hm x
              rw [Fin.foldl_succ_last]
              simp only [Fin.coe_castSucc, Fin.val_last, Derivation.add_apply, Derivation.smul_apply,
                map_add, Derivation.map_smul]
              have h1 := ihm (Nat.le_of_succ_le hm) x
              simp only [Derivation.smul_apply, Derivation.map_smul] at h1
              rw [smul_add, h1, hcomm ⟨m, hm⟩ ⟨k, hk⟩ x, smul_comm]
          exact hgen k (Nat.le_of_succ_le hk) a
        have hstep : Fin.foldl (k + 1) (fun acc (i : Fin (k + 1)) => acc + g ⟨i.1, lt_of_lt_of_le i.2 hk⟩ • D ⟨i.1, lt_of_lt_of_le i.2 hk⟩) 0 =
            Fin.foldl k (fun acc (i : Fin k) => acc + g ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ • D ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) 0 +
            g ⟨k, hk⟩ • D ⟨k, hk⟩ := by
          rw [Fin.foldl_succ_last]; simp only [Fin.coe_castSucc, Fin.val_last]
        refine ⟨hstep.symm ▸ hsum_k.add_of_comm ((hLND ⟨k, hk⟩).smul_complex (g ⟨k, hk⟩)) hcomm_k, ?_⟩
        rw [Fin.foldl_succ_last]
        simp only [Fin.coe_castSucc, Fin.val_last]
        change (Fin.foldl k (fun acc (i : Fin k) => acc * expLND (g ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ • D ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)
            ((hLND _).smul_complex _)) 1) * expLND (g ⟨k, hk⟩ • D ⟨k, hk⟩) ((hLND ⟨k, hk⟩).smul_complex (g ⟨k, hk⟩)) = _
        rw [hfold_k, expLND_mul_of_comm _ _ hcomm_k]
        ext a; simp only [expLND_apply, hstep]
    obtain ⟨hsum_n, hfold_n⟩ := hfold n le_rfl
    -- Note `Fin.foldl n (fun acc i => acc + g i • D i) 0 = ∑ i : Fin n, g i • D i = 0`!
    have hfold_eq_sum : Fin.foldl n (fun acc (i : Fin n) => acc + g i • D i) 0 = ∑ i : Fin n, g i • D i := by
      have hgen : ∀ (k : ℕ) (hk : k ≤ n),
          Fin.foldl k (fun acc (i : Fin k) => acc + g ⟨i.1, lt_of_lt_of_le i.2 hk⟩ • D ⟨i.1, lt_of_lt_of_le i.2 hk⟩) 0 =
          ∑ i : Fin k, g ⟨i.1, lt_of_lt_of_le i.2 hk⟩ • D ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
          congr 1; exact ih (Nat.le_of_succ_le hk)
      simpa using hgen n le_rfl
    have hprod_eq1 : Fin.foldl n (fun acc i => acc * e (expLND (g i • D i) ((hLND i).smul_complex (g i)))) 1 = 1 := by
      have hmap : ∀ (k : ℕ) (hk : k ≤ n),
          Fin.foldl k (fun acc (i : Fin k) => acc * e (expLND (g ⟨i.1, lt_of_lt_of_le i.2 hk⟩ • D ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
            ((hLND _).smul_complex _))) 1 =
          e (Fin.foldl k (fun acc (i : Fin k) => acc * expLND (g ⟨i.1, lt_of_lt_of_le i.2 hk⟩ • D ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
            ((hLND _).smul_complex _)) 1) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Fin.foldl_succ_last, Fin.foldl_succ_last, map_mul]
          simp only [Fin.coe_castSucc, Fin.val_last]
          rw [ih (Nat.le_of_succ_le hk)]
      rw [hmap n le_rfl]
      change e (Fin.foldl n (fun acc (i : Fin n) => acc * expLND (g i • D i) ((hLND i).smul_complex (g i))) 1) = 1
      rw [hfold_n]
      have h1 : expLND _ hsum_n = 1 := (expLND_eq_one_iff hsum_n).mpr (by rw [hfold_eq_sum, hg])
      rw [h1, map_one]
    have hall1 := Ui_direct_prod_eq_one (fun i => hUi i (g i)) hprod_eq1
    intro i
    have hi1 : expLND (g i • D i) ((hLND i).smul_complex (g i)) = 1 :=
      e.injective (by rw [hall1 i, map_one])
    have hgiD : g i • D i = 0 := (expLND_eq_one_iff _).mp hi1
    by_contra hgi_ne
    have hDi0 : D i = 0 := by
      have := congr_arg ((g i)⁻¹ • ·) hgiD
      simpa [smul_smul, inv_mul_cancel₀ hgi_ne] using this
    exact hne i hDi0
  -- Step 3: Common kernel `⋂ i, ker (D i) = ℂ · 1`!
  have hker : ∀ b : A, (∀ i, D i b = 0) → ∃ c : ℂ, b = algebraMap ℂ A c := by
    intro b hb
    by_contra hnot
    push_neg at hnot
    -- Extract nonzero `c_i : ℂ` such that `e (expLND (D i)) = transEquiv (Pi.single i (c i))`!
    have hci_ex : ∀ i : Fin n, ∃ c : ℂ, c ≠ 0 ∧ e (expLND (D i) (hLND i)) = transEquiv (Pi.single i c) := by
      intro i
      have h1 : expLND (1 • D i) ((hLND i).smul_complex 1) = expLND (D i) (hLND i) := by
        ext a; simp only [one_smul]
      rcases hUi i 1 with ⟨c, hc⟩
      rw [h1] at hc
      refine ⟨c, ?_, hc⟩
      intro hc0
      rw [hc0, Pi.single_zero, transEquiv_zero] at hc
      have h0 : expLND (D i) (hLND i) = 1 := e.injective (by rw [hc, map_one])
      exact hne i ((expLND_eq_one_iff (hLND i)).mp h0)
    choose ci hci_ne hci_eq using hci_ex
    let i₀ : Fin n := ⟨0, hn⟩
    obtain ⟨a₀, ha₀_ne, ha₀_sq⟩ := exists_deriv_ne_zero_sq_zero (hLND i₀) (hne i₀)
    let d₀ : A := D i₀ a₀
    let g₁ : A ≃ₐ[ℂ] A := expLND (D i₀) (hLND i₀)
    -- `A` is Noetherian (`Algebra.FiniteType ℂ A`), so `(fixIdeal g₁).minimalPrimes` is FINITE!
    haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
    have hfin_min : (fixIdeal g₁).minimalPrimes.Finite := by
      rw [Ideal.minimalPrimes_eq_comap]
      exact (minimalPrimes.finite_of_isNoetherianRing (R := A ⧸ fixIdeal g₁)).image _
    let M : ℕ := hfin_min.toFinset.card
    -- Pick `M + 1` distinct `c : Fin (M + 1) → ℂ` with prime ideals `P_j` containing `b - c_j` and avoiding `d₀`!
    have hinf := infinite_prime_avoiding_of_not_scalar hnot ha₀_ne
    obtain ⟨S_c, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq (M + 1)
    let eS : Fin (M + 1) ≃ S_c := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    let cs : Fin (M + 1) → ℂ := fun j => (eS j).1
    have hcs_inj : Function.Injective cs := Subtype.val_injective.comp eS.injective
    have hP_ex : ∀ j : Fin (M + 1), ∃ P : Ideal A, P.IsPrime ∧ b - algebraMap ℂ A (cs j) ∈ P ∧ d₀ ∉ P :=
      fun j => hS_sub (eS j).2
    choose P hP_prime hP_mem hP_avoid using hP_ex
    -- Form `f = ∏ j, (b - cs j)`.
    let f : A := ∏ j : Fin (M + 1), (b - algebraMap ℂ A (cs j))
    have hf_ne : f ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hnot (cs j))
    have hf_ker : ∀ i : Fin n, D i f = 0 := by
      intro i
      have hgen : ∀ (s : Finset (Fin (M + 1))), D i (∏ j ∈ s, (b - algebraMap ℂ A (cs j))) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [(D i).map_one_eq_zero]
        | @insert j s hjs ih =>
          rw [Finset.prod_insert hjs, (D i).leibniz, ih, smul_zero, zero_add]
          have hsub0 : D i (b - algebraMap ℂ A (cs j)) = 0 := by
            rw [map_sub, hb i, Derivation.map_algebraMap, sub_self]
          rw [hsub0, smul_zero]
      exact hgen Finset.univ
    let g : A ≃ₐ[ℂ] A := expLND (f • D i₀) ((hLND i₀).smul_ker (hf_ker i₀))
    -- Show `g ≠ 1` and `e g ∈ U_set n`!
    have hg_ne : g ≠ 1 := by
      intro h1
      have hfD0 : f • D i₀ = 0 := (expLND_eq_one_iff _).mp h1
      have h0 : f * d₀ = 0 := by
        have := congr_arg (fun δ : Derivation ℂ A A => δ a₀) hfD0
        simpa [d₀] using this
      exact mul_ne_zero hf_ne ha₀_ne h0
    have heg_U : e g ∈ U_set n := by
      rw [← centralizer_single_trans_eq_U hci_ne (e g)]
      intro i
      rw [← hci_eq i, ← map_mul, ← map_mul]
      congr 1
      apply expLND_comm_of_comm
      intro a
      change f * D i₀ (D i a) = D i (f * D i₀ a)
      rw [(D i).leibniz, hf_ker i, smul_zero, add_zero, smul_eq_mul, hcomm i₀ i a]
    -- Since `e g, e g₁ ∈ U_set n \ {1}`, they are conjugate in `Aut_ℂ(ℂ[x₁..xₙ])`, so `g` and `g₁` are conjugate in `Aut_ℂ(A)`!
    have heg₁_U : e g₁ ∈ U_set n := ⟨Pi.single i₀ (ci i₀), (hci_eq i₀).symm⟩
    have heg_ne : e g ≠ 1 := fun h => hg_ne (e.injective (by rw [h, map_one]))
    have heg₁_ne : e g₁ ≠ 1 := fun h => hne i₀ ((expLND_eq_one_iff (hLND i₀)).mp (e.injective (by rw [h, map_one])))
    obtain ⟨τ, hτ⟩ := U_transitive_conjugate heg₁_U heg_U heg₁_ne heg_ne
    let σ : A ≃ₐ[ℂ] A := e.symm τ
    have hconj : σ * g₁ * σ⁻¹ = g := by
      apply e.injective
      simpa [σ] using hτ
    -- Therefore `(fixIdeal g).minimalPrimes` is finite of cardinality `M`!
    obtain ⟨eMin⟩ := minimalPrimes_fixIdeal_conj_equiv σ g₁
    rw [hconj] at eMin
    have hfin_g : (fixIdeal g).minimalPrimes.Finite := hfin_min.of_equiv _ eMin
    have hcard_g : hfin_g.toFinset.card = M := by
      haveI := hfin_min.fintype
      haveI := hfin_g.fintype
      calc hfin_g.toFinset.card = Fintype.card (fixIdeal g).minimalPrimes := by simp
        _ = Fintype.card (fixIdeal g₁).minimalPrimes := (Fintype.card_congr eMin).symm
        _ = M := by simp [M]
    -- On the other hand, construct an INJECTION `Fin (M + 1) → hfin_g.toFinset`!
    have hfd_mem : f * d₀ ∈ fixIdeal g := by
      have hsq : ((f • D i₀)^[2]) a₀ = 0 := by
        rw [iterate_smul_ker_eq (hf_ker i₀) a₀ 2, show ((D i₀)^[2]) a₀ = 0 from ha₀_sq, mul_zero]
      have hga₀ : g a₀ - a₀ = f * d₀ := by
        rw [show g = expLND (f • D i₀) ((hLND i₀).smul_ker (hf_ker i₀)) from rfl,
          expLND_apply, expLNDFun_eq_sum_of_ge _ _ hsq, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
          Function.iterate_one, Nat.factorial_one, add_sub_cancel_left]
        rfl
      rw [← hga₀]
      exact Ideal.subset_span ⟨a₀, rfl⟩
    have hQ_ex : ∀ j : Fin (M + 1), ∃ Q : Ideal A, Q ∈ (fixIdeal g).minimalPrimes ∧ Q ≤ P j := by
      intro j
      have hle : fixIdeal g ≤ P j := le_trans (fixIdeal_expLND_le_span (hLND i₀) (hf_ker i₀)) (by
        rw [Ideal.span_singleton_le_iff_mem]
        have hfac : f = (b - algebraMap ℂ A (cs j)) * ∏ l ∈ Finset.univ.erase j, (b - algebraMap ℂ A (cs l)) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
        rw [hfac]
        exact Ideal.mul_mem_right _ _ (hP_mem j))
      exact Ideal.exists_minimalPrimes_le hle
    choose Q hQ_min hQ_le using hQ_ex
    -- Show `b - cs j ∈ Q j` and `b - cs l ∉ Q j` for `l ≠ j`, hence `j ↦ Q j` is injective!
    have hQ_mem : ∀ j : Fin (M + 1), b - algebraMap ℂ A (cs j) ∈ Q j := by
      intro j
      have hfd_Q : f * d₀ ∈ Q j := (hQ_min j).1.2 hfd_mem
      have hd₀_notQ : d₀ ∉ Q j := fun h => hP_avoid j (hQ_le j h)
      have hf_Q : f ∈ Q j := ((hQ_min j).1.1.mem_or_mem hfd_Q).resolve_right hd₀_notQ
      -- Since `Q j` is prime and `∏ l, (b - cs l) ∈ Q j`, SOME factor `b - cs l ∈ Q j`!
      have hex_l : ∃ l : Fin (M + 1), b - algebraMap ℂ A (cs l) ∈ Q j := by
        have hprime_prod : ∀ (s : Finset (Fin (M + 1))),
            (∏ l ∈ s, (b - algebraMap ℂ A (cs l))) ∈ Q j → ∃ l ∈ s, b - algebraMap ℂ A (cs l) ∈ Q j := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro h1; exfalso; exact (hQ_min j).1.1.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
          | @insert l s hls ih =>
            intro hprod
            rw [Finset.prod_insert hls] at hprod
            rcases (hQ_min j).1.1.mem_or_mem hprod with hl | hs
            · exact ⟨l, Finset.mem_insert_self l s, hl⟩
            · obtain ⟨l', hl's, hl'⟩ := ih hs
              exact ⟨l', Finset.mem_insert_of_mem hl's, hl'⟩
        obtain ⟨l, _, hl⟩ := hprime_prod Finset.univ hf_Q
        exact ⟨l, hl⟩
      obtain ⟨l, hl⟩ := hex_l
      by_cases hlj : l = j
      · subst hlj; exact hl
      · exfalso
        have hlP : b - algebraMap ℂ A (cs l) ∈ P j := hQ_le j hl
        have hdiff : algebraMap ℂ A (cs j - cs l) ∈ P j := by
          have : algebraMap ℂ A (cs j - cs l) = (b - algebraMap ℂ A (cs l)) - (b - algebraMap ℂ A (cs j)) := by
            rw [map_sub]; ring
          rw [this]; exact Ideal.sub_mem _ hlP (hP_mem j)
        have hne_c : cs j - cs l ≠ 0 := sub_ne_zero.mpr (fun h => hlj (hcs_inj h.symm))
        have hunit : IsUnit (algebraMap ℂ A (cs j - cs l)) := (IsUnit.mk0 _ hne_c).map (algebraMap ℂ A)
        exact (hP_prime j).ne_top (Ideal.eq_top_of_isUnit_mem _ hdiff hunit)
    have hQ_inj : Function.Injective Q := by
      intro j₁ j₂ hQeq
      by_contra hne_j
      have h1 : b - algebraMap ℂ A (cs j₁) ∈ P j₂ := hQ_le j₂ (hQeq ▸ hQ_mem j₁)
      have h2 : b - algebraMap ℂ A (cs j₂) ∈ P j₂ := hP_mem j₂
      have hdiff : algebraMap ℂ A (cs j₂ - cs j₁) ∈ P j₂ := by
        have : algebraMap ℂ A (cs j₂ - cs j₁) = (b - algebraMap ℂ A (cs j₁)) - (b - algebraMap ℂ A (cs j₂)) := by
          rw [map_sub]; ring
        rw [this]; exact Ideal.sub_mem _ h1 h2
      have hne_c : cs j₂ - cs j₁ ≠ 0 := sub_ne_zero.mpr (fun h => hne_j (hcs_inj h.symm))
      exact (hP_prime j₂).ne_top (Ideal.eq_top_of_isUnit_mem _ hdiff ((IsUnit.mk0 _ hne_c).map (algebraMap ℂ A)))
    have hcard_le : M + 1 ≤ hfin_g.toFinset.card := by
      have hsub : Finset.univ.image Q ⊆ hfin_g.toFinset := by
        intro q hq
        rw [Finset.mem_image] at hq
        rcases hq with ⟨j, _, rfl⟩
        exact hfin_g.mem_toFinset.mpr (hQ_min j)
      calc M + 1 = (Finset.univ : Finset (Fin (M + 1))).card := by simp
        _ = (Finset.univ.image Q).card := (Finset.card_image_of_injective _ hQ_inj).symm
        _ ≤ hfin_g.toFinset.card := Finset.card_le_card hsub
    omega
  -- Step 4: Apply the Miracle Lemma!
  exact algEquiv_mvPolynomial_of_comm_lnds n D hLND hcomm hLI hker

end CommonKernelAndReduction

end FX99Mod3

-- ==================== FX99_Mod4a_MatrixClosureAndLND.lean ====================

/-!
# FX99 Module 4a: Matrix Zariski Closure, Exponential-Polynomials, and LND Extraction

Proves the purely linear-algebraic half of Theorem B for `fate-x::99`:
1. `lnd_of_poly_one_param_group`: Any non-trivial polynomial 1-parameter group
   `Φ : ℂ → (A ≃ₐ[ℂ] A)` (`Φ (t + s) = Φ t * Φ s`, polynomial in `t` on every `a ∈ A`)
   equals `t ↦ expLND (t • D)` for a unique nonzero LND `D : Derivation ℂ A A`.
2. `exp_poly_eq_zero_iff`: Linear independence of exponential-polynomials
   `∑ μ, Q_μ(k) * μ^k = 0 (∀ k : ℕ) → ∀ μ, Q_μ = 0`.
3. `torus_closed_infinite_has_two_torsion`: Any infinite Zariski-closed subgroup `T ⊆ (ℂˣ)^N`
   contains a nontrivial 2-torsion element `t ≠ 1, t^2 = 1` (via minimal-support Laurent
   polynomials and a primitive vector orthogonal to the character lattice `Λ ⊆ ℤ^N`).
4. `exists_lnd_of_finiteDim_invariant`: If an uncountable, abelian, torsion-free centralizer
   `H ⊆ Aut_ℂ(A)` contains an infinite subgroup `G ⊆ H` stabilizing a finite-dimensional
   `ℂ`-subspace `W ⊆ A` generating `A`, then there exists a nonzero LND `D : Derivation ℂ A A`
   such that `∀ t : ℂ, expLND (t • D) _ ∈ H`.
-/

namespace FX99Mod4a

open FX99Mod1

section PolyOneParamGroup

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Uniqueness of polynomial coefficients for `A`-valued polynomials over `ℂ`. -/
lemma poly_vec_coeff_unique {N : ℕ} (c : ℕ → A)
    (h0 : ∀ t : ℂ, ∑ k ∈ Finset.range N, (t ^ k) • c k = 0) :
    ∀ k < N, c k = 0 := by
  intro k hk
  by_contra hne
  let b := Basis.ofVectorSpace ℂ A
  have hrepr_ne : b.repr (c k) ≠ 0 := fun h => hne (b.repr.injective (by simpa using h))
  have hex_i : ∃ i, b.repr (c k) i ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hrepr_ne (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex_i
  let φ : A →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp b.repr.toLinearMap
  let p : Polynomial ℂ := ∑ j ∈ Finset.range N, Polynomial.C (φ (c j)) * Polynomial.X ^ j
  have hp_eval : ∀ t : ℂ, p.eval t = 0 := by
    intro t
    have h1 := congr_arg φ (h0 t)
    rw [map_sum, map_zero] at h1
    simp only [map_smul, smul_eq_mul] at h1
    rw [← h1]
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    apply Finset.sum_congr rfl; intro j _; ring
  have hp_zero : p = 0 := by
    by_contra hp0
    have hfin : (p.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have huniv : Set.univ ⊆ (p.roots.toFinset : Set ℂ) := by
      intro t _
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hp_eval t))
    exact Set.infinite_univ (hfin.subset huniv)
  have hcoeff : p.coeff k = φ (c k) := by
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range N) k, if_pos (Finset.mem_range.mpr hk)]
  rw [hp_zero, Polynomial.coeff_zero] at hcoeff
  exact hi hcoeff.symm

lemma poly_vec_eq_coeff {N : ℕ} (c₁ c₂ : ℕ → A)
    (heq : ∀ t : ℂ, ∑ k ∈ Finset.range N, (t ^ k) • c₁ k = ∑ k ∈ Finset.range N, (t ^ k) • c₂ k) :
    ∀ k < N, c₁ k = c₂ k := by
  intro k hk
  have h0 : ∀ t : ℂ, ∑ j ∈ Finset.range N, (t ^ j) • (c₁ j - c₂ j) = 0 := by
    intro t
    have h1 := sub_eq_zero.mpr (heq t)
    rw [← Finset.sum_sub_distrib] at h1
    simpa [smul_sub] using h1
  exact sub_eq_zero.mp (poly_vec_coeff_unique (fun j => c₁ j - c₂ j) h0 k hk)

/-- Any nontrivial polynomial 1-parameter group `Φ : ℂ → (A ≃ₐ[ℂ] A)` is of the form
`t ↦ expLND (t • D)` for a nonzero locally nilpotent `ℂ`-derivation `D`. -/
theorem lnd_of_poly_one_param_group
    (Φ : ℂ → (A ≃ₐ[ℂ] A))
    (h0 : Φ 0 = 1)
    (hadd : ∀ t s : ℂ, Φ (t + s) = Φ t * Φ s)
    (hne : ∃ t₀ : ℂ, Φ t₀ ≠ 1)
    (hpoly : ∀ a : A, ∃ (N : ℕ) (c : ℕ → A),
      ∀ t : ℂ, Φ t a = ∑ k ∈ Finset.range N, (t ^ k) • c k) :
    ∃ (D : Derivation ℂ A A) (hD : IsLND D),
      D ≠ 0 ∧ ∀ t : ℂ, expLND (t • D) (hD.smul_complex t) = Φ t := by
  classical
  -- Pad every polynomial representation so `N ≥ 2` and `c k = 0` for `k ≥ N`!
  have hpoly2 : ∀ a : A, ∃ (N : ℕ) (c : ℕ → A), 2 ≤ N ∧ (∀ k ≥ N, c k = 0) ∧
      ∀ t : ℂ, Φ t a = ∑ k ∈ Finset.range N, (t ^ k) • c k := by
    intro a
    obtain ⟨N, c, hc⟩ := hpoly a
    refine ⟨max N 2, fun k => if k < N then c k else 0, le_max_right N 2, ?_, ?_⟩
    · intro k hk; dsimp only; rw [if_neg (by omega)]
    · intro t
      rw [hc t]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left N 2))]
      · apply Finset.sum_congr rfl; intro k hk
        dsimp only; rw [if_pos (Finset.mem_range.mp hk)]
      · intro k _ hkn
        dsimp only; rw [if_neg (by rw [Finset.mem_range] at hkn; omega), smul_zero]
  choose deg coeff hdeg_ge hcoeff_zero hΦ_eq using hpoly2
  -- Show `coeff a k` is independent of the choice of representation (for any padded `M ≥ deg a`)!
  have hΦ_eq_ge : ∀ (a : A) (M : ℕ), deg a ≤ M →
      ∀ t : ℂ, Φ t a = ∑ k ∈ Finset.range M, (t ^ k) • coeff a k := by
    intro a M hM t
    rw [hΦ_eq a t]
    apply Finset.sum_subset (Finset.range_mono hM)
    intro k _ hkn
    rw [hcoeff_zero a k (by simpa using hkn), smul_zero]
  have hcoeff0 : ∀ a : A, coeff a 0 = a := by
    intro a
    have h := hΦ_eq a 0
    rw [h0] at h
    have hge : 1 ≤ deg a := by have := hdeg_ge a; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : deg a ≠ 0)
    rw [hm, Finset.sum_range_succ'] at h
    simp only [pow_zero, one_smul, zero_pow (Nat.succ_ne_zero _), zero_smul,
      Finset.sum_const_zero, zero_add] at h
    exact h.symm
  -- Build `D : Derivation ℂ A A` from `a ↦ coeff a 1`!
  have hD_add : ∀ a b : A, coeff (a + b) 1 = coeff a 1 + coeff b 1 := by
    intro a b
    let M := max (deg (a + b)) (max (deg a) (deg b))
    have hM2 : 1 < M := by have := hdeg_ge a; omega
    have heq : ∀ t : ℂ, ∑ k ∈ Finset.range M, (t ^ k) • coeff (a + b) k =
        ∑ k ∈ Finset.range M, (t ^ k) • (coeff a k + coeff b k) := by
      intro t
      rw [← hΦ_eq_ge (a + b) M (le_max_left _ _) t, map_add,
        hΦ_eq_ge a M (le_trans (le_max_left _ _) (le_max_right _ _)) t,
        hΦ_eq_ge b M (le_trans (le_max_right _ _) (le_max_right _ _)) t,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; rw [smul_add]
    exact poly_vec_eq_coeff _ _ heq 1 hM2
  have hD_smul : ∀ (r : ℂ) (a : A), coeff (r • a) 1 = r • coeff a 1 := by
    intro r a
    let M := max (deg (r • a)) (deg a)
    have hM2 : 1 < M := by have := hdeg_ge a; omega
    have heq : ∀ t : ℂ, ∑ k ∈ Finset.range M, (t ^ k) • coeff (r • a) k =
        ∑ k ∈ Finset.range M, (t ^ k) • (r • coeff a k) := by
      intro t
      rw [← hΦ_eq_ge (r • a) M (le_max_left _ _) t, map_smul,
        hΦ_eq_ge a M (le_max_right _ _) t, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro k _; rw [smul_comm]
    exact poly_vec_eq_coeff _ _ heq 1 hM2
  have hD_one : coeff 1 1 = 0 := by
    have heq : ∀ t : ℂ, ∑ k ∈ Finset.range (deg 1), (t ^ k) • coeff 1 k =
        ∑ k ∈ Finset.range (deg 1), (t ^ k) • (if k = 0 then (1 : A) else 0) := by
      intro t
      rw [← hΦ_eq 1 t, map_one]
      have hge := hdeg_ge 1
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : deg 1 ≠ 0)
      rw [hm, Finset.sum_range_succ']
      simp
    have h1 := poly_vec_eq_coeff _ _ heq 1 (by have := hdeg_ge 1; omega)
    simpa using h1
  have hD_leibniz : ∀ a b : A, coeff (a * b) 1 = a * coeff b 1 + b * coeff a 1 := by
    intro a b
    let M := max (deg (a * b)) (deg a + deg b)
    have hM2 : 1 < M := by have := hdeg_ge a; omega
    -- Compute coefficient of `t^k` in `(∑ i < deg a, t^i • coeff a i) * (∑ j < deg b, t^j • coeff b j)`:
    let cprod : ℕ → A := fun k => ∑ j ∈ Finset.range (k + 1), coeff a j * coeff b (k - j)
    have hprod_eq : ∀ t : ℂ, Φ t (a * b) = ∑ k ∈ Finset.range M, (t ^ k) • cprod k := by
      intro t
      rw [map_mul, hΦ_eq a t, hΦ_eq b t, Finset.sum_mul_sum]
      have hsub : ∑ p ∈ Finset.range (deg a) ×ˢ Finset.range (deg b),
            (t ^ p.1 • coeff a p.1) * (t ^ p.2 • coeff b p.2) =
          ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < M),
            (t ^ (p.1 + p.2)) • (coeff a p.1 * coeff b p.2) := by
        have hterm : ∀ p : ℕ × ℕ, (t ^ p.1 • coeff a p.1) * (t ^ p.2 • coeff b p.2) =
            (t ^ (p.1 + p.2)) • (coeff a p.1 * coeff b p.2) := fun p => by
          rw [smul_mul_smul_comm, pow_add]
        simp_rw [hterm]
        apply Finset.sum_subset
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_range] at hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro p _ hnot
          simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnot
          rcases hnot with h1 | h2
          · rw [hcoeff_zero a p.1 h1, zero_mul, smul_zero]
          · rw [hcoeff_zero b p.2 h2, mul_zero, smul_zero]
      rw [← Finset.sum_product', hsub]
      -- Regroup by antidiagonals `k = p.1 + p.2 < M`!
      have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) Finset.antidiagonal := by
        intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂; rw [Finset.mem_antidiagonal] at hp₁ hp₂
        exact hne (hp₁.symm.trans hp₂)
      have hset : (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < M) =
          (Finset.range M).biUnion Finset.antidiagonal := by
        ext ⟨i, j⟩
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal, Finset.mem_filter,
          Finset.mem_product]
        constructor
        · rintro ⟨_, hij⟩; exact ⟨i + j, hij, rfl⟩
        · rintro ⟨k, hk, hij⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hset, Finset.sum_biUnion hdisj]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => t ^ (i + j) • (coeff a i * coeff b j)),
        Finset.smul_sum]
      apply Finset.sum_congr rfl; intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel' hjk]
    have h1 := poly_vec_eq_coeff (coeff (a * b)) cprod
      (fun t => by rw [← hΦ_eq_ge (a * b) M (le_max_left _ _) t, hprod_eq t]) 1 hM2
    simp only [cprod, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      hcoeff0] at h1
    rw [h1, mul_comm (coeff a 1) b]
  let D : Derivation ℂ A A :=
    { toFun := fun a => coeff a 1
      map_add' := hD_add
      map_smul' := hD_smul
      map_one_eq_zero' := hD_one
      leibniz' := fun a b => by simpa [smul_eq_mul] using hD_leibniz a b }
  -- Now compare `t^1 s^k` in `Φ (t + s) a = Φ t (Φ s a)` to prove `D (coeff a k) = (k + 1) • coeff a (k + 1)`!
  have hstep : ∀ (a : A) (k : ℕ), D (coeff a k) = ((k + 1 : ℕ) : ℂ) • coeff a (k + 1) := by
    intro a
    -- Fix `M` big enough for `a` and all `coeff a j` (`j < deg a`)!
    let M₁ : ℕ := max (deg a) ((Finset.range (deg a)).sup fun j => deg (coeff a j))
    have hM₁_ge : ∀ j < deg a, deg (coeff a j) ≤ M₁ := fun j hj =>
      le_trans (Finset.le_sup (f := fun i => deg (coeff a i)) (Finset.mem_range.mpr hj)) (le_max_right _ _)
    have hM₁_2 : 2 ≤ M₁ := le_trans (hdeg_ge a) (le_max_left _ _)
    -- For every `s : ℂ`, compare `t^1` coefficient of `Φ (t + s) a` and `Φ t (Φ s a)`!
    have h_s : ∀ s : ℂ,
        ∑ k ∈ Finset.range (deg a), (s ^ k) • (((k + 1 : ℕ) : ℂ) • coeff a (k + 1)) =
        ∑ k ∈ Finset.range (deg a), (s ^ k) • D (coeff a k) := by
      intro s
      have ht_eq : ∀ t : ℂ,
          ∑ i ∈ Finset.range M₁, (t ^ i) •
            (∑ k ∈ Finset.range (deg a), (if i ≤ k then ((Nat.choose k i : ℂ) * s ^ (k - i)) else 0) • coeff a k) =
          ∑ i ∈ Finset.range M₁, (t ^ i) •
            (∑ k ∈ Finset.range (deg a), (s ^ k) • coeff (coeff a k) i) := by
        intro t
        have hLHS : Φ (t + s) a = ∑ i ∈ Finset.range M₁, (t ^ i) •
            (∑ k ∈ Finset.range (deg a), (if i ≤ k then ((Nat.choose k i : ℂ) * s ^ (k - i)) else 0) • coeff a k) := by
          rw [hΦ_eq a (t + s)]
          have hbin : ∀ k ∈ Finset.range (deg a),
              ((t + s) ^ k) • coeff a k =
              ∑ i ∈ Finset.range M₁, (t ^ i) • ((if i ≤ k then ((Nat.choose k i : ℂ) * s ^ (k - i)) else 0) • coeff a k) := by
            intro k hk
            have hkM : k < M₁ := lt_of_lt_of_le (Finset.mem_range.mp hk) (le_max_left _ _)
            rw [add_pow, Finset.sum_smul]
            symm
            rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hkM))]
            · apply Finset.sum_congr rfl; intro i hi
              have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [if_pos hik, smul_smul]; congr 1; ring
            · intro i _ hin
              have hnot : ¬ i ≤ k := by simpa [Finset.mem_range] using hin
              rw [if_neg hnot, zero_smul, smul_zero]
          rw [Finset.sum_congr rfl hbin, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.smul_sum]
        have hRHS : Φ t (Φ s a) = ∑ i ∈ Finset.range M₁, (t ^ i) •
            (∑ k ∈ Finset.range (deg a), (s ^ k) • coeff (coeff a k) i) := by
          rw [hΦ_eq a s, map_sum]
          have hterm : ∀ k ∈ Finset.range (deg a),
              Φ t ((s ^ k) • coeff a k) =
              ∑ i ∈ Finset.range M₁, (t ^ i) • ((s ^ k) • coeff (coeff a k) i) := by
            intro k hk
            rw [map_smul, hΦ_eq_ge (coeff a k) M₁ (hM₁_ge k (Finset.mem_range.mp hk)) t, Finset.smul_sum]
            apply Finset.sum_congr rfl; intro i _; rw [smul_comm]
          rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.smul_sum]
        rw [← hLHS, ← hRHS, hadd t s]; rfl
      have h1 := poly_vec_eq_coeff _ _ ht_eq 1 (by omega)
      -- Simplify LHS of `h1`: shift `k ↦ k + 1` using `coeff a (deg a) = 0`!
      have hL1 : ∑ k ∈ Finset.range (deg a), (if 1 ≤ k then ((Nat.choose k 1 : ℂ) * s ^ (k - 1)) else 0) • coeff a k =
          ∑ k ∈ Finset.range (deg a), (s ^ k) • (((k + 1 : ℕ) : ℂ) • coeff a (k + 1)) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hdeg_ge a; omega : deg a ≠ 0)
        conv_lhs => rw [hm, Finset.sum_range_succ']
        conv_rhs => rw [hm, Finset.sum_range_succ]
        simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, zero_smul, add_zero,
          Nat.succ_le_succ_iff, Nat.zero_le, Nat.choose_one_right, Nat.add_sub_cancel]
        have hlast : coeff a (m + 1) = 0 := hcoeff_zero a (m + 1) (by omega)
        rw [hlast, smul_zero, smul_zero, add_zero]
        apply Finset.sum_congr rfl; intro k _
        rw [smul_smul, mul_comm]
      rw [← hL1]; exact h1
    intro k
    by_cases hk : k < deg a
    · exact (poly_vec_eq_coeff _ _ h_s k hk).symm
    · have hk_ge : deg a ≤ k := Nat.le_of_not_lt hk
      rw [hcoeff_zero a k hk_ge, hcoeff_zero a (k + 1) (by omega), map_zero, smul_zero]
  -- By induction on `k`, `(D^[k]) a = (k.factorial : ℂ) • coeff a k`!
  have hiter : ∀ (a : A) (k : ℕ), (D^[k]) a = (Nat.factorial k : ℂ) • coeff a k := by
    intro a k
    induction k with
    | zero => simp [hcoeff0]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, D.map_smul, hstep a k, smul_smul,
        Nat.factorial_succ, Nat.cast_mul, mul_comm]
  have hD : IsLND D := by
    intro a
    refine ⟨deg a, ?_⟩
    rw [hiter a (deg a), hcoeff_zero a (deg a) le_rfl, smul_zero]
  have hΦ_exp : ∀ t : ℂ, expLND (t • D) (hD.smul_complex t) = Φ t := by
    intro t
    ext a
    have hkill : ((t • D)^[deg a]) a = 0 := by
      rw [iterate_smul_complex_eq, hiter a (deg a), hcoeff_zero a (deg a) le_rfl, smul_zero, smul_zero]
    rw [expLND_apply, expLNDFun_eq_sum_of_ge _ _ hkill, hΦ_eq a t]
    apply Finset.sum_congr rfl; intro k _
    rw [iterate_smul_complex_eq, hiter a k, smul_smul, smul_smul]
    congr 1
    have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfac]
  have hD_ne : D ≠ 0 := by
    intro hD0
    obtain ⟨t₀, ht₀⟩ := hne
    have h1 := hΦ_exp t₀
    have h0 : expLND (t₀ • D) (hD.smul_complex t₀) = 1 :=
      (expLND_eq_one_iff _).mpr (by rw [hD0, smul_zero])
    exact ht₀ (h1.symm.trans h0)
  exact ⟨D, hD, hD_ne, hΦ_exp⟩

end PolyOneParamGroup

section ExpPolyAndTorus

/-- **Linear independence of exponential-polynomials**:
If `∑ μ ∈ s, (Q μ).eval (k : ℂ) * μ ^ k = 0` for all `k : ℕ` (with `0 ∉ s`), then `∀ μ ∈ s, Q μ = 0`. -/
lemma exp_poly_eq_zero_of_nat_eval {s : Finset ℂ} (hs0 : (0 : ℂ) ∉ s) (Q : ℂ → Polynomial ℂ)
    (heval : ∀ k : ℕ, ∑ μ ∈ s, (Q μ).eval (k : ℂ) * μ ^ k = 0) :
    ∀ μ ∈ s, Q μ = 0 := by
  classical
  -- Induction on `s.card`!
  generalize hcard : s.card = m
  induction m generalizing s Q with
  | zero =>
    intro μ hμ; rw [Finset.card_eq_zero] at hcard; subst hcard; exact (Finset.not_mem_empty _ hμ).elim
  | succ m ih =>
    -- Pick `μ₀ ∈ s`; prove `Q μ₀ = 0` by strong induction on `d = (Q μ₀).natDegree`!
    -- Actually eliminate `μ₀` completely by applying the difference operator `Δ_{μ₀} f(k) = f(k+1) - μ₀ f(k)`
    -- `(Q μ₀).natDegree + 1` times!
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨μ₀, hμ₀⟩ := hne
    have hμ₀_ne : μ₀ ≠ 0 := fun h0 => hs0 (h0 ▸ hμ₀)
    -- Helper: shifting `P(X)` to `μ * P(X + 1) - μ₀ * P(X)`!
    let shiftOp : ℂ → Polynomial ℂ → Polynomial ℂ := fun μ P =>
      Polynomial.C μ * P.comp (Polynomial.X + 1) - Polynomial.C μ₀ * P
    have hshift_eval : ∀ (μ : ℂ) (P : Polynomial ℂ) (k : ℕ),
        (shiftOp μ P).eval (k : ℂ) * μ ^ k =
        P.eval ((k + 1 : ℕ) : ℂ) * μ ^ (k + 1) - μ₀ * (P.eval (k : ℂ) * μ ^ k) := by
      intro μ P k
      simp only [shiftOp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    -- When `μ = μ₀`, `shiftOp μ₀ P` lowers degree strictly (kills `P` in `P.natDegree + 1` steps)!
    have hshift_same_deg : ∀ P : Polynomial ℂ, P ≠ 0 →
        (shiftOp μ₀ P = 0 ∨ (shiftOp μ₀ P).natDegree < P.natDegree) := by
      intro P hP
      by_cases hd0 : P.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        simp [shiftOp]
      · right
        have hcomp_deg : (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := by
          rw [← Polynomial.C_1, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
        have hcomp_lc : (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := by
          rw [← Polynomial.C_1, Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega),
            Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
        have hle : (shiftOp μ₀ P).natDegree ≤ P.natDegree := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hcomp_deg)
          · exact Polynomial.natDegree_C_mul_le _ _
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hlc_ne : (shiftOp μ₀ P).coeff P.natDegree ≠ 0 := by
          rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
            intro h0; rw [h0, Polynomial.natDegree_zero] at heq; exact hd0 heq.symm)
        have hcoeff : (shiftOp μ₀ P).coeff P.natDegree = 0 := by
          simp only [shiftOp, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          rw [← hcomp_deg, Polynomial.coeff_natDegree, hcomp_lc, hcomp_deg, Polynomial.coeff_natDegree, sub_self]
        exact hlc_ne hcoeff
    have hshift_same_kill : ∀ (r : ℕ) (P : Polynomial ℂ), P.natDegree < r →
        ((shiftOp μ₀)^[r]) P = 0 := by
      intro r
      induction r with
      | zero => intro _ h; omega
      | succ r ihr =>
        intro P hP
        rw [Function.iterate_succ_apply]
        by_cases hP0 : P = 0
        · rw [hP0, show shiftOp μ₀ 0 = 0 by simp [shiftOp]]
          clear ihr hP hP0
          induction r with
          | zero => rfl
          | succ r ih0 => rw [Function.iterate_succ_apply, show shiftOp μ₀ 0 = 0 by simp [shiftOp], ih0]
        · rcases hshift_same_deg P hP0 with h0 | hlt
          · rw [h0]
            clear ihr hP hP0 h0
            induction r with
            | zero => rfl
            | succ r ih0 => rw [Function.iterate_succ_apply, show shiftOp μ₀ 0 = 0 by simp [shiftOp], ih0]
          · exact ihr _ (by omega)
    -- When `μ ≠ μ₀`, `shiftOp μ P = 0 → P = 0`!
    have hshift_ne_inj : ∀ {μ : ℂ}, μ ≠ μ₀ → ∀ P : Polynomial ℂ, shiftOp μ P = 0 → P = 0 := by
      intro μ hne P h0
      by_contra hP
      have hcomp_deg : (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := by
        rw [← Polynomial.C_1, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
      have hcomp_lc : (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := by
        rw [← Polynomial.C_1, Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega),
          Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
      have hcoeff : (shiftOp μ P).coeff P.natDegree = (μ - μ₀) * P.leadingCoeff := by
        simp only [shiftOp, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rw [← hcomp_deg, Polynomial.coeff_natDegree, hcomp_lc, hcomp_deg, Polynomial.coeff_natDegree]
        ring
      rw [h0, Polynomial.coeff_zero] at hcoeff
      exact mul_ne_zero (sub_ne_zero.mpr hne) (Polynomial.leadingCoeff_ne_zero.mpr hP) hcoeff.symm
    have hshift_ne_iter_inj : ∀ {μ : ℂ}, μ ≠ μ₀ → ∀ (r : ℕ) (P : Polynomial ℂ),
        ((shiftOp μ)^[r]) P = 0 → P = 0 := by
      intro μ hne r
      induction r with
      | zero => intro P h; exact h
      | succ r ihr =>
        intro P h
        rw [Function.iterate_succ_apply] at h
        exact hshift_ne_inj hne P (ihr _ h)
    -- Iterated evaluation identity: `∑ μ ∈ s, ((shiftOp μ)^[r] (Q μ)).eval k * μ^k = 0` for all `r, k`!
    have hiter_eval : ∀ (r : ℕ) (k : ℕ), ∑ μ ∈ s, (((shiftOp μ)^[r]) (Q μ)).eval (k : ℂ) * μ ^ k = 0 := by
      intro r
      induction r with
      | zero => exact heval
      | succ r ihr =>
        intro k
        have hstep : ∀ μ ∈ s, (((shiftOp μ)^[r + 1]) (Q μ)).eval (k : ℂ) * μ ^ k =
            (((shiftOp μ)^[r]) (Q μ)).eval ((k + 1 : ℕ) : ℂ) * μ ^ (k + 1) -
            μ₀ * ((((shiftOp μ)^[r]) (Q μ)).eval (k : ℂ) * μ ^ k) := fun μ _ => by
          rw [Function.iterate_succ_apply']
          exact hshift_eval μ _ k
        rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ihr (k + 1), ihr k, mul_zero, sub_self]
    -- Set `r := (Q μ₀).natDegree + 1`: `μ₀` drops out, so by IH on `s.erase μ₀`, every other `Q μ = 0`!
    let r := (Q μ₀).natDegree + 1
    have hrest_eval : ∀ k : ℕ,
        ∑ μ ∈ s.erase μ₀, (((shiftOp μ)^[r]) (Q μ)).eval (k : ℂ) * μ ^ k = 0 := by
      intro k
      have h := hiter_eval r k
      rw [← Finset.add_sum_erase s _ hμ₀, hshift_same_kill r (Q μ₀) (Nat.lt_succ_self _),
        Polynomial.eval_zero, zero_mul, zero_add] at h
      exact h
    have hcard_er : (s.erase μ₀).card = m := by
      have := Finset.card_erase_of_mem hμ₀; omega
    have hrest_zero : ∀ μ ∈ s.erase μ₀, Q μ = 0 := by
      intro μ hμ
      have h0 := ih (fun h => hs0 (Finset.mem_of_mem_erase h)) (fun ν => ((shiftOp ν)^[r]) (Q ν))
        hrest_eval hcard_er μ hμ
      exact hshift_ne_iter_inj (Finset.ne_of_mem_erase hμ) r (Q μ) h0
    -- Now `Q μ₀` is the ONLY term left in `heval`, so `(Q μ₀).eval k = 0` for all `k : ℕ`, hence `Q μ₀ = 0`!
    have hμ₀_zero : Q μ₀ = 0 := by
      have hμ₀_eval : ∀ k : ℕ, (Q μ₀).eval (k : ℂ) = 0 := by
        intro k
        have h := heval k
        rw [← Finset.add_sum_erase s _ hμ₀] at h
        have hsum0 : ∑ μ ∈ s.erase μ₀, (Q μ).eval (k : ℂ) * μ ^ k = 0 :=
          Finset.sum_eq_zero fun μ hμ => by rw [hrest_zero μ hμ, Polynomial.eval_zero, zero_mul]
        rw [hsum0, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero k hμ₀_ne)
      by_contra hne0
      have hinf : Set.Infinite {z : ℂ | (Q μ₀).eval z = 0} :=
        Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : ℂ)) Nat.cast_injective hμ₀_eval
      have hsub : {z : ℂ | (Q μ₀).eval z = 0} ⊆ ((Q μ₀).roots.toFinset : Set ℂ) := fun z hz =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne0).mpr hz)
      exact hinf ((Finset.finite_toSet _).subset hsub)
    intro μ hμ
    by_cases heq : μ = μ₀
    · rw [heq]; exact hμ₀_zero
    · exact hrest_zero μ (Finset.mem_erase.mpr ⟨heq, hμ⟩)

/-- **Torus 2-Torsion Lemma**:
Every infinite subgroup `T ⊆ (Fin N → ℂˣ)` cut out by polynomial equations in `(t_i, t_i⁻¹)`
contains a nontrivial 2-torsion element `t ∈ T` (`t ≠ 1 ∧ t * t = 1`)! -/
theorem torus_closed_infinite_has_two_torsion {N : ℕ}
    (T : Subgroup (Fin N → ℂˣ))
    (hT_inf : (T : Set (Fin N → ℂˣ)).Infinite)
    (hT_closed : ∃ (S : Set (MvPolynomial (Fin N ⊕ Fin N) ℂ)),
      ∀ t : Fin N → ℂˣ, t ∈ T ↔ ∀ p ∈ S,
        MvPolynomial.eval (Sum.elim (fun i => (t i : ℂ)) (fun i => ((t i)⁻¹ : ℂ))) p = 0) :
    ∃ t ∈ T, t ≠ 1 ∧ t * t = 1 := by
  classical
  -- Define the character lattice `Λ := {m : Fin N → ℤ | ∀ t ∈ T, ∏ i, (t i : ℂ) ^ (m i) = 1}`!
  let chi : (Fin N → ℤ) → (Fin N → ℂˣ) → ℂ := fun m t => ∏ i : Fin N, (t i : ℂ) ^ (m i)
  have hchi_mul : ∀ m t₁ t₂, chi m (t₁ * t₂) = chi m t₁ * chi m t₂ := by
    intro m t₁ t₂
    simp only [chi, Pi.mul_apply, Units.val_mul, mul_zpow, Finset.prod_mul_distrib]
  have hchi_ne : ∀ m t, chi m t ≠ 0 := fun m t =>
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero (m i) (t i).ne_zero
  -- Step 1: Any polynomial equation `p(t, t⁻¹) = 0` on `T` is equivalent to a Laurent sum `∑_{m ∈ F} c_m chi m t = 0`,
  -- and if it holds for all `t ∈ T`, then it holds for all `t` satisfying `∀ m ∈ Λ, chi m t = 1`!
  let Λ : Set (Fin N → ℤ) := {m | ∀ t ∈ T, chi m t = 1}
  have hT_eq_ker : ∀ t : Fin N → ℂˣ, (∀ m ∈ Λ, chi m t = 1) → t ∈ T := by
    intro t ht
    obtain ⟨S, hS⟩ := hT_closed
    rw [hS t]
    intro p hp
    -- Express `MvPolynomial.eval (Sum.elim t t⁻¹) p` as a finite Laurent sum `∑ m ∈ F, c m * chi m t`!
    let toExp : ((Fin N ⊕ Fin N) →₀ ℕ) → (Fin N → ℤ) :=
      fun e i => (e (Sum.inl i) : ℤ) - (e (Sum.inr i) : ℤ)
    have hmon_eq : ∀ (e : (Fin N ⊕ Fin N) →₀ ℕ) (u : Fin N → ℂˣ),
        (∏ x : Fin N ⊕ Fin N, Sum.elim (fun i => (u i : ℂ)) (fun i => ((u i)⁻¹ : ℂ)) x ^ e x) =
        chi (toExp e) u := by
      intro e u
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Units.val_inv_eq_inv_val, inv_pow, chi, toExp,
        ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      rw [zpow_sub₀ (u i).ne_zero, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    let F : Finset (Fin N → ℤ) := p.support.image toExp
    let c : (Fin N → ℤ) → ℂ := fun m =>
      ∑ e ∈ p.support.filter (fun e => toExp e = m), p.coeff e
    have hp_laurent : ∀ u : Fin N → ℂˣ,
        MvPolynomial.eval (Sum.elim (fun i => (u i : ℂ)) (fun i => ((u i)⁻¹ : ℂ))) p =
        ∑ m ∈ F, c m * chi m u := by
      intro u
      rw [MvPolynomial.eval_eq']
      have hterm : ∀ e ∈ p.support, MvPolynomial.coeff e p *
          (∏ x : Fin N ⊕ Fin N, Sum.elim (fun i => (u i : ℂ)) (fun i => ((u i)⁻¹ : ℂ)) x ^ e x) =
          MvPolynomial.coeff e p * chi (toExp e) u := fun e _ => by rw [hmon_eq e u]
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.sum_fiberwise_of_maps_to (g := toExp) (t := F) (fun e he => Finset.mem_image_of_mem _ he)]
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro e he
      rw [(Finset.mem_filter.mp he).2]
    rw [hp_laurent t]
    have hvanish : ∀ u ∈ T, ∑ m ∈ F, c m * chi m u = 0 := fun u hu => by
      rw [← hp_laurent u]; exact (hS u).mp hu p hp
    -- Prove by strong induction on `F.card` that ANY `∑ m ∈ F, c m * chi m u = 0 (∀ u ∈ T)` implies `∑ m ∈ F, c m * chi m t = 0`!
    suffices ∀ (k : ℕ) (F' : Finset (Fin N → ℤ)) (c' : (Fin N → ℤ) → ℂ), F'.card = k →
        (∀ u ∈ T, ∑ m ∈ F', c' m * chi m u = 0) → ∑ m ∈ F', c' m * chi m t = 0 by
      exact this F.card F c rfl hvanish
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro F c hF hvanish
      by_cases hne : ∃ m ∈ F, c m ≠ 0
      · obtain ⟨m₀, hm₀F, hc₀⟩ := hne
        -- Check whether for ALL `m ∈ F` with `c m ≠ 0`, `m - m₀ ∈ Λ`!
        by_cases hall : ∀ m ∈ F, c m ≠ 0 → m - m₀ ∈ Λ
        · -- Then `chi m t = chi m₀ t` for every nonzero term, AND `∑ c m = 0` (evaluate `hvanish` at `u = 1 ∈ T`)!
          have hsum0 : ∑ m ∈ F, c m = 0 := by
            have := hvanish 1 T.one_mem
            simpa [chi] using this
          have hterm : ∀ m ∈ F, c m * chi m t = c m * chi m₀ t := by
            intro m hm
            by_cases hcm : c m = 0
            · simp [hcm]
            · have hdiff : chi (m - m₀) t = 1 := ht (m - m₀) (hall m hm hcm)
              have hrel : chi m t = chi (m - m₀) t * chi m₀ t := by
                simp only [chi, Pi.sub_apply, ← Finset.prod_mul_distrib]
                apply Finset.prod_congr rfl; intro i _
                rw [← zpow_add₀ (t i).ne_zero, sub_add_cancel]
              rw [hrel, hdiff, one_mul]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum0, zero_mul]
        · -- Otherwise some `m₁ ∈ F` has `c m₁ ≠ 0` and `∃ s ∈ T, chi (m₁ - m₀) s ≠ 1`!
          push_neg at hall
          obtain ⟨m₁, hm₁F, hc₁, hm₁_notΛ⟩ := hall
          simp only [Λ, Set.mem_setOf_eq, not_forall] at hm₁_notΛ
          obtain ⟨s, hsT, hs_ne1⟩ := hm₁_notΛ
          -- Subtract `chi m₀ s * (sum at u)` from `(sum at s * u)` to eliminate `m₀`, shrinking `F.card`!
          let F' := F.erase m₀
          let c' : (Fin N → ℤ) → ℂ := fun m => c m * (chi m s - chi m₀ s)
          have hvanish' : ∀ u ∈ T, ∑ m ∈ F', c' m * chi m u = 0 := by
            intro u hu
            have h1 := hvanish (s * u) (T.mul_mem hsT hu)
            have h2 := hvanish u hu
            have hsub : (∑ m ∈ F, c m * chi m (s * u)) - chi m₀ s * (∑ m ∈ F, c m * chi m u) = 0 := by
              rw [h1, h2, mul_zero, sub_zero]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at hsub
            rw [← Finset.add_sum_erase F _ hm₀F] at hsub
            have h0term : c m₀ * chi m₀ (s * u) - chi m₀ s * (c m₀ * chi m₀ u) = 0 := by
              rw [hchi_mul]; ring
            rw [h0term, zero_add] at hsub
            rw [← hsub]
            apply Finset.sum_congr rfl; intro m _
            rw [hchi_mul]; simp only [c']; ring
          have hcard' : F'.card < k := by
            have := Finset.card_erase_lt_of_mem hm₀F; exact hF ▸ this
          have ht' := ih F'.card hcard' F' c' rfl hvanish'
          -- Wait: we only eliminated `m₀`, giving `∑ c m * (chi m s - chi m₀ s) * chi m t = 0`, which is
          -- `∑ c m * chi m (s * t) = chi m₀ s * ∑ c m * chi m t`! Even better: eliminate `m₁` too or just note
          -- we can ALSO apply IH directly to `c_new(m) = c(m) * (chi m s - chi m₁ s)`? Wait: `ht'` gives `c' m = 0`?
          -- NO! Just apply `ih` to `(c m * chi m s - chi m₀ s * c m)` AND ALSO eliminate `m₁` via
          -- `c'' m = c m * (chi m s - chi m₁ s)`! Wait: `∑ c m * chi m t` appears in:
          -- `∑ c m * chi m (s * t) = chi m₀ s * ∑ c m * chi m t` (from `ht'`)
          -- AND `∑ c m * chi m (s * t) = chi m₁ s * ∑ c m * chi m t` (from eliminating `m₁`!)!
          -- Subtracting: `(chi m₀ s - chi m₁ s) * ∑ c m * chi m t = 0`! Since `chi (m₁ - m₀) s ≠ 1`, `chi m₀ s ≠ chi m₁ s`,
          -- SO `∑ c m * chi m t = 0`!! GENIUS!!
          let F'' := F.erase m₁
          let c'' : (Fin N → ℤ) → ℂ := fun m => c m * (chi m s - chi m₁ s)
          have hvanish'' : ∀ u ∈ T, ∑ m ∈ F'', c'' m * chi m u = 0 := by
            intro u hu
            have h1 := hvanish (s * u) (T.mul_mem hsT hu)
            have h2 := hvanish u hu
            have hsub : (∑ m ∈ F, c m * chi m (s * u)) - chi m₁ s * (∑ m ∈ F, c m * chi m u) = 0 := by
              rw [h1, h2, mul_zero, sub_zero]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at hsub
            rw [← Finset.add_sum_erase F _ hm₁F] at hsub
            have h1term : c m₁ * chi m₁ (s * u) - chi m₁ s * (c m₁ * chi m₁ u) = 0 := by
              rw [hchi_mul]; ring
            rw [h1term, zero_add] at hsub
            rw [← hsub]
            apply Finset.sum_congr rfl; intro m _
            rw [hchi_mul]; simp only [c'']; ring
          have hcard'' : F''.card < k := by
            have := Finset.card_erase_lt_of_mem hm₁F; exact hF ▸ this
          have ht'' := ih F''.card hcard'' F'' c'' rfl hvanish''
          -- Combine `ht'` and `ht''`!
          have heq' : ∑ m ∈ F, c m * (chi m s - chi m₀ s) * chi m t = 0 := by
            rw [← Finset.add_sum_erase F _ hm₀F, sub_self, mul_zero, zero_mul, zero_add]; exact ht'
          have heq'' : ∑ m ∈ F, c m * (chi m s - chi m₁ s) * chi m t = 0 := by
            rw [← Finset.add_sum_erase F _ hm₁F, sub_self, mul_zero, zero_mul, zero_add]; exact ht''
          have hdiff : (chi m₁ s - chi m₀ s) * (∑ m ∈ F, c m * chi m t) = 0 := by
            have hsub := sub_eq_zero.mpr (heq'.trans heq''.symm)
            rw [← Finset.sum_sub_distrib] at hsub
            rw [Finset.mul_sum, ← hsub]
            apply Finset.sum_congr rfl; intro m _; ring
          have hne_chi : chi m₁ s - chi m₀ s ≠ 0 := by
            intro h0
            have h1 : chi m₁ s = chi m₀ s := sub_eq_zero.mp h0
            have hrel : chi m₁ s = chi (m₁ - m₀) s * chi m₀ s := by
              simp only [chi, Pi.sub_apply, ← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl; intro i _
              rw [← zpow_add₀ (s i).ne_zero, sub_add_cancel]
            rw [hrel] at h1
            exact hs_ne1 (mul_right_cancel₀ (hchi_ne m₀ s) (by simpa using h1))
          exact (mul_eq_zero.mp hdiff).resolve_left hne_chi
      · push_neg at hne
        exact Finset.sum_eq_zero fun m hm => by rw [hne m hm, zero_mul]
  -- Step 2: `Λ` is a subgroup of `Fin N → ℤ` of rank `< N` (since `T` is infinite)!
  -- Embed `Λ` into `Fin N → ℚ`: its `ℚ`-span `V := Submodule.span ℚ (toQ '' Λ)` has `finrank ℚ V < N`!
  let toQ : (Fin N → ℤ) → (Fin N → ℚ) := fun m i => (m i : ℚ)
  let V : Submodule ℚ (Fin N → ℚ) := Submodule.span ℚ (toQ '' Λ)
  have hV_lt : Module.finrank ℚ V < N := by
    by_contra hge
    have hV_top : V = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hle : Module.finrank ℚ V ≤ N := by
        simpa [Module.finrank_pi] using Submodule.finrank_le V
      simpa [Module.finrank_pi] using le_antisymm hle (not_lt.mp hge)
    -- Every standard basis vector `e_i` lies in `V = span ℚ (toQ '' Λ)`, so `∃ M_i > 0, M_i • e_i ∈ Λ`!
    have hΛ_add : ∀ m₁ ∈ Λ, ∀ m₂ ∈ Λ, m₁ + m₂ ∈ Λ := by
      intro m₁ hm₁ m₂ hm₂ u hu
      have : chi (m₁ + m₂) u = chi m₁ u * chi m₂ u := by
        simp only [chi, Pi.add_apply, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _; exact zpow_add₀ (u i).ne_zero (m₁ i) (m₂ i)
      rw [this, hm₁ u hu, hm₂ u hu, mul_one]
    have hΛ_neg : ∀ m ∈ Λ, -m ∈ Λ := by
      intro m hm u hu
      have : chi (-m) u = (chi m u)⁻¹ := by
        simp only [chi, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]
      rw [this, hm u hu, inv_one]
    have hΛ_zsmul : ∀ (k : ℤ) (m : Fin N → ℤ), m ∈ Λ → k • m ∈ Λ := by
      intro k m hm u hu
      have : chi (k • m) u = (chi m u) ^ k := by
        simp only [chi, Pi.smul_apply, smul_eq_mul, mul_comm k, zpow_mul, Finset.prod_zpow]
      rw [this, hm u hu, one_zpow]
    have hex_M : ∀ i : Fin N, ∃ M : ℕ, 0 < M ∧ Pi.single i (M : ℤ) ∈ Λ := by
      intro i
      have hiV : (Pi.single i (1 : ℚ) : Fin N → ℚ) ∈ V := by rw [hV_top]; trivial
      rw [Finsupp.mem_span_image_iff_linearCombination] at hiV
      obtain ⟨l, hl_supp, hl_eq⟩ := hiV
      let D : ℕ := ∏ m ∈ l.support, (l m).den
      have hD_pos : 0 < D := Finset.prod_pos fun m _ => (l m).pos
      refine ⟨D, hD_pos, ?_⟩
      -- Show `Pi.single i (D : ℤ) = ∑ m ∈ l.support, ((D : ℚ) * l m).num • m` (or integer multiple)!
      have hdiv : ∀ m ∈ l.support, ∃ q : ℤ, (D : ℚ) * l m = (q : ℚ) := by
        intro m hm
        have hdvd : (l m).den ∣ D := Finset.dvd_prod_of_mem (fun x => (l x).den) hm
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨(k : ℤ) * (l m).num, ?_⟩
        rw [hk, Nat.cast_mul, mul_assoc, mul_comm (k : ℚ) (l m), ← mul_assoc, mul_comm ((l m).den : ℚ),
          Rat.mul_den_eq_num]
        push_cast; ring
      choose q hq using hdiv
      have hsum_eq : (Pi.single i (D : ℤ) : Fin N → ℤ) =
          ∑ m ∈ l.support, (if hm : m ∈ l.support then q m hm else 0) • m := by
        ext j
        have hQ : (((Pi.single i (D : ℤ) : Fin N → ℤ) j : ℤ) : ℚ) =
            (((∑ m ∈ l.support, (if hm : m ∈ l.support then q m hm else 0) • m) j : ℤ) : ℚ) := by
          have hl_j := congr_fun hl_eq j
          simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, toQ] at hl_j
          have h1 : (D : ℚ) * ((Pi.single i (1 : ℚ) : Fin N → ℚ) j) = ∑ m ∈ l.support, ((D : ℚ) * l m) * (m j : ℚ) := by
            rw [← hl_j, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _; ring
          have hL : (((Pi.single i (D : ℤ) : Fin N → ℤ) j : ℤ) : ℚ) = (D : ℚ) * ((Pi.single i (1 : ℚ) : Fin N → ℚ) j) := by
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj]
          rw [hL, h1, Finset.sum_apply, Int.cast_sum]
          apply Finset.sum_congr rfl; intro m hm
          rw [dif_pos hm, Pi.smul_apply, smul_eq_mul, Int.cast_mul, hq m hm]
        exact Int.cast_injective hQ
      rw [hsum_eq]
      -- A finite sum of `ℤ`-multiples of elements of `Λ` lies in `Λ`!
      have hΛ_zero : (0 : Fin N → ℤ) ∈ Λ := fun u _ => by simp [chi]
      have hΛ_sum : ∀ (s : Finset (Fin N → ℤ)) (f : (Fin N → ℤ) → ℤ),
          (∀ m ∈ s, m ∈ Λ) → (∑ m ∈ s, f m • m) ∈ Λ := by
        intro s f hs
        induction s using Finset.induction_on with
        | empty => simpa using hΛ_zero
        | @insert m s hms ih =>
          rw [Finset.sum_insert hms]
          exact hΛ_add _ (hΛ_zsmul (f m) m (hs m (Finset.mem_insert_self m s))) _
            (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
      exact hΛ_sum l.support _ (fun m hm => hl_supp (Finset.mem_coe.mpr hm))
    choose M hM_pos hM_mem using hex_M
    -- Then for every `t ∈ T` and `i : Fin N`, `(t i : ℂ) ^ (M i) = 1`, contradicting `hT_inf`!
    have hroots : ∀ t ∈ T, ∀ i : Fin N, (t i : ℂ) ∈ ((Polynomial.X ^ M i - 1 : Polynomial ℂ).roots.toFinset) := by
      intro t ht i
      have h1 := hM_mem i t ht
      have hchi_s : chi (Pi.single i (M i : ℤ)) t = (t i : ℂ) ^ M i := by
        simp only [chi]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Pi.single_eq_same, zpow_natCast]
        have hrest : ∏ j ∈ Finset.univ.erase i, (t j : ℂ) ^ ((Pi.single i (M i : ℤ) : Fin N → ℤ) j) = 1 :=
          Finset.prod_eq_one fun j hj => by
            rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), zpow_zero]
        rw [hrest, mul_one]
      rw [hchi_s] at h1
      have hpoly_ne : (Polynomial.X ^ M i - 1 : Polynomial ℂ) ≠ 0 := by
        intro h0
        have hc := congr_arg (fun p : Polynomial ℂ => p.coeff 0) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one_zero,
          Polynomial.coeff_zero, if_neg (hM_pos i).ne] at hc
        norm_num at hc
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly_ne).mpr (by simp [h1]))
    let box : Finset (Fin N → ℂ) :=
      Fintype.piFinset fun i => (Polynomial.X ^ M i - 1 : Polynomial ℂ).roots.toFinset
    have hsub : (fun t : Fin N → ℂˣ => fun i => (t i : ℂ)) '' (T : Set (Fin N → ℂˣ)) ⊆ (box : Set (Fin N → ℂ)) := by
      rintro _ ⟨t, ht, rfl⟩
      exact Fintype.mem_piFinset.mpr (hroots t ht)
    have hinj : Function.Injective (fun t : Fin N → ℂˣ => fun i => (t i : ℂ)) := by
      intro t₁ t₂ h; ext i; exact congr_fun h i
    exact hT_inf (((Finset.finite_toSet box).subset hsub).of_finite_image (Set.injOn_of_injective hinj))
  -- Step 3: Since `finrank ℚ V < N`, pick nonzero `w ∈ Fin N → ℚ` orthogonal to `V`, clear denominators,
  -- divide out powers of `2` so some coordinate is odd!
  let evV : (Fin N → ℚ) →ₗ[ℚ] (V →ₗ[ℚ] ℚ) :=
    { toFun := fun w =>
        { toFun := fun x => ∑ i : Fin N, x.1 i * w i
          map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [mul_assoc, Finset.mul_sum] }
      map_add' := fun w₁ w₂ => by ext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring }
  have hker_ne : LinearMap.ker evV ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective evV := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hdual : Module.finrank ℚ (V →ₗ[ℚ] ℚ) = Module.finrank ℚ V := Subspace.dual_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin, hdual] at hle
    omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let Dw : ℕ := ∏ i : Fin N, (w i).den
  have hDw_pos : 0 < Dw := Finset.prod_pos fun i _ => (w i).pos
  have hdiv_w : ∀ i : Fin N, ∃ z : ℤ, (Dw : ℚ) * w i = (z : ℚ) := by
    intro i
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ i)
    refine ⟨(k : ℤ) * (w i).num, ?_⟩
    change ((∏ j : Fin N, (w j).den : ℕ) : ℚ) * w i = _
    rw [hk, Nat.cast_mul, mul_assoc, mul_comm (k : ℚ) (w i), ← mul_assoc, mul_comm ((w i).den : ℚ),
      Rat.mul_den_eq_num]
    push_cast; ring
  choose v₀ hv₀ using hdiv_w
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    apply hw_ne; ext i
    have h1 := hv₀ i
    rw [h0, Pi.zero_apply, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hDw_pos.ne')
  have hv₀_orth : ∀ m ∈ Λ, ∑ i : Fin N, m i * v₀ i = 0 := by
    intro m hm
    have hmV : toQ m ∈ V := Submodule.subset_span ⟨m, hm, rfl⟩
    have h0 : evV w ⟨toQ m, hmV⟩ = 0 := by rw [LinearMap.mem_ker.mp hw_ker]; rfl
    have hsumQ : (∑ i : Fin N, (m i : ℚ) * w i) = 0 := h0
    have hQ : ((∑ i : Fin N, m i * v₀ i : ℤ) : ℚ) = 0 := by
      rw [Int.cast_sum]
      calc ∑ i : Fin N, ((m i * v₀ i : ℤ) : ℚ)
          = ∑ i : Fin N, (m i : ℚ) * ((Dw : ℚ) * w i) := by
            apply Finset.sum_congr rfl; intro i _; rw [Int.cast_mul, ← hv₀ i]
        _ = (Dw : ℚ) * ∑ i : Fin N, (m i : ℚ) * w i := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ = 0 := by rw [hsumQ, mul_zero]
    exact Int.cast_injective hQ
  -- Divide `v₀` by `2` until some coordinate is odd!
  have hex_odd : ∃ v : Fin N → ℤ, (∀ m ∈ Λ, ∑ i : Fin N, m i * v i = 0) ∧ ∃ i₀ : Fin N, Odd (v i₀) := by
    suffices ∀ (s : ℕ) (v : Fin N → ℤ), v ≠ 0 → (∀ m ∈ Λ, ∑ i : Fin N, m i * v i = 0) →
        ∑ i : Fin N, (v i).natAbs = s →
        ∃ v' : Fin N → ℤ, (∀ m ∈ Λ, ∑ i : Fin N, m i * v' i = 0) ∧ ∃ i₀ : Fin N, Odd (v' i₀) from
      this (∑ i : Fin N, (v₀ i).natAbs) v₀ hv₀_ne hv₀_orth rfl
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro v₀ hv₀_ne hv₀_orth hnorm
      by_cases hall_even : ∀ i : Fin N, Even (v₀ i)
      · let v₁ : Fin N → ℤ := fun i => v₀ i / 2
        have hv₀_eq : ∀ i, v₀ i = 2 * v₁ i := fun i => by
          rcases hall_even i with ⟨k, hk⟩
          simp only [v₁, hk]; omega
        have hv₁_ne : v₁ ≠ 0 := fun h0 => hv₀_ne (by ext i; rw [hv₀_eq i, h0]; simp)
        have hv₁_orth : ∀ m ∈ Λ, ∑ i : Fin N, m i * v₁ i = 0 := by
          intro m hm
          have h := hv₀_orth m hm
          have h2 : 2 * ∑ i : Fin N, m i * v₁ i = 0 := by
            rw [Finset.mul_sum, ← h]
            apply Finset.sum_congr rfl; intro i _; rw [hv₀_eq i]; ring
          exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
        have hlt : ∑ i : Fin N, (v₁ i).natAbs < s := by
          rw [← hnorm]
          have hle : ∀ i : Fin N, (v₁ i).natAbs ≤ (v₀ i).natAbs := fun i => by
            rw [hv₀_eq i, Int.natAbs_mul]; norm_num; omega
          have hex_nz : ∃ i : Fin N, v₁ i ≠ 0 := by
            by_contra hall; push_neg at hall; exact hv₁_ne (funext hall)
          obtain ⟨i₀, hi₀⟩ := hex_nz
          exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, by
            rw [hv₀_eq i₀, Int.natAbs_mul]
            have : 0 < (v₁ i₀).natAbs := Int.natAbs_pos.mpr hi₀
            norm_num; omega⟩
        exact ih _ hlt v₁ hv₁_ne hv₁_orth rfl
      · push_neg at hall_even
        obtain ⟨i₀, hi₀⟩ := hall_even
        exact ⟨v₀, hv₀_orth, i₀, Int.not_even_iff_odd.mp hi₀⟩
  obtain ⟨v, hv_orth, i₀, hi₀_odd⟩ := hex_odd
  -- Define `t i = 1` if `Even (v i)`, `-1` if `Odd (v i)`!
  let negOne : ℂˣ := Units.mk0 (-1) (by norm_num)
  let t : Fin N → ℂˣ := fun i => if Even (v i) then 1 else negOne
  have ht_chi : ∀ m ∈ Λ, chi m t = 1 := by
    intro m hm
    have hpow_eq : ∀ i : Fin N, (t i : ℂ) ^ (m i) = (-1 : ℂ) ^ (m i * v i) := by
      intro i
      by_cases he : Even (v i)
      · have ht1 : (t i : ℂ) = 1 := by simp [t, he]
        obtain ⟨k, hk⟩ := he
        rw [ht1, one_zpow, hk]
        rw [show m i * (k + k) = 2 * (m i * k) by ring, zpow_mul]
        norm_num
      · have ht_neg : (t i : ℂ) = -1 := by simp [t, he, negOne]
        have ho : Odd (v i) := Int.not_even_iff_odd.mp he
        obtain ⟨k, hk⟩ := ho
        rw [ht_neg, hk,
          show m i * (2 * k + 1) = 2 * (m i * k) + m i by ring,
          zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
        norm_num
    have hprod_zpow : ∀ (s : Finset (Fin N)) (f : Fin N → ℤ),
        ∏ i ∈ s, (-1 : ℂ) ^ (f i) = (-1 : ℂ) ^ (∑ i ∈ s, f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    simp only [chi]
    rw [Finset.prod_congr rfl fun i _ => hpow_eq i, hprod_zpow, hv_orth m hm, zpow_zero]
  refine ⟨t, hT_eq_ker t ht_chi, ?_, ?_⟩
  · intro h1
    have hti := congr_fun h1 i₀
    have hnot : ¬ Even (v i₀) := Int.not_even_iff_odd.mpr hi₀_odd
    simp only [t, if_neg hnot, Pi.one_apply] at hti
    have hval := congr_arg Units.val hti
    simp only [negOne, Units.val_mk0, Units.val_one] at hval
    norm_num at hval
  · ext i
    by_cases he : Even (v i)
    · simp [t, he]
    · simp [t, he, negOne]

end ExpPolyAndTorus

section FiniteDimInvariant

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

/-- Simultaneous diagonalization of a commuting family of semisimple (diagonalizable) endomorphisms
of a finite-dimensional `ℂ`-vector space `W`. -/
lemma exists_simul_eigenbasis {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ι : Type*} (f : ι → Module.End ℂ W)
    (hcomm : ∀ i j, Commute (f i) (f j))
    (hss : ∀ i, (f i).IsSemisimple) :
    ∃ (b : Basis (Fin (Module.finrank ℂ W)) ℂ W) (lam : ι → Fin (Module.finrank ℂ W) → ℂ),
      ∀ i k, f i (b k) = lam i k • b k := by
  classical
  generalize hdim : Module.finrank ℂ W = d
  induction d using Nat.strong_induction_on generalizing W with
  | h d ih =>
    subst hdim
    -- Case A: Every `f i` acts as a scalar `c i • id` on `W`!
    by_cases hscal : ∀ i, ∃ c : ℂ, f i = c • LinearMap.id
    · choose c hc using hscal
      refine ⟨Module.finBasis ℂ W, fun i _ => c i, ?_⟩
      intro i k; rw [hc i]; simp
    · -- Case B: Some `f i₀` is NOT a scalar multiple of `id`!
      push_neg at hscal
      obtain ⟨i₀, hi₀⟩ := hscal
      have hW_nontriv : Nontrivial W := by
        by_contra htriv; rw [not_nontrivial_iff_subsingleton] at htriv
        exact hi₀ 0 (LinearMap.ext fun w => Subsingleton.elim _ _)
      obtain ⟨μ₀, hμ₀⟩ := (f i₀).exists_eigenvalue
      let E₁ : Submodule ℂ W := (f i₀).eigenspace μ₀
      have hE₁_ne_bot : E₁ ≠ ⊥ := hμ₀
      have hE₁_ne_top : E₁ ≠ ⊤ := by
        intro htop
        apply hi₀ μ₀
        ext w
        have hw : w ∈ E₁ := by rw [htop]; trivial
        exact Module.End.mem_eigenspace_iff.mp hw
      -- Since `f i₀` is semisimple, `E₁` has a complement `E₂` — IN FACT `E₂ := ⨆ μ ≠ μ₀, eigenspace μ` is
      -- invariant under ALL `f i` (since `Commute (f i₀) (f i)`)!
      let E₂ : Submodule ℂ W := ⨆ (μ : ℂ) (_ : μ ≠ μ₀), (f i₀).eigenspace μ
      have hcompl : IsCompl E₁ E₂ := by
        have htop := (f i₀).iSup_maxGenEigenspace_eq_top
        have hgen_eq : ∀ μ : ℂ, (f i₀).maxGenEigenspace μ = (f i₀).eigenspace μ :=
          fun μ => (hss i₀).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
        have hsup_eq : E₁ ⊔ E₂ = ⊤ := by
          rw [eq_top_iff, ← htop]
          refine iSup_le fun μ => ?_
          rw [hgen_eq μ]
          by_cases hμ : μ = μ₀
          · subst hμ; exact le_sup_left
          · exact le_trans (le_iSup₂ (f := fun ν (_ : ν ≠ μ₀) => (f i₀).eigenspace ν) μ hμ) le_sup_right
        have hdisj : Disjoint E₁ E₂ := by
          have hind' : iSupIndep fun μ : ℂ => (f i₀).eigenspace μ := by
            have := (f i₀).independent_genEigenspace ⊤
            simpa only [Module.End.genEigenspace_top, hgen_eq] using this
          simpa [E₁, E₂] using hind' μ₀
        exact ⟨hdisj, codisjoint_iff.mpr hsup_eq⟩
      -- Both `E₁` and `E₂` are invariant under every `f i`!
      have hinv₁ : ∀ i, ∀ w ∈ E₁, f i w ∈ E₁ := by
        intro i w hw
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        calc f i₀ (f i w) = (f i₀ * f i) w := rfl
          _ = (f i * f i₀) w := by rw [(hcomm i₀ i).eq]
          _ = f i (μ₀ • w) := by change f i (f i₀ w) = _; rw [hw]
          _ = μ₀ • f i w := map_smul _ _ _
      have hinv₂ : ∀ i, ∀ w ∈ E₂, f i w ∈ E₂ := by
        intro i
        -- Show `E₂ ≤ Submodule.comap (f i) E₂` using `iSup_le`!
        have hle : E₂ ≤ Submodule.comap (f i) E₂ := by
          refine iSup₂_le fun μ hμ => ?_
          intro w hw
          change f i w ∈ E₂
          have hmem : f i w ∈ (f i₀).eigenspace μ := by
            rw [Module.End.mem_eigenspace_iff] at hw ⊢
            calc f i₀ (f i w) = (f i₀ * f i) w := rfl
              _ = (f i * f i₀) w := by rw [(hcomm i₀ i).eq]
              _ = f i (μ • w) := by change f i (f i₀ w) = _; rw [hw]
              _ = μ • f i w := map_smul _ _ _
          exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hmem)
        exact fun w hw => hle hw
      -- Both `E₁` and `E₂` have strictly smaller `finrank` than `Module.finrank ℂ W`!
      have hd₁_pos : 0 < Module.finrank ℂ E₁ :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hE₁_ne_bot)
      have hsum_dim : Module.finrank ℂ E₁ + Module.finrank ℂ E₂ = Module.finrank ℂ W :=
        Submodule.finrank_add_eq_of_isCompl hcompl
      have hd₁_lt : Module.finrank ℂ E₁ < Module.finrank ℂ W := by
        have hE₂_ne_bot : E₂ ≠ ⊥ := fun h0 => hE₁_ne_top (by
          have := hcompl.codisjoint.eq_top; rw [h0, sup_bot_eq] at this; exact this)
        have hd₂_pos : 0 < Module.finrank ℂ E₂ :=
          Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hE₂_ne_bot)
        omega
      have hd₂_lt : Module.finrank ℂ E₂ < Module.finrank ℂ W := by omega
      -- Restrict `f` to `E₁` and `E₂` and apply IH!
      let f₁ : ι → Module.End ℂ E₁ := fun i => (f i).restrict (hinv₁ i)
      let f₂ : ι → Module.End ℂ E₂ := fun i => (f i).restrict (hinv₂ i)
      have hcomm₁ : ∀ i j, Commute (f₁ i) (f₁ j) := fun i j =>
        LinearMap.restrict_commute (hcomm i j) (hinv₁ i) (hinv₁ j)
      have hcomm₂ : ∀ i j, Commute (f₂ i) (f₂ j) := fun i j =>
        LinearMap.restrict_commute (hcomm i j) (hinv₂ i) (hinv₂ j)
      have hss₁ : ∀ i, (f₁ i).IsSemisimple := fun i => (hss i).restrict (hinv₁ i)
      have hss₂ : ∀ i, (f₂ i).IsSemisimple := fun i => (hss i).restrict (hinv₂ i)
      obtain ⟨b₁, lam₁, hb₁⟩ := ih (Module.finrank ℂ E₁) hd₁_lt f₁ hcomm₁ hss₁ rfl
      obtain ⟨b₂, lam₂, hb₂⟩ := ih (Module.finrank ℂ E₂) hd₂_lt f₂ hcomm₂ hss₂ rfl
      -- Combine `b₁` and `b₂` via `Submodule.prodEquivOfIsCompl E₁ E₂ hcompl`!
      let eProd : (E₁ × E₂) ≃ₗ[ℂ] W := Submodule.prodEquivOfIsCompl E₁ E₂ hcompl
      let bSum : Basis (Fin (Module.finrank ℂ E₁) ⊕ Fin (Module.finrank ℂ E₂)) ℂ W :=
        (b₁.prod b₂).map eProd
      let eIdx : Fin (Module.finrank ℂ E₁) ⊕ Fin (Module.finrank ℂ E₂) ≃ Fin (Module.finrank ℂ W) :=
        finSumFinEquiv.trans (finCongr hsum_dim)
      refine ⟨bSum.reindex eIdx, fun i k => Sum.elim (lam₁ i) (lam₂ i) (eIdx.symm k), ?_⟩
      intro i k
      simp only [Basis.reindex_apply, bSum, Basis.map_apply]
      rcases hk : eIdx.symm k with k₁ | k₂
      · simp only [Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl, eProd,
          Submodule.prodEquivOfIsCompl, LinearEquiv.ofBijective_apply,
          LinearMap.coprod_apply, Function.comp_apply, Submodule.coe_subtype,
          Submodule.coe_zero, add_zero]
        have := congr_arg Subtype.val (hb₁ i k₁)
        simpa [f₁] using this
      · simp only [Basis.prod_apply, LinearMap.coe_inr, Sum.elim_inr, eProd,
          Submodule.prodEquivOfIsCompl, LinearEquiv.ofBijective_apply,
          LinearMap.coprod_apply, Function.comp_apply, Submodule.coe_subtype,
          Submodule.coe_zero, zero_add]
        have := congr_arg Subtype.val (hb₂ i k₂)
        simpa [f₂] using this

omit [IsDomain A] [Algebra.FiniteType ℂ A] in
private lemma algEquiv_of_matrix_pair
    (W : Submodule ℂ A) [FiniteDimensional ℂ W]
    (b : Basis (Fin (Module.finrank ℂ W)) ℂ W)
    (π : MvPolynomial (Fin (Module.finrank ℂ W)) ℂ →ₐ[ℂ] A)
    (hπ_def : π = MvPolynomial.aeval (fun j => (b j : A)))
    (hπ_surj : Function.Surjective π)
    (X Y : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ)
    (hXY : X * Y = 1) (hYX : Y * X = 1)
    (hkerX : ∀ q, π q = 0 → MvPolynomial.aeval (fun j => ∑ i, X i j • (b i : A)) q = 0)
    (hkerY : ∀ q, π q = 0 → MvPolynomial.aeval (fun j => ∑ i, Y i j • (b i : A)) q = 0) :
    ∃ g : A ≃ₐ[ℂ] A,
      (∀ q, g (π q) = MvPolynomial.aeval (fun j => ∑ i, X i j • (b i : A)) q) ∧
      (∀ j, g (b j : A) = ∑ i, X i j • (b i : A)) ∧
      (∀ j, g.symm (b j : A) = ∑ i, Y i j • (b i : A)) := by
  classical
  let N := Module.finrank ℂ W
  let φX : MvPolynomial (Fin N) ℂ →ₐ[ℂ] A :=
    MvPolynomial.aeval (fun j => ∑ i : Fin N, X i j • (b i : A))
  let φY : MvPolynomial (Fin N) ℂ →ₐ[ℂ] A :=
    MvPolynomial.aeval (fun j => ∑ i : Fin N, Y i j • (b i : A))
  choose liftA hliftA using hπ_surj
  have hwellX : ∀ q₁ q₂, π q₁ = π q₂ → φX q₁ = φX q₂ := fun q₁ q₂ h =>
    sub_eq_zero.mp (by rw [← map_sub]; exact hkerX (q₁ - q₂) (by rw [map_sub, h, sub_self]))
  have hwellY : ∀ q₁ q₂, π q₁ = π q₂ → φY q₁ = φY q₂ := fun q₁ q₂ h =>
    sub_eq_zero.mp (by rw [← map_sub]; exact hkerY (q₁ - q₂) (by rw [map_sub, h, sub_self]))
  let gX : A →ₐ[ℂ] A :=
    { toFun := fun a => φX (liftA a)
      map_one' := by dsimp only; rw [hwellX _ 1 (by rw [hliftA, map_one]), map_one]
      map_mul' := fun a₁ a₂ => by
        dsimp only; rw [hwellX _ (liftA a₁ * liftA a₂) (by rw [map_mul, hliftA, hliftA, hliftA]), map_mul]
      map_zero' := by dsimp only; rw [hwellX _ 0 (by rw [hliftA, map_zero]), map_zero]
      map_add' := fun a₁ a₂ => by
        dsimp only; rw [hwellX _ (liftA a₁ + liftA a₂) (by rw [map_add, hliftA, hliftA, hliftA]), map_add]
      commutes' := fun c => by
        dsimp only; rw [hwellX _ (MvPolynomial.C c) (by rw [hliftA, hπ_def, MvPolynomial.aeval_C]), MvPolynomial.aeval_C] }
  let gY : A →ₐ[ℂ] A :=
    { toFun := fun a => φY (liftA a)
      map_one' := by dsimp only; rw [hwellY _ 1 (by rw [hliftA, map_one]), map_one]
      map_mul' := fun a₁ a₂ => by
        dsimp only; rw [hwellY _ (liftA a₁ * liftA a₂) (by rw [map_mul, hliftA, hliftA, hliftA]), map_mul]
      map_zero' := by dsimp only; rw [hwellY _ 0 (by rw [hliftA, map_zero]), map_zero]
      map_add' := fun a₁ a₂ => by
        dsimp only; rw [hwellY _ (liftA a₁ + liftA a₂) (by rw [map_add, hliftA, hliftA, hliftA]), map_add]
      commutes' := fun c => by
        dsimp only; rw [hwellY _ (MvPolynomial.C c) (by rw [hliftA, hπ_def, MvPolynomial.aeval_C]), MvPolynomial.aeval_C] }
  have hgX_b : ∀ j : Fin N, gX (b j : A) = ∑ i : Fin N, X i j • (b i : A) := by
    intro j; change φX (liftA (b j : A)) = _
    rw [hwellX _ (MvPolynomial.X j) (by rw [hliftA, hπ_def, MvPolynomial.aeval_X])]; simp [φX]
  have hgY_b : ∀ j : Fin N, gY (b j : A) = ∑ i : Fin N, Y i j • (b i : A) := by
    intro j; change φY (liftA (b j : A)) = _
    rw [hwellY _ (MvPolynomial.X j) (by rw [hliftA, hπ_def, MvPolynomial.aeval_X])]; simp [φY]
  have hgXY : gX.comp gY = AlgHom.id ℂ A := by
    have hcomp : (gX.comp gY).comp π = π := by
      apply MvPolynomial.algHom_ext; intro j
      rw [AlgHom.coe_comp, Function.comp_apply, hπ_def, MvPolynomial.aeval_X]
      change gX (gY (b j : A)) = (b j : A)
      rw [hgY_b, map_sum]
      calc ∑ k : Fin N, gX (Y k j • (b k : A))
          = ∑ k : Fin N, ∑ i : Fin N, (Y k j * X i k) • (b i : A) := by
            apply Finset.sum_congr rfl; intro k _
            rw [map_smul, hgX_b, Finset.smul_sum]
            apply Finset.sum_congr rfl; intro i _; rw [smul_smul]
        _ = ∑ i : Fin N, (∑ k : Fin N, X i k * Y k j) • (b i : A) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_smul]; apply Finset.sum_congr rfl; intro k _; rw [mul_comm]
        _ = ∑ i : Fin N, (if i = j then (1 : ℂ) else 0) • (b i : A) := by
            apply Finset.sum_congr rfl; intro i _
            have h1 := congr_fun (congr_fun hXY i) j
            simpa [Matrix.mul_apply, Matrix.one_apply] using congr_arg (· • (b i : A)) h1
        _ = (b j : A) := by
            simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ext a; rw [← hliftA a]; exact AlgHom.congr_fun hcomp (liftA a)
  have hgYX : gY.comp gX = AlgHom.id ℂ A := by
    have hcomp : (gY.comp gX).comp π = π := by
      apply MvPolynomial.algHom_ext; intro j
      rw [AlgHom.coe_comp, Function.comp_apply, hπ_def, MvPolynomial.aeval_X]
      change gY (gX (b j : A)) = (b j : A)
      rw [hgX_b, map_sum]
      calc ∑ k : Fin N, gY (X k j • (b k : A))
          = ∑ k : Fin N, ∑ i : Fin N, (X k j * Y i k) • (b i : A) := by
            apply Finset.sum_congr rfl; intro k _
            rw [map_smul, hgY_b, Finset.smul_sum]
            apply Finset.sum_congr rfl; intro i _; rw [smul_smul]
        _ = ∑ i : Fin N, (∑ k : Fin N, Y i k * X k j) • (b i : A) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_smul]; apply Finset.sum_congr rfl; intro k _; rw [mul_comm]
        _ = ∑ i : Fin N, (if i = j then (1 : ℂ) else 0) • (b i : A) := by
            apply Finset.sum_congr rfl; intro i _
            have h1 := congr_fun (congr_fun hYX i) j
            simpa [Matrix.mul_apply, Matrix.one_apply] using congr_arg (· • (b i : A)) h1
        _ = (b j : A) := by
            simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ext a; rw [← hliftA a]; exact AlgHom.congr_fun hcomp (liftA a)
  refine ⟨AlgEquiv.ofAlgHom gX gY hgXY hgYX, fun q => ?_, hgX_b, hgY_b⟩
  exact hwellX (liftA (π q)) q (hliftA (π q))

omit [IsDomain A] [Algebra.FiniteType ℂ A] in
private lemma matrix_mul_eq_one_of_inv_action
    (W : Submodule ℂ A) [FiniteDimensional ℂ W]
    (b : Basis (Fin (Module.finrank ℂ W)) ℂ W)
    (g₁ g₂ : A ≃ₐ[ℂ] A) (h12 : ∀ a, g₁ (g₂ a) = a)
    (X Y : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ)
    (hg₁ : ∀ j, g₁ (b j : A) = ∑ i, X i j • (b i : A))
    (hg₂ : ∀ j, g₂ (b j : A) = ∑ i, Y i j • (b i : A))
    (i j : Fin (Module.finrank ℂ W)) :
    ∑ k, X i k * Y k j = if i = j then 1 else 0 := by
  have hcomp := h12 (b j : A)
  rw [hg₂ j, map_sum] at hcomp
  have hsum : ∑ k, g₁ (Y k j • (b k : A)) = ∑ l, (∑ k, X l k * Y k j) • (b l : A) := by
    trans ∑ k, ∑ l, (Y k j * X l k) • (b l : A)
    · apply Finset.sum_congr rfl; intro k _
      rw [map_smul, hg₁ k, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro l _; rw [smul_smul]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      rw [← Finset.sum_smul]; congr 1; apply Finset.sum_congr rfl; intro k _; ring
  rw [hsum] at hcomp
  have hW_eq : (∑ l, (∑ k, X l k * Y k j) • b l : W) = b j :=
    Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using hcomp)
  have hcoord := DFunLike.congr_fun (congr_arg (fun x => b.repr x) hW_eq) i
  dsimp only at hcoord
  rw [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply] at hcoord
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
  simpa [eq_comm] using hcoord

private lemma eval_mat_prod_sub_delta_eq_zero {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) (swap : Bool) (i j : Fin N) :
    let XU : Matrix (Fin N) (Fin N) (MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ) :=
      fun a b => MvPolynomial.X (Sum.inl (a, b))
    let YU : Matrix (Fin N) (Fin N) (MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ) :=
      fun a b => MvPolynomial.X (Sum.inr (a, b))
    MvPolynomial.eval (Sum.elim (fun ij => X ij.1 ij.2) (fun ij => Y ij.1 ij.2))
      ((∑ k : Fin N, if swap then YU i k * XU k j else XU i k * YU k j) - (if i = j then 1 else 0)) = 0 ↔
    (∑ k : Fin N, if swap then Y i k * X k j else X i k * Y k j) = if i = j then 1 else 0 := by
  intro XU YU
  rw [map_sub, map_sum, sub_eq_zero]
  have hsum : (∑ k : Fin N, MvPolynomial.eval (Sum.elim (fun ij => X ij.1 ij.2) (fun ij => Y ij.1 ij.2))
      (if swap then YU i k * XU k j else XU i k * YU k j)) =
      ∑ k : Fin N, if swap then Y i k * X k j else X i k * Y k j := by
    apply Finset.sum_congr rfl; intro k _
    cases swap <;> simp [XU, YU]
  have hite : MvPolynomial.eval (Sum.elim (fun ij => X ij.1 ij.2) (fun ij => Y ij.1 ij.2))
      (if i = j then (1 : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ) else 0) =
      if i = j then 1 else 0 := by
    split_ifs <;> simp
  rw [hsum, hite]

omit [IsDomain A] [Algebra.FiniteType ℂ A] in
private lemma char_mat_poly_eqs
    (H : Subgroup (A ≃ₐ[ℂ] A))
    (S_cent : Set (A ≃ₐ[ℂ] A))
    (hS_cent : (H : Set (A ≃ₐ[ℂ] A)) = {g | ∀ s ∈ S_cent, g * s = s * g})
    (W : Submodule ℂ A) [FiniteDimensional ℂ W]
    (hW_gen : Algebra.adjoin ℂ (W : Set A) = ⊤)
    (b : Basis (Fin (Module.finrank ℂ W)) ℂ W) :
    ∃ (S_eq : Set (MvPolynomial ((Fin (Module.finrank ℂ W) × Fin (Module.finrank ℂ W)) ⊕
        (Fin (Module.finrank ℂ W) × Fin (Module.finrank ℂ W))) ℂ)),
      ∀ (X Y : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ),
        (∀ p ∈ S_eq, MvPolynomial.eval (Sum.elim (fun ij => X ij.1 ij.2) (fun ij => Y ij.1 ij.2)) p = 0) ↔
        ∃ g : A ≃ₐ[ℂ] A, g ∈ H ∧
          (∀ j : Fin (Module.finrank ℂ W), g (b j : A) = ∑ i : Fin (Module.finrank ℂ W), X i j • (b i : A)) ∧
          (∀ j : Fin (Module.finrank ℂ W), g.symm (b j : A) = ∑ i : Fin (Module.finrank ℂ W), Y i j • (b i : A)) := by
  classical
  let N := Module.finrank ℂ W
  -- Surjective `ℂ`-algebra hom `π : MvPolynomial (Fin N) ℂ →ₐ[ℂ] A` sending `X j ↦ b j`!
  let π : MvPolynomial (Fin N) ℂ →ₐ[ℂ] A := MvPolynomial.aeval (fun j => (b j : A))
  have hπ_surj : Function.Surjective π := by
    intro a
    have ha : a ∈ Algebra.adjoin ℂ (W : Set A) := by rw [hW_gen]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro w hw
      have hdecomp : (⟨w, hw⟩ : W) = ∑ j : Fin N, b.repr ⟨w, hw⟩ j • b j := (b.sum_repr ⟨w, hw⟩).symm
      refine ⟨∑ j : Fin N, MvPolynomial.C (b.repr ⟨w, hw⟩ j) * MvPolynomial.X j, ?_⟩
      simp only [π, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      have hval := congr_arg Subtype.val hdecomp
      simpa [Algebra.smul_def] using hval.symm
    · intro c; exact ⟨MvPolynomial.C c, by simp [π]⟩
    · rintro _ _ _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩; exact ⟨p₁ + p₂, map_add π p₁ p₂⟩
    · rintro _ _ _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩; exact ⟨p₁ * p₂, map_mul π p₁ p₂⟩
  -- Fix a `ℂ`-vector space basis `bA` of `A` to turn equations in `A` into polynomial equations in `(X, Y)`!
  let bA := Basis.ofVectorSpace ℂ A
  let Rvar := MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ
  -- Universal matrices `XU, YU` over `Rvar`:
  let XU : Matrix (Fin N) (Fin N) Rvar := fun i j => MvPolynomial.X (Sum.inl (i, j))
  let YU : Matrix (Fin N) (Fin N) Rvar := fun i j => MvPolynomial.X (Sum.inr (i, j))
  -- For ANY polynomial `q ∈ MvPolynomial (Fin N) ℂ`, evaluating `q` at `∑ i, X i j • b i` in `A ⊗ Rvar`
  -- has coordinates in `bA` that are polynomials in `Rvar`!
  -- Even simpler: work in `A_R := MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) A`? No, `A` isn't `ℂ` —
  -- just define `evalMat : MvPolynomial (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ → A` and express `bA.repr (evalMat q X) α`
  -- as a polynomial in `X`!
  -- Define `polyCoord (q : MvPolynomial (Fin N) ℂ) (α : Basis.ofVectorSpaceIndex ℂ A) : Rvar`
  -- via `MvPolynomial.aeval (fun j => ∑ i, XU i j • ...)`: use `TensorProduct` or direct recursion on `MvPolynomial.C / X / + / *`!
  -- Actually `bA.repr (a * c)` is `ℂ`-bilinear, so `MvPolynomial.aeval` into `Rvar ⊗[ℂ] A` (Wait: `Algebra Rvar (Rvar ⊗[ℂ] A)`!)
  -- is literally a 1-line `AlgHom`! Let's use `A ⊗[ℂ] Rvar`!
  let evalInTensor (useY : Bool) : MvPolynomial (Fin N) ℂ →ₐ[ℂ] TensorProduct ℂ A Rvar :=
    MvPolynomial.aeval (fun j => ∑ i : Fin N,
      (b i : A) ⊗ₜ[ℂ] (if useY then YU i j else XU i j))
  -- Given `X, Y : Matrix (Fin N) (Fin N) ℂ`, specializing `Rvar →ₐ[ℂ] ℂ` via `evXY` sends `a ⊗ₜ p ↦ (evXY p) • a`!
  let spec (X Y : Matrix (Fin N) (Fin N) ℂ) : TensorProduct ℂ A Rvar →ₐ[ℂ] A :=
    Algebra.TensorProduct.lift (AlgHom.id ℂ A)
      ((Algebra.ofId ℂ A).comp (MvPolynomial.aeval (Sum.elim (fun ij => X ij.1 ij.2) (fun ij => Y ij.1 ij.2))))
      (fun _ _ => Commute.all _ _)
  have hspec_tmul : ∀ X Y a p, spec X Y (a ⊗ₜ[ℂ] p) =
      (MvPolynomial.eval (Sum.elim (fun ij => X ij.1 ij.2) (fun ij => Y ij.1 ij.2)) p) • a := by
    intro X Y a p
    simp only [spec, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
      Algebra.ofId_apply, MvPolynomial.aeval_def, Algebra.smul_def, mul_comm]
    rfl
  -- Projecting `z : A ⊗[ℂ] Rvar` onto the `α`-th basis coordinate of `bA`:
  let coordProj (α : Basis.ofVectorSpaceIndex ℂ A) : TensorProduct ℂ A Rvar →ₗ[ℂ] Rvar :=
    TensorProduct.lift
      { toFun := fun a => (bA.repr a α) • LinearMap.id
        map_add' := fun a₁ a₂ => by ext p; simp [add_smul]
        map_smul' := fun c a => by ext p; simp [mul_smul] }
  have hcoord_spec : ∀ X Y (z : TensorProduct ℂ A Rvar) α,
      MvPolynomial.eval (Sum.elim (fun ij => X ij.1 ij.2) (fun ij => Y ij.1 ij.2)) (coordProj α z) =
      bA.repr (spec X Y z) α := by
    intro X Y z α
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a p =>
      simp only [coordProj, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.smul_apply, LinearMap.id_apply, hspec_tmul, map_smul, smul_eq_mul,
        Finsupp.coe_smul, Pi.smul_apply]
      rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]; ring
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂]
  have hspec_zero_iff : ∀ X Y (z : TensorProduct ℂ A Rvar),
      spec X Y z = 0 ↔ ∀ α, MvPolynomial.eval (Sum.elim (fun ij => X ij.1 ij.2) (fun ij => Y ij.1 ij.2)) (coordProj α z) = 0 := by
    intro X Y z
    simp_rw [hcoord_spec X Y z]
    constructor
    · intro h α; rw [h, map_zero, Finsupp.zero_apply]
    · intro h; exact bA.repr.injective (Finsupp.ext fun α => by simpa using h α)
  -- Now collect ALL polynomial equations in `S_eq`:
  -- (1) `X * Y = 1` and `Y * X = 1`
  -- (2) For every `q ∈ RingHom.ker π`, `evalInTensor false q = 0` and `evalInTensor true q = 0`
  -- (3) For every `s ∈ S_cent` and `j : Fin N`, pick `qs ∈ MvPolynomial (Fin N) ℂ` with `π qs = s (b j)`;
  --     require `evalInTensor false qs = (s ⊗ id) (∑ i, b i ⊗ₜ XU i j)`!
  have hex_qs : ∀ (s : A ≃ₐ[ℂ] A) (j : Fin N), ∃ q : MvPolynomial (Fin N) ℂ, π q = s (b j : A) :=
    fun s j => hπ_surj (s (b j : A))
  choose qs hqs using hex_qs
  let S₁ : Set Rvar :=
    {p | ∃ i j : Fin N, p = (∑ k : Fin N, XU i k * YU k j) - (if i = j then 1 else 0)} ∪
    {p | ∃ i j : Fin N, p = (∑ k : Fin N, YU i k * XU k j) - (if i = j then 1 else 0)}
  let S₂ : Set Rvar :=
    {p | ∃ (q : MvPolynomial (Fin N) ℂ) (_ : π q = 0) (α : Basis.ofVectorSpaceIndex ℂ A),
      p = coordProj α (evalInTensor false q) ∨ p = coordProj α (evalInTensor true q)}
  let S₃ : Set Rvar :=
    {p | ∃ (s : A ≃ₐ[ℂ] A) (_ : s ∈ S_cent) (j : Fin N) (α : Basis.ofVectorSpaceIndex ℂ A),
      p = coordProj α (evalInTensor false (qs s j) - ∑ i : Fin N, (s (b i : A)) ⊗ₜ[ℂ] XU i j)}
  refine ⟨S₁ ∪ S₂ ∪ S₃, ?_⟩
  intro X Y
  have hev_eval : ∀ (useY : Bool) (q : MvPolynomial (Fin N) ℂ),
      spec X Y (evalInTensor useY q) =
      MvPolynomial.aeval (fun j => ∑ i : Fin N, (if useY then Y i j else X i j) • (b i : A)) q := by
    intro useY q
    have hcomp : (spec X Y).comp (evalInTensor useY) =
        MvPolynomial.aeval (fun j => ∑ i : Fin N, (if useY then Y i j else X i j) • (b i : A)) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.coe_comp, Function.comp_apply, evalInTensor, MvPolynomial.aeval_X, map_sum,
        hspec_tmul]
      rw [MvPolynomial.aeval_X]
      apply Finset.sum_congr rfl; intro i _
      cases useY <;> simp [XU, YU]
    exact AlgHom.congr_fun hcomp q
  constructor
  · intro hall
    -- (1) `X * Y = 1` and `Y * X = 1`
    have hXY : X * Y = 1 := by
      ext i j
      have h0 := hall _ (Or.inl (Or.inl (Or.inl ⟨i, j, rfl⟩)))
      have h1 := (eval_mat_prod_sub_delta_eq_zero X Y false i j).mp h0
      simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    have hYX : Y * X = 1 := by
      ext i j
      have h0 := hall _ (Or.inl (Or.inl (Or.inr ⟨i, j, rfl⟩)))
      have h1 := (eval_mat_prod_sub_delta_eq_zero X Y true i j).mp h0
      simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    -- (2) `MvPolynomial.aeval (X·b)` and `MvPolynomial.aeval (Y·b)` vanish on `ker π`, hence factor through `A`!
    let φX : MvPolynomial (Fin N) ℂ →ₐ[ℂ] A :=
      MvPolynomial.aeval (fun j => ∑ i : Fin N, X i j • (b i : A))
    let φY : MvPolynomial (Fin N) ℂ →ₐ[ℂ] A :=
      MvPolynomial.aeval (fun j => ∑ i : Fin N, Y i j • (b i : A))
    have hkerX : ∀ q, π q = 0 → φX q = 0 := by
      intro q hq
      rw [show φX q = spec X Y (evalInTensor false q) from (hev_eval false q).symm, hspec_zero_iff]
      intro α
      exact hall _ (Or.inl (Or.inr ⟨q, hq, α, Or.inl rfl⟩))
    have hkerY : ∀ q, π q = 0 → φY q = 0 := by
      intro q hq
      rw [show φY q = spec X Y (evalInTensor true q) from (hev_eval true q).symm, hspec_zero_iff]
      intro α
      exact hall _ (Or.inl (Or.inr ⟨q, hq, α, Or.inr rfl⟩))
    obtain ⟨g, hg_π, hgX_b, hgY_b⟩ := algEquiv_of_matrix_pair W b π rfl hπ_surj X Y hXY hYX hkerX hkerY
    have hg_H : g ∈ H := by
      change g ∈ (H : Set (A ≃ₐ[ℂ] A))
      rw [hS_cent]
      intro s hs
      ext a
      obtain ⟨q, rfl⟩ := hπ_surj a
      have hcomm_π : (g * s).toAlgHom.comp π = (s * g).toAlgHom.comp π := by
        apply MvPolynomial.algHom_ext; intro j
        simp only [AlgHom.coe_comp, Function.comp_apply, π, MvPolynomial.aeval_X]
        change g (s (b j : A)) = s (g (b j : A))
        have h0 : spec X Y (evalInTensor false (qs s j) - ∑ i : Fin N, (s (b i : A)) ⊗ₜ[ℂ] XU i j) = 0 := by
          rw [hspec_zero_iff]; intro α
          exact hall _ (Or.inr ⟨s, hs, j, α, rfl⟩)
        rw [map_sub, hev_eval false (qs s j), map_sum, sub_eq_zero] at h0
        simp only [Bool.false_eq_true, ↓reduceIte] at h0
        have hL : g (s (b j : A)) = φX (qs s j) := by
          rw [← hqs s j]; exact hg_π (qs s j)
        have hR : s (g (b j : A)) = ∑ i : Fin N, X i j • s (b i : A) := by
          rw [hgX_b, map_sum]; apply Finset.sum_congr rfl; intro i _; rw [map_smul]
        rw [hL, hR, h0]
        apply Finset.sum_congr rfl; intro i _
        rw [hspec_tmul]; simp [XU]
      exact AlgHom.congr_fun hcomm_π q
    exact ⟨g, hg_H, hgX_b, hgY_b⟩
  · rintro ⟨g, hgH, hgX, hgY⟩ p hp
    have hg_eq : ∀ q : MvPolynomial (Fin N) ℂ, g (π q) = spec X Y (evalInTensor false q) := by
      intro q
      rw [hev_eval false q]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcomp : g.toAlgHom.comp π = MvPolynomial.aeval (fun j => ∑ i : Fin N, X i j • (b i : A)) := by
        apply MvPolynomial.algHom_ext; intro j
        rw [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_algHom]
        simp only [π, MvPolynomial.aeval_X]
        exact (hgX j).trans (MvPolynomial.aeval_X (fun j => ∑ i : Fin N, X i j • (b i : A)) j).symm
      exact AlgHom.congr_fun hcomp q
    have hgs_eq : ∀ q : MvPolynomial (Fin N) ℂ, g.symm (π q) = spec X Y (evalInTensor true q) := by
      intro q
      rw [hev_eval true q]
      simp only [↓reduceIte]
      have hcomp : g.symm.toAlgHom.comp π = MvPolynomial.aeval (fun j => ∑ i : Fin N, Y i j • (b i : A)) := by
        apply MvPolynomial.algHom_ext; intro j
        rw [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_algHom]
        simp only [π, MvPolynomial.aeval_X]
        exact (hgY j).trans (MvPolynomial.aeval_X (fun j => ∑ i : Fin N, Y i j • (b i : A)) j).symm
      exact AlgHom.congr_fun hcomp q
    rcases hp with (h1 | h2) | h3
    · rcases h1 with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
      · exact (eval_mat_prod_sub_delta_eq_zero X Y false i j).mpr
          (matrix_mul_eq_one_of_inv_action W b g g.symm (AlgEquiv.apply_symm_apply g) X Y hgX hgY i j)
      · exact (eval_mat_prod_sub_delta_eq_zero X Y true i j).mpr
          (matrix_mul_eq_one_of_inv_action W b g.symm g (AlgEquiv.symm_apply_apply g) Y X hgY hgX i j)
    · rcases h2 with ⟨q, hq, α, rfl | rfl⟩
      · rw [hcoord_spec, ← hg_eq q, hq, map_zero, map_zero, Finsupp.zero_apply]
      · rw [hcoord_spec, ← hgs_eq q, hq, map_zero, map_zero, Finsupp.zero_apply]
    · rcases h3 with ⟨s, hs, j, α, rfl⟩
      rw [hcoord_spec, map_sub, ← hg_eq (qs s j), hqs s j]
      have hcomm_gs : g * s = s * g := by
        have : g ∈ (H : Set (A ≃ₐ[ℂ] A)) := hgH
        rw [hS_cent] at this; exact this s hs
      have hgs_j : g (s (b j : A)) = s (g (b j : A)) := AlgEquiv.congr_fun hcomm_gs (b j : A)
      rw [hgs_j, hgX j, map_sum, map_sum]
      have hsub0 : ∑ i : Fin N, s (X i j • (b i : A)) - ∑ i : Fin N, spec X Y (s (b i : A) ⊗ₜ[ℂ] XU i j) = 0 := by
        rw [sub_eq_zero]
        apply Finset.sum_congr rfl; intro i _
        rw [map_smul, hspec_tmul]; simp [XU]
      rw [hsub0, map_zero, Finsupp.zero_apply]

omit [IsDomain A] [Algebra.FiniteType ℂ A] in
private lemma case_all_semisimple_false
    (H : Subgroup (A ≃ₐ[ℂ] A))
    (hH_tf : ∀ g ∈ H, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1)
    (S_cent : Set (A ≃ₐ[ℂ] A))
    (hS_cent : (H : Set (A ≃ₐ[ℂ] A)) = {g | ∀ s ∈ S_cent, g * s = s * g})
    (G : Subgroup (A ≃ₐ[ℂ] A)) (hGH : G ≤ H) (hG_inf : (G : Set (A ≃ₐ[ℂ] A)).Infinite)
    (W : Submodule ℂ A) [FiniteDimensional ℂ W]
    (hW_gen : Algebra.adjoin ℂ (W : Set A) = ⊤)
    (resG : G → Module.End ℂ W)
    (hresG_def : ∀ (g : G) (w : W), (resG g w : A) = g.1 w.1)
    (hresG_comm : ∀ g₁ g₂ : G, Commute (resG g₁) (resG g₂))
    (hall_ss : ∀ g : G, (resG g).IsSemisimple) : False := by
  classical
  let N := Module.finrank ℂ W
  have hchar_mat := fun b => char_mat_poly_eqs H S_cent hS_cent W hW_gen b
  -- subgroup of `(Fin N → ℂˣ)`, and apply `torus_closed_infinite_has_two_torsion` to contradict `hH_tf`!
  obtain ⟨b, lam, hb⟩ := exists_simul_eigenbasis resG hresG_comm hall_ss
  obtain ⟨S_eq, hS_eq⟩ := hchar_mat b
  let T : Subgroup (Fin N → ℂˣ) :=
    { carrier := {t | ∃ g : A ≃ₐ[ℂ] A, g ∈ H ∧
        (∀ j : Fin N, g (b j : A) = (t j : ℂ) • (b j : A)) ∧
        (∀ j : Fin N, g.symm (b j : A) = ((t j)⁻¹ : ℂ) • (b j : A))}
      mul_mem' := by
        rintro t₁ t₂ ⟨g₁, h1H, h1X, h1Y⟩ ⟨g₂, h2H, h2X, h2Y⟩
        refine ⟨g₁ * g₂, H.mul_mem h1H h2H, ?_, ?_⟩
        · intro j; change g₁ (g₂ (b j : A)) = _; rw [h2X j, map_smul, h1X j, smul_smul]; simp [mul_comm]
        · intro j; change g₂.symm (g₁.symm (b j : A)) = _; rw [h1Y j, map_smul, h2Y j, smul_smul]; simp [mul_comm]
      one_mem' := ⟨1, H.one_mem, fun j => by simp, fun j => by
        simp only [Pi.one_apply, Units.val_one, inv_one, one_smul]; rfl⟩
      inv_mem' := by
        rintro t ⟨g, hgH, hgX, hgY⟩
        exact ⟨g⁻¹, H.inv_mem hgH, fun j => by simpa using hgY j, fun j => by simpa using hgX j⟩ }
  -- `T` is cut out by polynomial equations in `(t, t⁻¹)` (restricting `S_eq` to diagonal matrices)!
  have hT_closed : ∃ S_T : Set (MvPolynomial (Fin N ⊕ Fin N) ℂ),
      ∀ t : Fin N → ℂˣ, t ∈ T ↔ ∀ p ∈ S_T,
        MvPolynomial.eval (Sum.elim (fun i => (t i : ℂ)) (fun i => ((t i)⁻¹ : ℂ))) p = 0 := by
    let diagSub : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ →ₐ[ℂ] MvPolynomial (Fin N ⊕ Fin N) ℂ :=
      MvPolynomial.aeval (Sum.elim
        (fun ij => if ij.1 = ij.2 then MvPolynomial.X (Sum.inl ij.1) else 0)
        (fun ij => if ij.1 = ij.2 then MvPolynomial.X (Sum.inr ij.1) else 0))
    refine ⟨diagSub '' S_eq, ?_⟩
    intro t
    have heval_diag : ∀ p : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ,
        MvPolynomial.eval (Sum.elim (fun i => (t i : ℂ)) (fun i => ((t i)⁻¹ : ℂ))) (diagSub p) =
        MvPolynomial.eval (Sum.elim
          (fun ij => (Matrix.diagonal (fun i => (t i : ℂ))) ij.1 ij.2)
          (fun ij => (Matrix.diagonal (fun i => ((t i)⁻¹ : ℂ))) ij.1 ij.2)) p := by
      intro p
      have hcomp : (MvPolynomial.aeval (Sum.elim (fun i => (t i : ℂ)) (fun i => ((t i)⁻¹ : ℂ)))).comp diagSub =
          MvPolynomial.aeval (Sum.elim
            (fun ij => (Matrix.diagonal (fun i => (t i : ℂ))) ij.1 ij.2)
            (fun ij => (Matrix.diagonal (fun i => ((t i)⁻¹ : ℂ))) ij.1 ij.2)) := by
        apply MvPolynomial.algHom_ext; rintro (⟨i, j⟩ | ⟨i, j⟩) <;>
          by_cases hij : i = j <;> simp [diagSub, hij, Matrix.diagonal]
      exact AlgHom.congr_fun hcomp p
    have hdiag_iff : ∀ g : A ≃ₐ[ℂ] A,
        ((∀ j : Fin N, g (b j : A) = ∑ i : Fin N, (Matrix.diagonal (fun k => (t k : ℂ)) i j) • (b i : A)) ∧
         (∀ j : Fin N, g.symm (b j : A) = ∑ i : Fin N, (Matrix.diagonal (fun k => ((t k)⁻¹ : ℂ)) i j) • (b i : A))) ↔
        ((∀ j : Fin N, g (b j : A) = (t j : ℂ) • (b j : A)) ∧
         (∀ j : Fin N, g.symm (b j : A) = ((t j)⁻¹ : ℂ) • (b j : A))) := by
      intro g
      simp [Matrix.diagonal]
    constructor
    · rintro ⟨g, hgH, hgX, hgY⟩ _ ⟨p, hp, rfl⟩
      rw [heval_diag p]
      exact (hS_eq _ _).mpr ⟨g, hgH, (hdiag_iff g).mpr ⟨hgX, hgY⟩⟩ p hp
    · intro hall
      have hall' : ∀ p ∈ S_eq, MvPolynomial.eval (Sum.elim
          (fun ij => (Matrix.diagonal (fun i => (t i : ℂ))) ij.1 ij.2)
          (fun ij => (Matrix.diagonal (fun i => ((t i)⁻¹ : ℂ))) ij.1 ij.2)) p = 0 :=
        fun p hp => by rw [← heval_diag p]; exact hall (diagSub p) ⟨p, hp, rfl⟩
      obtain ⟨g, hgH, hgXY⟩ := (hS_eq _ _).mp hall'
      exact ⟨g, hgH, (hdiag_iff g).mp hgXY⟩
  -- `T` is INFINITE because `G` embeds injectively into `T`!
  have hlam_ne : ∀ (g : G) (j : Fin N), lam g j ≠ 0 := by
    intro g j h0
    have hb0 : g.1 (b j : A) = 0 := by
      have := congr_arg Subtype.val (hb g j)
      simpa [hresG_def, h0] using this
    have : (b j : A) = 0 := g.1.injective (by rw [hb0, map_zero])
    exact b.ne_zero j (Subtype.ext this)
  let toT : G → (Fin N → ℂˣ) := fun g j => Units.mk0 (lam g j) (hlam_ne g j)
  have htoT_mem : ∀ g : G, toT g ∈ T := by
    intro g
    refine ⟨g.1, hGH g.2, ?_, ?_⟩
    · intro j
      have := congr_arg Subtype.val (hb g j)
      simpa [hresG_def, toT] using this
    · intro j
      have h1 : g.1 (b j : A) = lam g j • (b j : A) := by
        have := congr_arg Subtype.val (hb g j); simpa [hresG_def] using this
      have h2 := congr_arg g.1.symm h1
      rw [AlgEquiv.symm_apply_apply, map_smul] at h2
      have h3 := congr_arg ((lam g j)⁻¹ • ·) h2.symm
      simpa [toT, smul_smul, inv_mul_cancel₀ (hlam_ne g j)] using h3
  have htoT_inj : Function.Injective toT := by
    intro g₁ g₂ heq
    apply Subtype.ext; apply AlgEquiv.ext
    -- `g₁` and `g₂` agree on `b j`, hence on `W`, hence on `A = adjoin ℂ W`!
    have hag : ∀ a ∈ Algebra.adjoin ℂ (W : Set A), g₁.1 a = g₂.1 a := by
      intro a ha
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
      · intro w hw
        have hdecomp : (⟨w, hw⟩ : W) = ∑ j : Fin N, b.repr ⟨w, hw⟩ j • b j := (b.sum_repr ⟨w, hw⟩).symm
        have hval : w = ∑ j : Fin N, b.repr ⟨w, hw⟩ j • (b j : A) := by
          simpa using congr_arg Subtype.val hdecomp
        rw [hval, map_sum, map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [map_smul, map_smul]
        have h1 : g₁.1 (b j : A) = lam g₁ j • (b j : A) := by
          have := congr_arg Subtype.val (hb g₁ j); simpa [hresG_def] using this
        have h2 : g₂.1 (b j : A) = lam g₂ j • (b j : A) := by
          have := congr_arg Subtype.val (hb g₂ j); simpa [hresG_def] using this
        have hlam_eq : lam g₁ j = lam g₂ j := congr_arg Units.val (congr_fun heq j)
        rw [h1, h2, hlam_eq]
      · intro c; rw [AlgEquiv.commutes, AlgEquiv.commutes]
      · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
      · intro x y _ _ hx hy; rw [map_mul, map_mul, hx, hy]
    intro a; exact hag a (by rw [hW_gen]; trivial)
  have hT_inf : (T : Set (Fin N → ℂˣ)).Infinite := by
    haveI : Infinite G := Set.infinite_coe_iff.mpr hG_inf
    exact Set.infinite_of_injective_forall_mem htoT_inj htoT_mem
  -- Apply `torus_closed_infinite_has_two_torsion`!
  obtain ⟨t, htT, ht_ne1, ht_sq⟩ := torus_closed_infinite_has_two_torsion T hT_inf hT_closed
  rcases htT with ⟨g, hgH, hgX, _⟩
  have hg_ne1 : g ≠ 1 := by
    intro h1
    apply ht_ne1; ext j
    have h := hgX j
    rw [h1, AlgEquiv.one_apply] at h
    have h0 : ((t j : ℂ) - 1) • (b j : A) = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    have hne_b : (b j : A) ≠ 0 := fun h0' => b.ne_zero j (Subtype.ext h0')
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne_b)
  have hg_sq : g ^ 2 = 1 := by
    ext a
    have hag : ∀ x ∈ Algebra.adjoin ℂ (W : Set A), (g ^ 2) x = x := by
      intro x hx
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · intro w hw
        have hdecomp : (⟨w, hw⟩ : W) = ∑ j : Fin N, b.repr ⟨w, hw⟩ j • b j := (b.sum_repr ⟨w, hw⟩).symm
        have hval : w = ∑ j : Fin N, b.repr ⟨w, hw⟩ j • (b j : A) := by
          simpa using congr_arg Subtype.val hdecomp
        rw [hval, map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [map_smul, pow_two]
        change b.repr ⟨w, hw⟩ j • g (g (b j : A)) = _
        rw [hgX j, map_smul, hgX j, smul_smul, smul_smul]
        have htj2 : (t j : ℂ) * (t j : ℂ) = 1 := by
          have := congr_arg Units.val (congr_fun ht_sq j); simpa using this
        rw [mul_assoc, htj2, mul_one]
      · intro c; exact AlgEquiv.commutes _ c
      · intro x y _ _ hx hy; rw [map_add, hx, hy]
      · intro x y _ _ hx hy; rw [map_mul, hx, hy]
    exact hag a (by rw [hW_gen]; trivial)
  exact (hg_ne1 (hH_tf g hgH 2 (by omega) hg_sq)).elim

private lemma unipPow_from_not_ss {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f₀ f₀_inv : Module.End ℂ W)
    (hf₀_mul_inv : f₀ * f₀_inv = 1) (hf₀_inv_mul : f₀_inv * f₀ = 1)
    (hf₀_not_ss : ¬ f₀.IsSemisimple) :
    ∃ (s₀ s₀_inv U : Module.End ℂ W) (Mnil : ℕ) (binomP : ℕ → Polynomial ℂ)
      (unipPow : ℂ → Module.End ℂ W),
      s₀.IsSemisimple ∧ s₀_inv * s₀ = 1 ∧ s₀ * s₀_inv = 1 ∧
      U ^ Mnil = 0 ∧ U ≠ 0 ∧ Commute s₀ U ∧ Commute s₀ s₀_inv ∧ Commute U s₀_inv ∧
      f₀ = s₀ * (1 + U) ∧
      (∀ j, (binomP j).natDegree ≤ j) ∧
      (∀ t, unipPow t = ∑ j ∈ Finset.range Mnil, ((binomP j).eval t) • U ^ j) ∧
      (∀ k : ℕ, unipPow (k : ℂ) = (1 + U) ^ k) ∧
      unipPow 0 = 1 ∧ unipPow 1 = 1 + U ∧
      (∀ t s : ℂ, unipPow (t + s) = unipPow t * unipPow s) := by
  classical
  obtain ⟨n₀, hn₀_mem, s₀, hs₀_mem, hn₀_nil, hs₀_ss, hf₀_eq⟩ := f₀.exists_isNilpotent_isSemisimple
  have hn₀_ne : n₀ ≠ 0 := by
    intro h0; rw [h0, zero_add] at hf₀_eq; rw [hf₀_eq] at hf₀_not_ss; exact hf₀_not_ss hs₀_ss
  have hcomm_adj : ∀ x ∈ Algebra.adjoin ℂ ({f₀} : Set (Module.End ℂ W)),
      ∀ y ∈ Algebra.adjoin ℂ ({f₀} : Set (Module.End ℂ W)), Commute x y := by
    intro x hx y hy
    have hcomm_f : ∀ z ∈ Algebra.adjoin ℂ ({f₀} : Set (Module.End ℂ W)), Commute z f₀ := by
      intro z hz
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
      · intro a ha; rw [Set.mem_singleton_iff.mp ha]
      · intro c; exact Algebra.commute_algebraMap_left c f₀
      · intro a b _ _ ha hb; exact ha.add_left hb
      · intro a b _ _ ha hb; exact ha.mul_left hb
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact hcomm_f x hx
    · intro c; exact Algebra.commute_algebraMap_right c x
    · intro a b _ _ ha hb; exact ha.add_right hb
    · intro a b _ _ ha hb; exact ha.mul_right hb
  have hcomm_sn : Commute s₀ n₀ := hcomm_adj s₀ hs₀_mem n₀ hn₀_mem
  have hcomm_sf : Commute s₀ f₀ := hcomm_adj s₀ hs₀_mem f₀ (Algebra.self_mem_adjoin_singleton ℂ f₀)
  have hcomm_nf : Commute n₀ f₀ := hcomm_adj n₀ hn₀_mem f₀ (Algebra.self_mem_adjoin_singleton ℂ f₀)
  have hcomm_n_finv : Commute n₀ f₀_inv := by
    show n₀ * f₀_inv = f₀_inv * n₀
    calc n₀ * f₀_inv = (f₀_inv * f₀) * n₀ * f₀_inv := by rw [hf₀_inv_mul, one_mul]
      _ = f₀_inv * (f₀ * n₀) * f₀_inv := by simp only [mul_assoc]
      _ = f₀_inv * (n₀ * f₀) * f₀_inv := by rw [hcomm_nf.eq]
      _ = f₀_inv * n₀ * (f₀ * f₀_inv) := by simp only [mul_assoc]
      _ = f₀_inv * n₀ := by rw [hf₀_mul_inv, mul_one]
  obtain ⟨Mnil, hMnil⟩ := hn₀_nil
  have hfn_nil : (f₀_inv * n₀) ^ Mnil = 0 := by
    rw [hcomm_n_finv.symm.mul_pow, hMnil, mul_zero]
  let inv_u : Module.End ℂ W := ∑ k ∈ Finset.range Mnil, (f₀_inv * n₀) ^ k
  let s₀_inv : Module.End ℂ W := inv_u * f₀_inv
  have hs₀_inv_mul : s₀_inv * s₀ = 1 := by
    have hs_eq : s₀ = f₀ * (1 - f₀_inv * n₀) := by
      rw [mul_sub, mul_one, ← mul_assoc, hf₀_mul_inv, one_mul, hf₀_eq]; abel
    have hgeom : inv_u * (1 - f₀_inv * n₀) = 1 := by
      simp only [inv_u, mul_sub, mul_one, Finset.sum_mul]
      have hshift : ∑ k ∈ Finset.range Mnil, (f₀_inv * n₀) ^ k * (f₀_inv * n₀) =
          ∑ k ∈ Finset.range Mnil, (f₀_inv * n₀) ^ (k + 1) :=
        Finset.sum_congr rfl fun k _ => (pow_succ _ _).symm
      rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k => (f₀_inv * n₀) ^ k) Mnil,
        pow_zero, hfn_nil, sub_zero]
    calc s₀_inv * s₀ = inv_u * (f₀_inv * f₀) * (1 - f₀_inv * n₀) := by
          simp only [s₀_inv, hs_eq, mul_assoc]
      _ = 1 := by rw [hf₀_inv_mul, mul_one, hgeom]
  have hs₀_mul_inv : s₀ * s₀_inv = 1 := by
    have hcomm_sf_inv : Commute s₀ f₀_inv := by
      show s₀ * f₀_inv = f₀_inv * s₀
      calc s₀ * f₀_inv = (f₀_inv * f₀) * s₀ * f₀_inv := by rw [hf₀_inv_mul, one_mul]
        _ = f₀_inv * (f₀ * s₀) * f₀_inv := by simp only [mul_assoc]
        _ = f₀_inv * (s₀ * f₀) * f₀_inv := by rw [hcomm_sf.eq]
        _ = f₀_inv * s₀ * (f₀ * f₀_inv) := by simp only [mul_assoc]
        _ = f₀_inv * s₀ := by rw [hf₀_mul_inv, mul_one]
    have hcomm_sinv : Commute s₀ s₀_inv := by
      refine Commute.mul_right ?_ hcomm_sf_inv
      exact Commute.sum_right _ _ _ fun k _ => (hcomm_sf_inv.mul_right hcomm_sn).pow_right k
    rw [hcomm_sinv.eq, hs₀_inv_mul]
  let U : Module.End ℂ W := s₀_inv * n₀
  have hcomm_s_sinv : Commute s₀ s₀_inv := by
    show s₀ * s₀_inv = s₀_inv * s₀; rw [hs₀_mul_inv, hs₀_inv_mul]
  have hcomm_n_sinv : Commute n₀ s₀_inv := by
    show n₀ * s₀_inv = s₀_inv * n₀
    calc n₀ * s₀_inv = (s₀_inv * s₀) * n₀ * s₀_inv := by rw [hs₀_inv_mul, one_mul]
      _ = s₀_inv * (s₀ * n₀) * s₀_inv := by simp only [mul_assoc]
      _ = s₀_inv * (n₀ * s₀) * s₀_inv := by rw [hcomm_sn.eq]
      _ = s₀_inv * n₀ * (s₀ * s₀_inv) := by simp only [mul_assoc]
      _ = s₀_inv * n₀ := by rw [hs₀_mul_inv, mul_one]
  have hU_nil : U ^ Mnil = 0 := by rw [hcomm_n_sinv.symm.mul_pow, hMnil, mul_zero]
  have hU_ne : U ≠ 0 := by
    intro h0
    have : n₀ = 0 := by calc n₀ = s₀ * (s₀_inv * n₀) := by rw [← mul_assoc, hs₀_mul_inv, one_mul]
      _ = 0 := by rw [show s₀_inv * n₀ = U from rfl, h0, mul_zero]
    exact hn₀_ne this
  have hcomm_sU : Commute s₀ U := hcomm_s_sinv.mul_right hcomm_sn
  have hcomm_U_sinv : Commute U s₀_inv := (Commute.refl s₀_inv).mul_left hcomm_n_sinv
  have hf₀_fac : f₀ = s₀ * (1 + U) := by
    rw [mul_add, mul_one, show s₀ * U = n₀ by rw [← mul_assoc, hs₀_mul_inv, one_mul], add_comm, hf₀_eq]
  let binomP : ℕ → Polynomial ℂ := fun j =>
    Polynomial.C ((Nat.factorial j : ℂ)⁻¹) * ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℂ))
  have hbinomP_deg : ∀ j, (binomP j).natDegree ≤ j := fun j => by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, le_refl]
  have hbinomP_nat : ∀ (j k : ℕ), (binomP j).eval (k : ℂ) = (Nat.choose k j : ℂ) := by
    intro j k
    simp only [binomP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hprod : ∏ i ∈ Finset.range j, ((k : ℂ) - (i : ℂ)) = (Nat.descFactorial k j : ℂ) := by
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [Finset.prod_range_succ, ihj, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
        by_cases hjk : j ≤ k
        · congr 1; exact (Nat.cast_sub hjk).symm
        · have h0 : Nat.descFactorial k j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [h0, Nat.cast_zero, mul_zero, mul_zero]
    rw [hprod]
    have hfac : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hch : (Nat.descFactorial k j : ℂ) = (Nat.choose k j : ℂ) * (Nat.factorial j : ℂ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k j |>.trans (mul_comm _ _)
    rw [hch]; field_simp [hfac]
  let unipPow : ℂ → Module.End ℂ W := fun t =>
    ∑ j ∈ Finset.range Mnil, ((binomP j).eval t) • U ^ j
  have hunip_nat : ∀ k : ℕ, unipPow (k : ℂ) = (1 + U) ^ k := by
    intro k
    simp only [unipPow, hbinomP_nat]
    rw [add_comm (1 : Module.End ℂ W) U, (Commute.one_right U).add_pow]
    have hterm : ∀ j, U ^ j * 1 ^ (k - j) * (Nat.choose k j : Module.End ℂ W) =
        (Nat.choose k j : ℂ) • U ^ j := fun j => by
      rw [one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      exact (Nat.cast_commute (Nat.choose k j) (U ^ j)).symm
    simp_rw [hterm]
    by_cases hle : Mnil ≤ k + 1
    · symm
      rw [← Finset.sum_subset (Finset.range_mono hle)]
      intro j _ hjn
      have hge : Mnil ≤ j := Nat.le_of_not_lt (by simpa using hjn)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [pow_add, hU_nil, zero_mul, smul_zero]
    · rw [← Finset.sum_subset (Finset.range_mono (Nat.le_of_not_le hle))]
      intro j _ hjn
      have hgt : k < j := by simp only [Finset.mem_range, not_lt] at hjn; omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_smul]
  have hunip_zero : unipPow 0 = 1 := by simpa using hunip_nat 0
  have hunip_one : unipPow 1 = 1 + U := by simpa using hunip_nat 1
  have hunip_add : ∀ t s : ℂ, unipPow (t + s) = unipPow t * unipPow s := by
    have hcv : ∀ (r : ℕ) (t s : ℂ),
        (binomP r).eval (t + s) = ∑ j ∈ Finset.range (r + 1), (binomP j).eval t * (binomP (r - j)).eval s := by
      intro r
      have hnat : ∀ m n : ℕ, (binomP r).eval ((m : ℂ) + (n : ℂ)) =
          ∑ j ∈ Finset.range (r + 1), (binomP j).eval (m : ℂ) * (binomP (r - j)).eval (n : ℂ) := by
        intro m n
        rw [← Nat.cast_add, hbinomP_nat]
        simp_rw [hbinomP_nat]
        have hnat_id : Nat.choose (m + n) r = ∑ j ∈ Finset.range (r + 1), Nat.choose m j * Nat.choose n (r - j) := by
          rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose m i * Nat.choose n j)]
        exact_mod_cast hnat_id
      have hts_nat : ∀ (t : ℂ) (n : ℕ), (binomP r).eval (t + (n : ℂ)) =
          ∑ j ∈ Finset.range (r + 1), (binomP j).eval t * (binomP (r - j)).eval (n : ℂ) := by
        intro t n
        let P₁ : Polynomial ℂ := (binomP r).comp (Polynomial.X + Polynomial.C (n : ℂ))
        let P₂ : Polynomial ℂ := ∑ j ∈ Finset.range (r + 1), Polynomial.C ((binomP (r - j)).eval (n : ℂ)) * binomP j
        have heqP : P₁ = P₂ := by
          by_contra hneP
          have hinf : Set.Infinite {z : ℂ | (P₁ - P₂).eval z = 0} :=
            Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) Nat.cast_injective fun m => by
              simp only [Set.mem_setOf_eq, Polynomial.eval_sub, P₁, P₂, Polynomial.eval_comp,
                Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finset_sum,
                Polynomial.eval_mul, sub_eq_zero]
              rw [hnat m n]
              apply Finset.sum_congr rfl; intro j _; ring
          have hsub : {z : ℂ | (P₁ - P₂).eval z = 0} ⊆ ((P₁ - P₂).roots.toFinset : Set ℂ) := fun z hz =>
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (sub_ne_zero.mpr hneP)).mpr hz)
          exact hinf ((Finset.finite_toSet _).subset hsub)
        have := congr_arg (Polynomial.eval t) heqP
        simp only [P₁, P₂, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_finset_sum, Polynomial.eval_mul] at this
        rw [this]; apply Finset.sum_congr rfl; intro j _; ring
      intro t s
      let Q₁ : Polynomial ℂ := (binomP r).comp (Polynomial.C t + Polynomial.X)
      let Q₂ : Polynomial ℂ := ∑ j ∈ Finset.range (r + 1), Polynomial.C ((binomP j).eval t) * binomP (r - j)
      have heqQ : Q₁ = Q₂ := by
        by_contra hneQ
        have hinf : Set.Infinite {z : ℂ | (Q₁ - Q₂).eval z = 0} :=
          Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ)) Nat.cast_injective fun n => by
            simp only [Set.mem_setOf_eq, Polynomial.eval_sub, Q₁, Q₂, Polynomial.eval_comp,
              Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finset_sum,
              Polynomial.eval_mul, sub_eq_zero]
            exact hts_nat t n
        have hsub : {z : ℂ | (Q₁ - Q₂).eval z = 0} ⊆ ((Q₁ - Q₂).roots.toFinset : Set ℂ) := fun z hz =>
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (sub_ne_zero.mpr hneQ)).mpr hz)
        exact hinf ((Finset.finite_toSet _).subset hsub)
      have := congr_arg (Polynomial.eval s) heqQ
      simpa only [Q₁, Q₂, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_finset_sum, Polynomial.eval_mul] using this
    intro t s
    simp only [unipPow, Finset.sum_mul_sum]
    have hterm : ∀ i j : ℕ, ((binomP i).eval t • U ^ i) * ((binomP j).eval s • U ^ j) =
        ((binomP i).eval t * (binomP j).eval s) • U ^ (i + j) := fun i j => by
      rw [smul_mul_smul_comm, pow_add]
    simp_rw [hterm]
    have hLHS : ∑ r ∈ Finset.range Mnil, (binomP r).eval (t + s) • U ^ r =
        ∑ r ∈ Finset.range Mnil, ∑ j ∈ Finset.range (r + 1),
          ((binomP j).eval t * (binomP (r - j)).eval s) • U ^ (j + (r - j)) := by
      apply Finset.sum_congr rfl; intro r _
      rw [hcv r t s, Finset.sum_smul]
      apply Finset.sum_congr rfl; intro j hj
      rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [hLHS]
    let g : ℕ × ℕ → Module.End ℂ W := fun p => ((binomP p.1).eval t * (binomP p.2).eval s) • U ^ (p.1 + p.2)
    have hdisj : Set.PairwiseDisjoint (Finset.range Mnil : Set ℕ) Finset.antidiagonal := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂; rw [Finset.mem_antidiagonal] at hp₁ hp₂
      exact hne (hp₁.symm.trans hp₂)
    have hanti : ∑ r ∈ Finset.range Mnil, ∑ j ∈ Finset.range (r + 1), g (j, r - j) =
        ∑ p ∈ (Finset.range Mnil ×ˢ Finset.range Mnil).filter (fun p => p.1 + p.2 < Mnil), g p := by
      have h1 : ∀ r, ∑ j ∈ Finset.range (r + 1), g (j, r - j) = ∑ p ∈ Finset.antidiagonal r, g p := fun r =>
        (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g (i, j)) r).symm
      simp_rw [h1]
      rw [← Finset.sum_biUnion hdisj]
      congr 1; ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨r, hr, hij⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨_, hij⟩; exact ⟨i + j, hij, rfl⟩
    rw [show (∑ r ∈ Finset.range Mnil, ∑ j ∈ Finset.range (r + 1),
          ((binomP j).eval t * (binomP (r - j)).eval s) • U ^ (j + (r - j))) =
        ∑ r ∈ Finset.range Mnil, ∑ j ∈ Finset.range (r + 1), g (j, r - j) from rfl, hanti]
    rw [show (∑ x ∈ Finset.range Mnil, ∑ y ∈ Finset.range Mnil,
          ((binomP x).eval t * (binomP y).eval s) • U ^ (x + y)) =
        ∑ p ∈ Finset.range Mnil ×ˢ Finset.range Mnil, g p by rw [Finset.sum_product]]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have hge : Mnil ≤ p.1 + p.2 := by
      simp only [Finset.mem_filter, not_and, not_lt] at hnot
      exact hnot hp
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
    simp only [g]
    rw [hr, pow_add, hU_nil, zero_mul, smul_zero]
  exact ⟨s₀, s₀_inv, U, Mnil, binomP, unipPow, hs₀_ss, hs₀_inv_mul, hs₀_mul_inv,
    hU_nil, hU_ne, hcomm_sU, hcomm_s_sinv, hcomm_U_sinv, hf₀_fac, hbinomP_deg,
    fun _ => rfl, hunip_nat, hunip_zero, hunip_one, hunip_add⟩

omit [IsDomain A] [Algebra.FiniteType ℂ A] in
private lemma lnd_of_unipPow_action
    (H : Subgroup (A ≃ₐ[ℂ] A))
    (W : Submodule ℂ A) [FiniteDimensional ℂ W]
    (hW_gen : Algebra.adjoin ℂ (W : Set A) = ⊤)
    (U : Module.End ℂ W) (hU_ne : U ≠ 0)
    (Mnil : ℕ) (binomP : ℕ → Polynomial ℂ) (hbinomP_deg : ∀ j, (binomP j).natDegree ≤ j)
    (unipPow : ℂ → Module.End ℂ W)
    (hunip_def : ∀ t : ℂ, unipPow t = ∑ j ∈ Finset.range Mnil, ((binomP j).eval t) • (U ^ j))
    (hunip_zero : unipPow 0 = 1) (hunip_one : unipPow 1 = 1 + U)
    (hunip_add : ∀ t s : ℂ, unipPow (t + s) = unipPow t * unipPow s)
    (Φ : ℂ → (A ≃ₐ[ℂ] A)) (hΦ_H : ∀ t : ℂ, Φ t ∈ H)
    (hΦ_W : ∀ (t : ℂ) (w : W), Φ t (w : A) = (unipPow t w : A)) :
    ∃ (D : Derivation ℂ A A) (hD : IsLND D),
      D ≠ 0 ∧ ∀ t : ℂ, expLND (t • D) (hD.smul_complex t) ∈ H := by
  have hΦ_eq_of_W : ∀ (g₁ g₂ : A ≃ₐ[ℂ] A), (∀ w : W, g₁ (w : A) = g₂ (w : A)) → g₁ = g₂ := by
    intro g₁ g₂ hw
    ext a
    have ha : a ∈ Algebra.adjoin ℂ (W : Set A) := by rw [hW_gen]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx; exact hw ⟨x, hx⟩
    · intro c; rw [AlgEquiv.commutes, AlgEquiv.commutes]
    · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
    · intro x y _ _ hx hy; rw [map_mul, map_mul, hx, hy]
  have hΦ_zero : Φ 0 = 1 := hΦ_eq_of_W _ _ fun w => by rw [hΦ_W, hunip_zero]; rfl
  have hΦ_add : ∀ t s : ℂ, Φ (t + s) = Φ t * Φ s := fun t s =>
    hΦ_eq_of_W _ _ fun w => by
      change Φ (t + s) (w : A) = Φ t (Φ s (w : A))
      rw [hΦ_W (t + s) w, hΦ_W s w, hΦ_W t (unipPow s w), hunip_add]; rfl
  have hΦ_ne : ∃ t₀ : ℂ, Φ t₀ ≠ 1 := by
    refine ⟨1, ?_⟩
    intro h1
    apply hU_ne; ext w
    have h := AlgEquiv.congr_fun h1 (w : A)
    rw [hΦ_W 1 w, hunip_one] at h
    have hW : (1 + U) w = w := Subtype.ext h
    simp only [LinearMap.add_apply, LinearMap.one_apply] at hW
    have : U w = 0 := by
      have := congr_arg (fun z : W => z - w) hW
      simp only [add_sub_cancel_left, sub_self] at this
      exact this
    exact congr_arg Subtype.val this
  have hΦ_poly : ∀ a : A, ∃ (M : ℕ) (c : ℕ → A),
      ∀ t : ℂ, Φ t a = ∑ k ∈ Finset.range M, (t ^ k) • c k := by
    intro a
    have ha : a ∈ Algebra.adjoin ℂ (W : Set A) := by rw [hW_gen]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro w hw
      let P_w : ℕ → A := fun k => ∑ j ∈ Finset.range Mnil, ((binomP j).coeff k) • (((U ^ j) ⟨w, hw⟩ : W) : A)
      refine ⟨Mnil, P_w, ?_⟩
      intro t
      rw [hΦ_W t ⟨w, hw⟩]
      simp only [hunip_def, LinearMap.sum_apply, LinearMap.smul_apply,
        Submodule.coe_sum, Submodule.coe_smul]
      have hdeg_bp : ∀ j < Mnil, (binomP j).natDegree < Mnil := fun j hj =>
        lt_of_le_of_lt (hbinomP_deg j) hj
      have hexp : ∀ j ∈ Finset.range Mnil,
          (binomP j).eval t • (((U ^ j) ⟨w, hw⟩ : W) : A) =
          ∑ k ∈ Finset.range Mnil, (t ^ k) • (((binomP j).coeff k) • (((U ^ j) ⟨w, hw⟩ : W) : A)) := by
        intro j hj
        rw [Polynomial.eval_eq_sum_range' (hdeg_bp j (Finset.mem_range.mp hj)), Finset.sum_smul]
        apply Finset.sum_congr rfl; intro k _
        rw [smul_smul, mul_comm]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.smul_sum]
    · intro c
      refine ⟨1, fun _ => algebraMap ℂ A c, fun t => ?_⟩
      simp [AlgEquiv.commutes]
    · rintro x y _ _ ⟨Mx, cx, hcx⟩ ⟨My, cy, hcy⟩
      refine ⟨max Mx My, fun k => (if k < Mx then cx k else 0) + (if k < My then cy k else 0), fun t => ?_⟩
      rw [map_add, hcx t, hcy t]
      have hx' : ∑ k ∈ Finset.range Mx, t ^ k • cx k =
          ∑ k ∈ Finset.range (max Mx My), t ^ k • (if k < Mx then cx k else 0) := by
        symm; rw [← Finset.sum_subset (Finset.range_mono (le_max_left Mx My))]
        · apply Finset.sum_congr rfl; intro k hk; rw [if_pos (Finset.mem_range.mp hk)]
        · intro k _ hkn; rw [if_neg (by simpa using hkn), smul_zero]
      have hy' : ∑ k ∈ Finset.range My, t ^ k • cy k =
          ∑ k ∈ Finset.range (max Mx My), t ^ k • (if k < My then cy k else 0) := by
        symm; rw [← Finset.sum_subset (Finset.range_mono (le_max_right Mx My))]
        · apply Finset.sum_congr rfl; intro k hk; rw [if_pos (Finset.mem_range.mp hk)]
        · intro k _ hkn; rw [if_neg (by simpa using hkn), smul_zero]
      rw [hx', hy', ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; rw [smul_add]
    · rintro x y _ _ ⟨Mx, cx, hcx⟩ ⟨My, cy, hcy⟩
      let M := Mx + My
      let cprod : ℕ → A := fun k =>
        ∑ j ∈ Finset.range (k + 1), (if j < Mx then cx j else 0) * (if k - j < My then cy (k - j) else 0)
      refine ⟨M, cprod, fun t => ?_⟩
      rw [map_mul, hcx t, hcy t, Finset.sum_mul_sum]
      have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) Finset.antidiagonal := by
        intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂; rw [Finset.mem_antidiagonal] at hp₁ hp₂
        exact hne (hp₁.symm.trans hp₂)
      let f : ℕ × ℕ → A := fun p =>
        t ^ (p.1 + p.2) • ((if p.1 < Mx then cx p.1 else 0) * (if p.2 < My then cy p.2 else 0))
      have hRHS : ∑ k ∈ Finset.range M, t ^ k • cprod k =
          ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < M), f p := by
        have h1 : ∀ k, t ^ k • cprod k = ∑ p ∈ Finset.antidiagonal k, f p := by
          intro k
          rw [Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f (i, j))]
          apply Finset.sum_congr rfl; intro j hj
          simp only [f, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        simp_rw [h1]
        rw [← Finset.sum_biUnion hdisj]
        congr 1; ext ⟨i, j⟩
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨k, hk, hij⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨_, hij⟩; exact ⟨i + j, hij, rfl⟩
      rw [hRHS]
      rw [show (∑ i ∈ Finset.range Mx, ∑ j ∈ Finset.range My, (t ^ i • cx i) * (t ^ j • cy j)) =
          ∑ p ∈ Finset.range Mx ×ˢ Finset.range My, f p by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro j hj
        simp only [Finset.mem_range] at hi hj
        simp only [f, if_pos hi, if_pos hj, smul_mul_smul_comm, pow_add]]
      apply Finset.sum_subset
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro p _ hnot
        simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnot
        rcases hnot with h1 | h2
        · simp [f, Nat.not_lt.mpr h1]
        · simp [f, Nat.not_lt.mpr h2]
  obtain ⟨D, hD, hD_ne, hD_exp⟩ := lnd_of_poly_one_param_group Φ hΦ_zero hΦ_add hΦ_ne hΦ_poly
  exact ⟨D, hD, hD_ne, fun t => by rw [hD_exp t]; exact hΦ_H t⟩

omit [IsDomain A] [Algebra.FiniteType ℂ A] in
private lemma case_non_semisimple_lnd
    (H : Subgroup (A ≃ₐ[ℂ] A))
    (S_cent : Set (A ≃ₐ[ℂ] A))
    (hS_cent : (H : Set (A ≃ₐ[ℂ] A)) = {g | ∀ s ∈ S_cent, g * s = s * g})
    (G : Subgroup (A ≃ₐ[ℂ] A)) (hGH : G ≤ H)
    (W : Submodule ℂ A) [FiniteDimensional ℂ W]
    (hW_gen : Algebra.adjoin ℂ (W : Set A) = ⊤)
    (resG : G → Module.End ℂ W)
    (hresG_def : ∀ (g : G) (w : W), (resG g w : A) = g.1 w.1)
    (hall_ss : ¬ ∀ g : G, (resG g).IsSemisimple) :
    ∃ (D : Derivation ℂ A A) (hD : IsLND D),
      D ≠ 0 ∧ ∀ t : ℂ, expLND (t • D) (hD.smul_complex t) ∈ H := by
  classical
  let N := Module.finrank ℂ W
  have hchar_mat := fun b => char_mat_poly_eqs H S_cent hS_cent W hW_gen b
  push_neg at hall_ss
  obtain ⟨g₀, hg₀_not_ss⟩ := hall_ss
  let f₀ : Module.End ℂ W := resG g₀
  let f₀_inv : Module.End ℂ W := resG g₀⁻¹
  have hf₀_mul_inv : f₀ * f₀_inv = 1 := by
    ext w; simp only [LinearMap.mul_apply, LinearMap.one_apply, f₀, f₀_inv]
    rw [hresG_def, hresG_def]; exact AlgEquiv.apply_symm_apply g₀.1 w.1
  have hf₀_inv_mul : f₀_inv * f₀ = 1 := by
    ext w; simp only [LinearMap.mul_apply, LinearMap.one_apply, f₀, f₀_inv]
    rw [hresG_def, hresG_def]; exact AlgEquiv.symm_apply_apply g₀.1 w.1
  obtain ⟨s₀, s₀_inv, U, Mnil, binomP, unipPow, hs₀_ss, hs₀_inv_mul, hs₀_mul_inv,
    hU_nil, hU_ne, hcomm_sU, hcomm_s_sinv, hcomm_U_sinv, hf₀_fac, hbinomP_deg,
    hunip_def, hunip_nat, hunip_zero, hunip_one, hunip_add⟩ :=
    unipPow_from_not_ss f₀ f₀_inv hf₀_mul_inv hf₀_inv_mul hg₀_not_ss
  -- Now diagonalize `s₀` on `W` (since `s₀.IsSemisimple`!):
  obtain ⟨b, lamS, hbS⟩ := exists_simul_eigenbasis (fun (_ : Unit) => s₀) (fun _ _ => rfl) (fun _ => hs₀_ss)
  let μ : Fin N → ℂ := lamS ()
  have hμ_ne : ∀ i : Fin N, μ i ≠ 0 := by
    intro i h0
    have hs0 : s₀ (b i) = 0 := by simpa [μ, h0] using hbS () i
    have hb0 : b i = 0 := by
      calc b i = (s₀_inv * s₀) (b i) := by rw [hs₀_inv_mul]; rfl
        _ = s₀_inv (s₀ (b i)) := rfl
        _ = 0 := by rw [hs0, map_zero]
    exact b.ne_zero i hb0
  have hs₀_inv_b : ∀ i : Fin N, s₀_inv (b i) = (μ i)⁻¹ • b i := by
    intro i
    have h1 : s₀ (b i) = μ i • b i := hbS () i
    have h2 := congr_arg s₀_inv h1
    change (s₀_inv * s₀) (b i) = s₀_inv (μ i • b i) at h2
    rw [hs₀_inv_mul, map_smul] at h2
    have h3 := congr_arg ((μ i)⁻¹ • ·) h2.symm
    simpa [smul_smul, inv_mul_cancel₀ (hμ_ne i)] using h3
  -- Get the polynomial equations `S_eq` for `H` in basis `b`!
  obtain ⟨S_eq, hS_eq⟩ := hchar_mat b
  -- Show that for EVERY `t : ℂ`, `(LinearMap.toMatrix b b (unipPow t), LinearMap.toMatrix b b (unipPow (-t)))`
  -- satisfies ALL equations `p ∈ S_eq`!
  let matX : ℂ → Matrix (Fin N) (Fin N) ℂ := fun t => LinearMap.toMatrix b b (unipPow t)
  let matY : ℂ → Matrix (Fin N) (Fin N) ℂ := fun t => LinearMap.toMatrix b b (unipPow (-t))
  have hUnip_eq : ∀ (p : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ), p ∈ S_eq →
      ∀ t : ℂ, MvPolynomial.eval (Sum.elim (fun ij => matX t ij.1 ij.2) (fun ij => matY t ij.1 ij.2)) p = 0 := by
    intro p hp
    -- For every `k : ℕ`, `g₀^k ∈ G ⊆ H` has matrices `(D^k * matX k, D^{-k} * matY k)` where `D = diag(μ)`!
    let matU_j : ℕ → Matrix (Fin N) (Fin N) ℂ := fun j => LinearMap.toMatrix b b (U ^ j)
    -- Express each entry of `D^k * matX t` and `D^{-k} * matY t` as `P_entry(t) * ν^k`!
    let P_X : Fin N → Fin N → Polynomial ℂ := fun i j =>
      ∑ r ∈ Finset.range Mnil, Polynomial.C (matU_j r i j) * binomP r
    let P_Y : Fin N → Fin N → Polynomial ℂ := fun i j =>
      ∑ r ∈ Finset.range Mnil, Polynomial.C (matU_j r i j) * (binomP r).comp (-Polynomial.X)
    have hPX_eval : ∀ i j t, (P_X i j).eval t = matX t i j := by
      intro i j t
      dsimp only [P_X]
      rw [Polynomial.eval_finset_sum]
      simp only [matX, hunip_def, LinearMap.toMatrix_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, Polynomial.eval_mul, Polynomial.eval_C, matU_j]
      simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro r _; ring
    have hPY_eval : ∀ i j t, (P_Y i j).eval t = matY t i j := by
      intro i j t
      dsimp only [P_Y]
      rw [Polynomial.eval_finset_sum]
      simp only [matY, hunip_def, LinearMap.toMatrix_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, matU_j]
      simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro r _; ring
    -- For every `k : ℕ`, `g₀ ^ k` acts on `b j` via `s₀^k * unipPow k`, and `(g₀ ^ k).symm` via `s₀_inv^k * unipPow (-k)`!
    have hg0_pow_mat : ∀ k : ℕ,
        MvPolynomial.eval (Sum.elim
          (fun ij => (P_X ij.1 ij.2).eval (k : ℂ) * (μ ij.1) ^ k)
          (fun ij => (P_Y ij.1 ij.2).eval (k : ℂ) * (μ ij.1)⁻¹ ^ k)) p = 0 := by
      intro k
      have hgk_H : g₀.1 ^ k ∈ H := hGH (G.pow_mem g₀.2 k)
      have hf0_pow : resG (g₀ ^ k) = s₀ ^ k * unipPow (k : ℂ) := by
        have hres_pow : ∀ m : ℕ, resG (g₀ ^ m) = f₀ ^ m := by
          intro m
          induction m with
          | zero =>
            ext w; rw [pow_zero, pow_zero, hresG_def]; rfl
          | succ m ihm =>
            ext w
            rw [pow_succ, pow_succ, hresG_def, LinearMap.mul_apply]
            change ((g₀ ^ m).1 * g₀.1) w.1 = ((f₀ ^ m) (f₀ w) : A)
            have hstep : ((g₀ ^ m).1 * g₀.1) w.1 = (g₀ ^ m).1 (g₀.1 w.1) := rfl
            rw [hstep, ← hresG_def g₀ w, ← hresG_def (g₀ ^ m) (resG g₀ w)]
            exact congr_arg Subtype.val (LinearMap.congr_fun ihm (resG g₀ w))
        rw [hres_pow k, hf₀_fac, ((Commute.one_right s₀).add_right hcomm_sU).mul_pow, hunip_nat k]
      have hf0_inv_pow : resG ((g₀ ^ k)⁻¹) = s₀_inv ^ k * unipPow (-(k : ℂ)) := by
        have hmul : (s₀ ^ k * unipPow (k : ℂ)) * (s₀_inv ^ k * unipPow (-(k : ℂ))) = 1 := by
          have hcomm_su : Commute (unipPow (k : ℂ)) (s₀_inv ^ k) := by
            rw [hunip_def]
            refine Commute.pow_right ?_ k
            refine Commute.sum_left _ _ _ fun r _ => ?_
            exact (hcomm_U_sinv.pow_left r).smul_left _
          calc (s₀ ^ k * unipPow (k : ℂ)) * (s₀_inv ^ k * unipPow (-(k : ℂ)))
              = (s₀ ^ k * s₀_inv ^ k) * (unipPow (k : ℂ) * unipPow (-(k : ℂ))) := by
                rw [mul_assoc, ← mul_assoc (unipPow _), hcomm_su.eq, mul_assoc, ← mul_assoc]
            _ = (s₀ * s₀_inv) ^ k * unipPow ((k : ℂ) + -(k : ℂ)) := by
                rw [hcomm_s_sinv.mul_pow, ← hunip_add]
            _ = 1 := by rw [hs₀_mul_inv, one_pow, add_neg_cancel, hunip_zero, mul_one]
        have hmul2 : resG (g₀ ^ k) * resG ((g₀ ^ k)⁻¹) = 1 := by
          ext w
          change (resG (g₀ ^ k) (resG ((g₀ ^ k)⁻¹) w) : A) = w.1
          rw [hresG_def, hresG_def]
          exact AlgEquiv.apply_symm_apply (g₀.1 ^ k) w.1
        rw [hf0_pow] at hmul2
        have hleft_inv : (s₀_inv ^ k * unipPow (-(k : ℂ))) * (s₀ ^ k * unipPow (k : ℂ)) = 1 := by
          have hcomm_su2 : Commute (unipPow (-(k : ℂ))) (s₀ ^ k) := by
            rw [hunip_def]
            refine Commute.pow_right ?_ k
            refine Commute.sum_left _ _ _ fun r _ => ?_
            exact (hcomm_sU.symm.pow_left r).smul_left _
          calc (s₀_inv ^ k * unipPow (-(k : ℂ))) * (s₀ ^ k * unipPow (k : ℂ))
              = (s₀_inv ^ k * s₀ ^ k) * (unipPow (-(k : ℂ)) * unipPow (k : ℂ)) := by
                rw [mul_assoc, ← mul_assoc (unipPow _), hcomm_su2.eq, mul_assoc, ← mul_assoc]
            _ = (s₀_inv * s₀) ^ k * unipPow (-(k : ℂ) + (k : ℂ)) := by
                rw [hcomm_s_sinv.symm.mul_pow, ← hunip_add]
            _ = 1 := by rw [hs₀_inv_mul, one_pow, neg_add_cancel, hunip_zero, mul_one]
        calc resG ((g₀ ^ k)⁻¹) = (s₀_inv ^ k * unipPow (-(k : ℂ))) * ((s₀ ^ k * unipPow (k : ℂ)) * resG ((g₀ ^ k)⁻¹)) := by
              rw [← mul_assoc, hleft_inv, one_mul]
          _ = s₀_inv ^ k * unipPow (-(k : ℂ)) := by rw [hmul2, mul_one]
      have hs0_pow_b : ∀ (m : ℕ) (i : Fin N), (s₀ ^ m) (b i) = (μ i) ^ m • b i := by
        intro m
        induction m with
        | zero => intro i; simp
        | succ m ihm =>
          intro i
          rw [pow_succ', LinearMap.mul_apply, ihm i, map_smul, show s₀ (b i) = μ i • b i from hbS () i,
            smul_smul, pow_succ', mul_comm]
      have hs0_inv_pow_b : ∀ (m : ℕ) (i : Fin N), (s₀_inv ^ m) (b i) = (μ i)⁻¹ ^ m • b i := by
        intro m
        induction m with
        | zero => intro i; simp
        | succ m ihm =>
          intro i
          rw [pow_succ', LinearMap.mul_apply, ihm i, map_smul, hs₀_inv_b i, smul_smul, pow_succ', mul_comm]
      let Xk : Matrix (Fin N) (Fin N) ℂ := fun i j => (P_X i j).eval (k : ℂ) * (μ i) ^ k
      let Yk : Matrix (Fin N) (Fin N) ℂ := fun i j => (P_Y i j).eval (k : ℂ) * (μ i)⁻¹ ^ k
      have hg_X : ∀ j : Fin N, (g₀.1 ^ k) (b j : A) = ∑ i : Fin N, Xk i j • (b i : A) := by
        intro j
        have h1 : resG (g₀ ^ k) (b j) = (s₀ ^ k) (unipPow (k : ℂ) (b j)) := by rw [hf0_pow]; rfl
        have h2 : unipPow (k : ℂ) (b j) = ∑ i : Fin N, matX (k : ℂ) i j • b i := by
          have := (b.sum_repr (unipPow (k : ℂ) (b j))).symm
          simpa [matX, LinearMap.toMatrix_apply] using this
        rw [h2, map_sum] at h1
        have h3 : (g₀.1 ^ k) (b j : A) = (resG (g₀ ^ k) (b j) : A) := (hresG_def (g₀ ^ k) (b j)).symm
        rw [h3, h1]
        simp only [map_smul, hs0_pow_b, smul_smul, Submodule.coe_sum, Submodule.coe_smul]
        apply Finset.sum_congr rfl; intro i _
        simp only [Xk]; rw [hPX_eval i j (k : ℂ)]
      have hg_Y : ∀ j : Fin N, (g₀.1 ^ k).symm (b j : A) = ∑ i : Fin N, Yk i j • (b i : A) := by
        intro j
        have h1 : resG ((g₀ ^ k)⁻¹) (b j) = (s₀_inv ^ k) (unipPow (-(k : ℂ)) (b j)) := by rw [hf0_inv_pow]; rfl
        have h2 : unipPow (-(k : ℂ)) (b j) = ∑ i : Fin N, matY (k : ℂ) i j • b i := by
          have := (b.sum_repr (unipPow (-(k : ℂ)) (b j))).symm
          simpa [matY, LinearMap.toMatrix_apply] using this
        rw [h2, map_sum] at h1
        have h3 : (g₀.1 ^ k).symm (b j : A) = (resG ((g₀ ^ k)⁻¹) (b j) : A) := (hresG_def ((g₀ ^ k)⁻¹) (b j)).symm
        rw [h3, h1]
        simp only [map_smul, hs0_inv_pow_b, smul_smul, Submodule.coe_sum, Submodule.coe_smul]
        apply Finset.sum_congr rfl; intro i _
        simp only [Yk]; rw [hPY_eval i j (k : ℂ)]
      exact (hS_eq Xk Yk).mpr ⟨g₀.1 ^ k, hgk_H, hg_X, hg_Y⟩ p hp
    -- Now group the monomials of `p` by their eigenvalue-product `ν(e) = ∏ (μ i)^{e_X} * (μ i)⁻¹^{e_Y} ≠ 0`!
    let νMap : (((Fin N × Fin N) ⊕ (Fin N × Fin N)) →₀ ℕ) → ℂ := fun e =>
      ∏ x : (Fin N × Fin N) ⊕ (Fin N × Fin N), Sum.elim (fun ij => μ ij.1) (fun ij => (μ ij.1)⁻¹) x ^ e x
    have hν_ne : ∀ e, νMap e ≠ 0 := fun e =>
      Finset.prod_ne_zero_iff.mpr fun x _ => pow_ne_zero _ (by
        rcases x with ⟨i, j⟩ | ⟨i, j⟩
        · exact hμ_ne i
        · exact inv_ne_zero (hμ_ne i))
    let Q_mon : (((Fin N × Fin N) ⊕ (Fin N × Fin N)) →₀ ℕ) → Polynomial ℂ := fun e =>
      Polynomial.C (p.coeff e) * ∏ x : (Fin N × Fin N) ⊕ (Fin N × Fin N),
        (Sum.elim (fun ij => P_X ij.1 ij.2) (fun ij => P_Y ij.1 ij.2) x) ^ e x
    let sν : Finset ℂ := p.support.image νMap
    let Qν : ℂ → Polynomial ℂ := fun ν => ∑ e ∈ p.support.filter (fun e => νMap e = ν), Q_mon e
    have hp_decomp : ∀ (t : ℂ) (k : ℕ),
        MvPolynomial.eval (Sum.elim
          (fun ij => (P_X ij.1 ij.2).eval t * (μ ij.1) ^ k)
          (fun ij => (P_Y ij.1 ij.2).eval t * (μ ij.1)⁻¹ ^ k)) p =
        ∑ ν ∈ sν, (Qν ν).eval t * ν ^ k := by
      intro t k
      rw [MvPolynomial.eval_eq']
      have hterm : ∀ e ∈ p.support,
          p.coeff e * (∏ x : (Fin N × Fin N) ⊕ (Fin N × Fin N), Sum.elim
            (fun ij => (P_X ij.1 ij.2).eval t * (μ ij.1) ^ k)
            (fun ij => (P_Y ij.1 ij.2).eval t * (μ ij.1)⁻¹ ^ k) x ^ e x) =
          (Q_mon e).eval t * (νMap e) ^ k := by
        intro e _
        simp only [Q_mon, νMap, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_pow, mul_assoc]
        congr 1
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro x _
        rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k]
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.sum_fiberwise_of_maps_to (g := νMap) (t := sν) (fun e he => Finset.mem_image_of_mem _ he)]
      apply Finset.sum_congr rfl; intro ν _
      simp only [Qν, Polynomial.eval_finset_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro e he
      rw [(Finset.mem_filter.mp he).2]
    have hs0 : (0 : ℂ) ∉ sν := by
      intro h0; rcases Finset.mem_image.mp h0 with ⟨e, _, he0⟩; exact hν_ne e he0
    have hQ_zero : ∀ ν ∈ sν, Qν ν = 0 :=
      exp_poly_eq_zero_of_nat_eval hs0 Qν fun k => by
        rw [← hp_decomp (k : ℂ) k]; exact hg0_pow_mat k
    intro t
    have h0 := hp_decomp t 0
    simp only [pow_zero, mul_one, hPX_eval, hPY_eval] at h0
    rw [h0]
    exact Finset.sum_eq_zero fun ν hν => by rw [hQ_zero ν hν, Polynomial.eval_zero]
  -- Therefore EVERY `t : ℂ` yields a unique `Φ t ∈ H` acting as `unipPow t` on `W`!
  have hex_Φ : ∀ t : ℂ, ∃ g : A ≃ₐ[ℂ] A, g ∈ H ∧
      (∀ j : Fin N, g (b j : A) = ∑ i : Fin N, matX t i j • (b i : A)) ∧
      (∀ j : Fin N, g.symm (b j : A) = ∑ i : Fin N, matY t i j • (b i : A)) :=
    fun t => (hS_eq (matX t) (matY t)).mp (fun p hp => hUnip_eq p hp t)
  choose Φ hΦ_H hΦ_X hΦ_Y using hex_Φ
  have hΦ_W : ∀ (t : ℂ) (w : W), Φ t (w : A) = (unipPow t w : A) := by
    intro t w
    have hdecomp : w = ∑ j : Fin N, b.repr w j • b j := (b.sum_repr w).symm
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, hΦ_X]
    apply Finset.sum_congr rfl; intro j _
    congr 1
    have hmat : unipPow t (b j) = ∑ i : Fin N, matX t i j • b i := by
      have := (b.sum_repr (unipPow t (b j))).symm
      simpa [matX, LinearMap.toMatrix_apply] using this
    simpa using (congr_arg Subtype.val hmat).symm
  exact lnd_of_unipPow_action H W hW_gen U hU_ne Mnil binomP hbinomP_deg unipPow hunip_def
    hunip_zero hunip_one hunip_add Φ hΦ_H hΦ_W


omit [IsDomain A] [Algebra.FiniteType ℂ A] in
/-- **Finite-Dimensional Invariant Subspace Theorem (Module 4a Main Theorem)**:
If `H ⊆ Aut_ℂ(A)` is an abelian, torsion-free centralizer containing an infinite subgroup `G ⊆ H`
that stabilizes a finite-dimensional `ℂ`-subspace `W ⊆ A` generating `A` as a `ℂ`-algebra,
then there exists a nonzero LND `D : Derivation ℂ A A` such that `∀ t : ℂ, expLND (t • D) _ ∈ H`! -/
theorem exists_lnd_of_finiteDim_invariant
    (H : Subgroup (A ≃ₐ[ℂ] A))
    (hH_comm : ∀ g₁ ∈ H, ∀ g₂ ∈ H, g₁ * g₂ = g₂ * g₁)
    (hH_tf : ∀ g ∈ H, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1)
    (hH_cent : ∃ S : Set (A ≃ₐ[ℂ] A), (H : Set (A ≃ₐ[ℂ] A)) = {g | ∀ s ∈ S, g * s = s * g})
    (G : Subgroup (A ≃ₐ[ℂ] A)) (hGH : G ≤ H) (hG_inf : (G : Set (A ≃ₐ[ℂ] A)).Infinite)
    (W : Submodule ℂ A) [FiniteDimensional ℂ W]
    (hW_gen : Algebra.adjoin ℂ (W : Set A) = ⊤)
    (hW_inv : ∀ g ∈ G, ∀ w ∈ W, g w ∈ W) :
    ∃ (D : Derivation ℂ A A) (hD : IsLND D),
      D ≠ 0 ∧ ∀ t : ℂ, expLND (t • D) (hD.smul_complex t) ∈ H := by
  classical
  obtain ⟨S_cent, hS_cent⟩ := hH_cent
  let resG : G → Module.End ℂ W := fun g =>
    { toFun := fun w => ⟨g.1 w.1, hW_inv g.1 g.2 w.1 w.2⟩
      map_add' := fun w₁ w₂ => Subtype.ext (map_add g.1 w₁.1 w₂.1)
      map_smul' := fun c w => Subtype.ext (map_smul g.1 c w.1) }
  have hresG_def : ∀ (g : G) (w : W), (resG g w : A) = g.1 w.1 := fun _ _ => rfl
  have hresG_comm : ∀ g₁ g₂ : G, Commute (resG g₁) (resG g₂) := fun g₁ g₂ => by
    ext w
    change g₁.1 (g₂.1 w.1) = g₂.1 (g₁.1 w.1)
    exact AlgEquiv.congr_fun (hH_comm g₁.1 (hGH g₁.2) g₂.1 (hGH g₂.2)) w.1
  by_cases hall_ss : ∀ g : G, (resG g).IsSemisimple
  · exact (case_all_semisimple_false H hH_tf S_cent hS_cent G hGH hG_inf W hW_gen
      resG hresG_def hresG_comm hall_ss).elim
  · exact case_non_semisimple_lnd H S_cent hS_cent G hGH W hW_gen resG hresG_def hall_ss

end FiniteDimInvariant

end FX99Mod4a

-- ==================== FX99_Mod4b1_AlgTools.lean ====================

/-!
# FX99 Module 4b1: Algebraic Tools for Bounded-Degree Orbit Theorem

Self-contained pure-algebra building blocks (no schemes, no cohomology):
1. `nullstellensatz_domain`, `tensor_isDomain_of_algClosed`, `dominant_open_image`
2. `prime_chain_stabilizes`
3. `invariant_subspace_eq_bot_of_fixedField`
4. `rosenlicht_unit_tensor`
5. `unipLog` / `unipExp` for commuting nilpotent endomorphisms in char 0
-/

namespace FX99Mod4b1

open scoped TensorProduct

/-! ## Section 1: Tensor Coordinates, Nullstellensatz, Tensor Domains, and Chevalley's Lemma -/

section TensorCoords

variable {F B D : Type*} [Field F] [AddCommGroup B] [Module F B] [AddCommGroup D] [Module F D]

/-- Coordinate map `B ⊗[F] D →ₗ[F] (ι →₀ B)` along a basis `bD : Basis ι F D`. -/
noncomputable def tensorCoordMap {ι : Type*} (bD : Basis ι F D) :
    B ⊗[F] D →ₗ[F] (ι →₀ B) :=
  TensorProduct.lift
    { toFun := fun b =>
        { toFun := fun d => (bD.repr d).sum fun i c => Finsupp.single i (c • b)
          map_add' := fun d₁ d₂ => by
            dsimp only
            rw [map_add]
            exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])
          map_smul' := fun c d => by
            dsimp only
            rw [map_smul, RingHom.id_apply, Finsupp.sum_smul_index' (fun _ => by simp),
              Finsupp.smul_sum]
            apply Finset.sum_congr rfl; intro i _
            dsimp only; rw [Finsupp.smul_single, smul_assoc] }
      map_add' := fun b₁ b₂ => by
        ext d i
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Finsupp.coe_add,
          Pi.add_apply, Finsupp.sum_apply, Finsupp.sum, Finsupp.coe_finset_sum, Finset.sum_apply,
          smul_add, Finsupp.single_add]
        rw [Finset.sum_add_distrib]
      map_smul' := fun c b => by
        ext d i
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          Finsupp.coe_smul, Pi.smul_apply, Finsupp.sum_apply, Finsupp.sum, Finsupp.coe_finset_sum,
          Finset.sum_apply, smul_comm _ c, ← Finsupp.smul_single]
        rw [Finset.smul_sum] }

lemma tensorCoordMap_tmul {ι : Type*} (bD : Basis ι F D) (b : B) (d : D) :
    tensorCoordMap bD (b ⊗ₜ[F] d) = (bD.repr d).sum fun i c => Finsupp.single i (c • b) := rfl

lemma tensorCoordMap_tmul_apply {ι : Type*} (bD : Basis ι F D) (b : B) (d : D) (i : ι) :
    tensorCoordMap bD (b ⊗ₜ[F] d) i = bD.repr d i • b := by
  classical
  rw [tensorCoordMap_tmul, Finsupp.sum_apply, Finsupp.sum]
  by_cases hi : i ∈ (bD.repr d).support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Finsupp.single_apply, hji]
    · intro h; exact (h hi).elim
  · rw [Finsupp.not_mem_support_iff.mp hi, zero_smul]
    apply Finset.sum_eq_zero; intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [Finsupp.single_apply, hji]

lemma tensorCoordMap_reconstruct {ι : Type*} (bD : Basis ι F D) (x : B ⊗[F] D) :
    (tensorCoordMap bD x).sum (fun i b => b ⊗ₜ[F] bD i) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b d =>
    rw [tensorCoordMap_tmul]
    rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [TensorProduct.add_tmul])]
    calc ∑ i ∈ (bD.repr d).support, (Finsupp.single i ((bD.repr d) i • b)).sum (fun j b' => b' ⊗ₜ[F] bD j)
        = ∑ i ∈ (bD.repr d).support, ((bD.repr d) i • b) ⊗ₜ[F] bD i := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finsupp.sum_single_index (by simp)]
      _ = ∑ i ∈ (bD.repr d).support, b ⊗ₜ[F] ((bD.repr d) i • bD i) := by
          apply Finset.sum_congr rfl; intro i _
          rw [TensorProduct.smul_tmul]
      _ = b ⊗ₜ[F] (∑ i ∈ (bD.repr d).support, (bD.repr d) i • bD i) := by
          rw [TensorProduct.tmul_sum]
      _ = b ⊗ₜ[F] d := by
          congr 1; exact bD.linearCombination_repr d
  | add x y hx hy =>
    rw [map_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [TensorProduct.add_tmul]),
      hx, hy]

lemma tensorCoordMap_injective {ι : Type*} (bD : Basis ι F D) :
    Function.Injective (tensorCoordMap (B := B) bD) := by
  intro x y h
  rw [← tensorCoordMap_reconstruct bD x, ← tensorCoordMap_reconstruct bD y, h]

lemma tensor_map_id_injective {B₁ B₂ : Type*} [AddCommGroup B₁] [Module F B₁]
    [AddCommGroup B₂] [Module F B₂] (f : B₁ →ₗ[F] B₂) (hf : Function.Injective f) :
    Function.Injective (TensorProduct.map f (LinearMap.id : D →ₗ[F] D)) := by
  classical
  let bD := Basis.ofVectorSpace F D
  have hcomp : ∀ x : B₁ ⊗[F] D, ∀ i,
      tensorCoordMap bD (TensorProduct.map f LinearMap.id x) i = f (tensorCoordMap bD x i) := by
    intro x i
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b d =>
      simp [TensorProduct.map_tmul, tensorCoordMap_tmul_apply, map_smul]
    | add x y hx hy =>
      simp [map_add, hx, hy]
  intro x y hxy
  apply tensorCoordMap_injective bD
  ext i
  apply hf
  rw [← hcomp x i, ← hcomp y i, hxy]

lemma tensor_id_map_injective {D₁ D₂ : Type*} [AddCommGroup D₁] [Module F D₁]
    [AddCommGroup D₂] [Module F D₂] (g : D₁ →ₗ[F] D₂) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map (LinearMap.id : B →ₗ[F] B) g) := by
  have hcomm : TensorProduct.map (LinearMap.id : B →ₗ[F] B) g =
      (TensorProduct.comm F D₂ B).toLinearMap.comp
        ((TensorProduct.map g (LinearMap.id : B →ₗ[F] B)).comp
          (TensorProduct.comm F B D₁).toLinearMap) := by
    ext b d; simp
  rw [hcomm]
  exact (TensorProduct.comm F D₂ B).injective.comp
    ((tensor_map_id_injective g hg).comp (TensorProduct.comm F B D₁).injective)

end TensorCoords

/-- Over an algebraically closed field `F`, every nonzero element of a finitely generated
`F`-domain `B` is nonvanishing at some `F`-point `p : B →ₐ[F] F`. -/
theorem nullstellensatz_domain {F B : Type*} [Field F] [IsAlgClosed F]
    [CommRing B] [IsDomain B] [Algebra F B] [Algebra.FiniteType F B]
    {b : B} (hb : b ≠ 0) : ∃ p : B →ₐ[F] F, p b ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType F B›.out
  let n := s.card
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let π : MvPolynomial (Fin n) F →ₐ[F] B := MvPolynomial.aeval (fun i => (e i : B))
  have hπ_surj : Function.Surjective π := by
    intro y
    have hy : y ∈ Algebra.adjoin F (s : Set B) := by rw [hs]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro x hx
      refine ⟨MvPolynomial.X (e.symm ⟨x, hx⟩), ?_⟩
      simp [π]
    · intro c; exact ⟨MvPolynomial.C c, by simp [π]⟩
    · intro x₁ x₂ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]⟩
    · intro x₁ x₂ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      exact ⟨p₁ * p₂, by rw [map_mul, hp₁, hp₂]⟩
  let P : Ideal (MvPolynomial (Fin n) F) := RingHom.ker π.toRingHom
  have hP_prime : P.IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial (Fin n) F) ∈ P := htop.symm ▸ Submodule.mem_top
      simp [P, RingHom.mem_ker] at h1
    · intro f g hfg
      simp only [P, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul] at hfg ⊢
      exact mul_eq_zero.mp hfg
  obtain ⟨f, hf⟩ := hπ_surj b
  have hf_not_mem : f ∉ P := by
    intro hmem
    have : π f = 0 := hmem
    exact hb (hf ▸ this)
  haveI : P.IsPrime := hP_prime
  have hvan : MvPolynomial.vanishingIdeal (MvPolynomial.zeroLocus P) = P :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have hf_not_van : f ∉ MvPolynomial.vanishingIdeal (MvPolynomial.zeroLocus P) := by
    rwa [hvan]
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hf_not_van
  push_neg at hf_not_van
  obtain ⟨z, hz_mem, hfz_ne⟩ := hf_not_van
  have hkill : ∀ g ∈ P, MvPolynomial.aeval z g = 0 := by
    intro g hg
    have := hz_mem g hg
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using this
  let eQ : (MvPolynomial (Fin n) F ⧸ P) ≃ₐ[F] B :=
    Ideal.quotientKerAlgEquivOfSurjective hπ_surj
  let q : (MvPolynomial (Fin n) F ⧸ P) →ₐ[F] F :=
    Ideal.Quotient.liftₐ P (MvPolynomial.aeval z) hkill
  refine ⟨q.comp eQ.symm.toAlgHom, ?_⟩
  have hfeq : eQ.symm b = Ideal.Quotient.mk P f := by
    apply eQ.injective
    rw [eQ.apply_symm_apply]
    exact hf.symm
  show q (eQ.symm b) ≠ 0
  rw [hfeq]
  change MvPolynomial.aeval z f ≠ 0
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using hfz_ne

private lemma eval_tensor_coord_ne_zero {F B₀ D ι : Type*} [Field F]
    [CommRing B₀] [Algebra F B₀] [CommRing D] [Algebra F D]
    (bD : Basis ι F D) (p : B₀ →ₐ[F] F) (s : Finset ι) (f : ∀ i ∈ s, B₀)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (hp : p (f i₀ hi₀) ≠ 0) :
    Algebra.TensorProduct.lift ((Algebra.ofId F D).comp p) (AlgHom.id F D)
      (fun _ _ => Commute.all _ _) (∑ i ∈ s.attach, f i.1 i.2 ⊗ₜ[F] bD i.1) ≠ 0 := by
  classical
  intro h0
  let evp := Algebra.TensorProduct.lift ((Algebra.ofId F D).comp p) (AlgHom.id F D)
    (fun _ _ => Commute.all _ _)
  have hcoord : bD.repr (evp (∑ i ∈ s.attach, f i.1 i.2 ⊗ₜ[F] bD i.1)) i₀ = 0 := by
    rw [h0, map_zero]; rfl
  have hcalc : bD.repr (evp (∑ i ∈ s.attach, f i.1 i.2 ⊗ₜ[F] bD i.1)) i₀ = p (f i₀ hi₀) := by
    rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
    · simp only [evp, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Algebra.ofId_apply,
        AlgHom.id_apply, ← Algebra.smul_def, map_smul, Basis.repr_self, Finsupp.coe_smul,
        Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hji
      simp only [evp, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Algebra.ofId_apply,
        AlgHom.id_apply, ← Algebra.smul_def, map_smul, Basis.repr_self, Finsupp.coe_smul,
        Pi.smul_apply, Finsupp.single_eq_of_ne (show j.1 ≠ i₀ from fun h => hji (Subtype.ext h)),
        smul_eq_mul, mul_zero]
    · intro h; exact (h (Finset.mem_attach _ ⟨i₀, hi₀⟩)).elim
  exact hp (hcalc.symm.trans hcoord)

/-- If `F` is algebraically closed and `B, D` are integral domains over `F`,
then `B ⊗[F] D` is an integral domain. -/
theorem tensor_isDomain_of_algClosed {F B D : Type*} [Field F] [IsAlgClosed F]
    [CommRing B] [IsDomain B] [Algebra F B]
    [CommRing D] [IsDomain D] [Algebra F D] :
    IsDomain (B ⊗[F] D) := by
  classical
  let bD := Basis.ofVectorSpace F D
  have hnt : Nontrivial (B ⊗[F] D) := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have h1 : (1 : D) ≠ 0 := one_ne_zero
    have hsupp : (bD.repr (1 : D)).support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
      intro h0; exact h1 (bD.repr.injective (by simp [h0])))
    obtain ⟨i, hi⟩ := hsupp
    have hc : bD.repr (1 : D) i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have h0 := congr_arg (fun z => tensorCoordMap bD z i) h10
    change tensorCoordMap bD ((1 : B) ⊗ₜ[F] (1 : D)) i = 0 at h0
    rw [tensorCoordMap_tmul_apply] at h0
    have := congr_arg ((bD.repr (1 : D) i)⁻¹ • ·) h0
    simp [smul_smul, inv_mul_cancel₀ hc] at this
  have hnz : NoZeroDivisors (B ⊗[F] D) := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra hboth
    push_neg at hboth
    rcases hboth with ⟨hx, hy⟩
    let fx := tensorCoordMap bD x
    let fy := tensorCoordMap bD y
    have hfx_ne : fx ≠ 0 := fun h0 => hx (tensorCoordMap_injective bD (by simpa [fx] using h0))
    have hfy_ne : fy ≠ 0 := fun h0 => hy (tensorCoordMap_injective bD (by simpa [fy] using h0))
    obtain ⟨ix, hix⟩ := Finsupp.support_nonempty_iff.mpr hfx_ne
    obtain ⟨iy, hiy⟩ := Finsupp.support_nonempty_iff.mpr hfy_ne
    let S : Finset B := fx.support.image fx ∪ fy.support.image fy
    let B₀ : Subalgebra F B := Algebra.adjoin F (S : Set B)
    haveI : Algebra.FiniteType F B₀ := by
      refine ⟨⟨S.attach.image (fun s => ⟨s.1, Algebra.subset_adjoin s.2⟩), ?_⟩⟩
      rw [eq_top_iff]; intro z _
      refine Algebra.adjoin_induction (p := fun a ha => (⟨a, ha⟩ : B₀) ∈ Algebra.adjoin F _) ?_ ?_ ?_ ?_ z.2
      · intro a ha; exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩))
      · intro c; exact Subalgebra.algebraMap_mem _ c
      · intro a₁ a₂ _ _ h₁ h₂; exact Subalgebra.add_mem _ h₁ h₂
      · intro a₁ a₂ _ _ h₁ h₂; exact Subalgebra.mul_mem _ h₁ h₂
    have hmem_x : ∀ i ∈ fx.support, fx i ∈ B₀ := fun i hi =>
      Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
    have hmem_y : ∀ i ∈ fy.support, fy i ∈ B₀ := fun i hi =>
      Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
    let x₀ : B₀ ⊗[F] D := ∑ i ∈ fx.support.attach, (⟨fx i.1, hmem_x i.1 i.2⟩ : B₀) ⊗ₜ[F] bD i.1
    let y₀ : B₀ ⊗[F] D := ∑ i ∈ fy.support.attach, (⟨fy i.1, hmem_y i.1 i.2⟩ : B₀) ⊗ₜ[F] bD i.1
    let inc : B₀ ⊗[F] D →ₐ[F] B ⊗[F] D :=
      Algebra.TensorProduct.map B₀.val (AlgHom.id F D)
    have hinc_inj : Function.Injective inc :=
      tensor_map_id_injective B₀.val.toLinearMap Subtype.val_injective
    have hinc_x₀ : inc x₀ = x := by
      rw [← tensorCoordMap_reconstruct bD x]
      simp only [x₀, inc, map_sum, Algebra.TensorProduct.map_tmul, Subalgebra.coe_val,
        AlgHom.id_apply, Finsupp.sum, fx]
      exact Finset.sum_attach (tensorCoordMap bD x).support (fun i => tensorCoordMap bD x i ⊗ₜ[F] bD i)
    have hinc_y₀ : inc y₀ = y := by
      rw [← tensorCoordMap_reconstruct bD y]
      simp only [y₀, inc, map_sum, Algebra.TensorProduct.map_tmul, Subalgebra.coe_val,
        AlgHom.id_apply, Finsupp.sum, fy]
      exact Finset.sum_attach (tensorCoordMap bD y).support (fun i => tensorCoordMap bD y i ⊗ₜ[F] bD i)
    have hxy₀ : x₀ * y₀ = 0 := hinc_inj (by rw [map_mul, map_zero, hinc_x₀, hinc_y₀, hxy])
    let bx : B₀ := ⟨fx ix, hmem_x ix hix⟩
    let by_ : B₀ := ⟨fy iy, hmem_y iy hiy⟩
    have hbx_ne : bx ≠ 0 := fun h0 => Finsupp.mem_support_iff.mp hix (congr_arg Subtype.val h0)
    have hby_ne : by_ ≠ 0 := fun h0 => Finsupp.mem_support_iff.mp hiy (congr_arg Subtype.val h0)
    have hprod_ne : bx * by_ ≠ 0 := mul_ne_zero hbx_ne hby_ne
    obtain ⟨p, hp⟩ := nullstellensatz_domain (F := F) hprod_ne
    rw [map_mul] at hp
    have hpx : p bx ≠ 0 := fun h0 => hp (by rw [h0, zero_mul])
    have hpy : p by_ ≠ 0 := fun h0 => hp (by rw [h0, mul_zero])
    let evp : B₀ ⊗[F] D →ₐ[F] D :=
      Algebra.TensorProduct.lift ((Algebra.ofId F D).comp p) (AlgHom.id F D) (fun _ _ => Commute.all _ _)
    have hev_prod : evp x₀ * evp y₀ = 0 := by rw [← map_mul, hxy₀, map_zero]
    have hevx_ne : evp x₀ ≠ 0 :=
      eval_tensor_coord_ne_zero bD p fx.support (fun i hi => ⟨fx i, hmem_x i hi⟩) ix hix hpx
    have hevy_ne : evp y₀ ≠ 0 :=
      eval_tensor_coord_ne_zero bD p fy.support (fun i hi => ⟨fy i, hmem_y i hi⟩) iy hiy hpy
    exact (mul_ne_zero hevx_ne hevy_ne) hev_prod
  exact NoZeroDivisors.to_isDomain _

/-- Nonzero multivariate polynomial over an infinite field has a nonvanishing point. -/
private lemma mvPoly_exists_eval_ne_zero {F : Type*} [Field F] [Infinite F]
    {ι : Type*} [Fintype ι] {g : MvPolynomial ι F} (hg : g ≠ 0) :
    ∃ c : ι → F, MvPolynomial.eval c g ≠ 0 := by
  classical
  -- Induction on `Fintype.card ι` via `Fintype.equivFin`.
  suffices ∀ (n : ℕ) (p : MvPolynomial (Fin n) F), p ≠ 0 →
      ∃ c : Fin n → F, MvPolynomial.eval c p ≠ 0 by
    let e := Fintype.equivFin ι
    let p := MvPolynomial.rename e g
    have hp : p ≠ 0 := fun h0 => hg ((MvPolynomial.rename_injective e e.injective) (by simpa [p] using h0))
    obtain ⟨c, hc⟩ := this (Fintype.card ι) p hp
    refine ⟨c ∘ e, ?_⟩
    simpa [p, MvPolynomial.eval_rename] using hc
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hp
    have hconst : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
      ext m
      have hm : m = 0 := by ext i; exact Fin.elim0 i
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      by_cases h0s : (0 : Fin 0 →₀ ℕ) ∈ p.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro d _ hd0; exfalso; exact hd0 (by ext i; exact Fin.elim0 i)
        · intro h; exact (h h0s).elim
      · rw [MvPolynomial.not_mem_support_iff.mp h0s]
        symm; apply Finset.sum_eq_zero; intro d hd
        exfalso; exact h0s ((by ext i; exact Fin.elim0 i : d = 0) ▸ hd)
    rw [hconst, h0, map_zero]
  | succ n ih =>
    intro p hp
    let eqv := MvPolynomial.finSuccEquiv F n
    let q : Polynomial (MvPolynomial (Fin n) F) := eqv p
    have hq : q ≠ 0 := fun h0 => hp (eqv.injective (by simpa [q] using h0))
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    obtain ⟨c, hc⟩ := ih q.leadingCoeff hlc
    let r : Polynomial F := q.map (MvPolynomial.eval c)
    have hr : r ≠ 0 := by
      intro h0
      have hdeg := congr_arg (fun poly => poly.coeff q.natDegree) h0
      simp only [r, Polynomial.coeff_map, Polynomial.coeff_zero] at hdeg
      exact hc hdeg
    obtain ⟨a, ha⟩ := Infinite.exists_not_mem_finset r.roots.toFinset
    have hra : r.eval a ≠ 0 := by
      intro h0
      exact ha (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr).mpr h0))
    refine ⟨Fin.cons a c, ?_⟩
    have hev : MvPolynomial.eval (Fin.cons a c) p = r.eval a := by
      have h := MvPolynomial.eval_eq_eval_mv_eval' c a p
      simpa [r, q, eqv, Polynomial.eval_map] using h
    rw [hev]; exact hra

private lemma exists_killing_poly_of_max_indep {B S : Type*}
    [CommRing B] [IsDomain B] [CommRing S] [Algebra B S]
    (s t : Finset S) (ht_sub : t ⊆ s)
    (ht_max : ∀ u ⊆ s, Function.Injective (MvPolynomial.aeval (R := B) (fun i : u => (i : S))) →
      u.card ≤ t.card)
    (y : S) (hy : y ∈ s) :
    ∃ Q : Polynomial (MvPolynomial t B),
      Q ≠ 0 ∧ Polynomial.eval₂ (MvPolynomial.aeval (R := B) (fun i : t => (i : S))).toRingHom y Q = 0 := by
  classical
  let S₀ := MvPolynomial t B
  let ψ : S₀ →ₐ[B] S := MvPolynomial.aeval (fun i : t => (i : S))
  by_cases hyt : y ∈ t
  · refine ⟨Polynomial.X - Polynomial.C (MvPolynomial.X ⟨y, hyt⟩),
      Polynomial.X_sub_C_ne_zero _, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change y - MvPolynomial.aeval (R := B) (fun i : t => (i : S)) (MvPolynomial.X ⟨y, hyt⟩) = 0
    rw [MvPolynomial.aeval_X]; exact sub_self y
  · have hnot : ¬ Function.Injective (MvPolynomial.aeval (R := B) (fun i : (insert y t : Finset S) => (i : S))) := by
      intro hind
      have hle := ht_max (insert y t) (Finset.insert_subset hy ht_sub) hind
      rw [Finset.card_insert_of_not_mem hyt] at hle
      omega
    rw [Function.Injective] at hnot
    push_neg at hnot
    let ty : Finset S := insert y t
    obtain ⟨P₁, P₂, heq, hne⟩ := hnot
    let P : MvPolynomial ty B := P₁ - P₂
    have hP_ne : P ≠ 0 := sub_ne_zero.mpr hne
    have hP_zero : MvPolynomial.aeval (R := B) (fun i : ty => (i : S)) P = 0 := by
      dsimp only [P]; rw [map_sub]; exact sub_eq_zero.mpr heq
    let eOpt : Option t ≃ ty :=
      { toFun := fun o => match o with
          | none => ⟨y, Finset.mem_insert_self y t⟩
          | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        invFun := fun z => if h : z.1 = y then none
          else some ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left h⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some i =>
            have hne' : i.1 ≠ y := fun h => hyt (h ▸ i.2)
            simp [hne']
        right_inv := fun z => by
          by_cases h : z.1 = y
          · simp [h]; ext; exact h.symm
          · simp [h] }
    let Q : Polynomial S₀ :=
      MvPolynomial.optionEquivLeft B t (MvPolynomial.rename eOpt.symm P)
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have h1 : MvPolynomial.rename eOpt.symm P = 0 :=
        (MvPolynomial.optionEquivLeft B t).injective (by simpa [Q] using h0)
      exact hP_ne (MvPolynomial.rename_injective eOpt.symm eOpt.symm.injective (by simpa using h1))
    refine ⟨Q, hQ_ne, ?_⟩
    have hval : ∀ R : MvPolynomial (Option t) B,
        Polynomial.eval₂ ψ.toRingHom y (MvPolynomial.optionEquivLeft B t R) =
        MvPolynomial.aeval (R := B) (fun o : Option t => (eOpt o : S)) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | h_C b =>
        rw [MvPolynomial.optionEquivLeft_C, Polynomial.eval₂_C]
        change MvPolynomial.aeval (R := B) (fun i : t => (i : S)) (MvPolynomial.C b) =
          MvPolynomial.aeval (R := B) (fun o : Option t => (eOpt o : S)) (MvPolynomial.C b)
        rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      | h_add p q hp hq =>
        rw [map_add, Polynomial.eval₂_add, map_add, hp, hq]
      | h_X p o hp =>
        rw [map_mul, Polynomial.eval₂_mul, map_mul, hp]
        congr 1
        cases o with
        | none => simp [MvPolynomial.optionEquivLeft_X_none, eOpt]
        | some i =>
          rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_C]
          change MvPolynomial.aeval (R := B) (fun i : t => (i : S)) (MvPolynomial.X i) =
            MvPolynomial.aeval (R := B) (fun o : Option t => (eOpt o : S)) (MvPolynomial.X (some i))
          rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
    dsimp only [Q]
    rw [hval]
    have hren : MvPolynomial.aeval (R := B) (fun o : Option t => (eOpt o : S))
        (MvPolynomial.rename eOpt.symm P) =
        MvPolynomial.aeval (R := B) (fun i : ty => (i : S)) P := by
      rw [MvPolynomial.aeval_rename]
      congr 1; ext i; simp
    rw [hren, hP_zero]

private lemma isIntegral_away_of_killing_polys {F S₀ S : Type*}
    [Field F] [CommRing S₀] [IsDomain S₀] [Algebra F S₀]
    [CommRing S] [IsDomain S] [Algebra F S]
    (ψF : S₀ →ₐ[F] S) (s : Finset S) (hs : Algebra.adjoin F (s : Set S) = ⊤)
    (Q : ∀ y ∈ s, Polynomial S₀)
    (hQ_zero : ∀ y (hy : y ∈ s), Polynomial.eval₂ ψF.toRingHom y (Q y hy) = 0)
    (g : S₀) (hg_ne : g ≠ 0)
    (hQ_dvd : ∀ y (hy : y ∈ s), (Q y hy).leadingCoeff ∣ g)
    (hψg_unit : IsUnit ((IsScalarTower.toAlgHom F S (Localization.Away (ψF g))) (ψF g)))
    (ψ_g_ring : Localization.Away g →+* Localization.Away (ψF g))
    (hψ_g_comp : ∀ a : S₀, ψ_g_ring (algebraMap S₀ (Localization.Away g) a) =
      (IsScalarTower.toAlgHom F S (Localization.Away (ψF g))) (ψF a)) :
    letI : Algebra (Localization.Away g) (Localization.Away (ψF g)) := ψ_g_ring.toAlgebra
    Algebra.IsIntegral (Localization.Away g) (Localization.Away (ψF g)) := by
  letI : Algebra (Localization.Away g) (Localization.Away (ψF g)) := ψ_g_ring.toAlgebra
  let S₀_g := Localization.Away g
  let S_g := Localization.Away (ψF g)
  let locS : S →ₐ[F] S_g := IsScalarTower.toAlgHom F S S_g
  haveI : IsDomain S₀_g :=
    IsLocalization.isDomain_of_le_nonZeroDivisors S₀
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_ne))
  rw [Algebra.isIntegral_def]
  intro z
  obtain ⟨a, m_z, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (ψF g)) z
  obtain ⟨k, hk⟩ := m_z.2
  let m_pg : Submonoid.powers (ψF g) := ⟨(ψF g) ^ k, ⟨k, rfl⟩⟩
  let m_g : Submonoid.powers g := ⟨g ^ k, ⟨k, rfl⟩⟩
  have hmk : IsLocalization.mk' S_g a m_pg =
      locS a * (algebraMap S₀_g S_g (IsLocalization.mk' S₀_g 1 m_g)) := by
    have hunit_pow : IsUnit (locS ((ψF g) ^ k)) := by
      rw [map_pow]; exact IsUnit.pow k hψg_unit
    apply (IsUnit.mul_right_inj hunit_pow).mp
    have hL := IsLocalization.mk'_spec' (M := Submonoid.powers (ψF g)) S_g a m_pg
    have hR := IsLocalization.mk'_spec' (M := Submonoid.powers g) S₀_g 1 m_g
    have hR' := congr_arg (algebraMap S₀_g S_g) hR
    rw [map_mul, map_one, map_one] at hR'
    have hgk : algebraMap S₀_g S_g (algebraMap S₀ S₀_g (g ^ k)) = locS ((ψF g) ^ k) := by
      change ψ_g_ring (algebraMap S₀ S₀_g (g ^ k)) = locS ((ψF g) ^ k)
      rw [hψ_g_comp, map_pow]
    rw [hgk] at hR'
    have hL' : locS ((ψF g) ^ k) * IsLocalization.mk' S_g a m_pg = locS a := by
      simpa [locS, m_pg, Algebra.smul_def] using hL
    calc locS ((ψF g) ^ k) * IsLocalization.mk' S_g a m_pg = locS a := hL'
      _ = locS a * 1 := (mul_one _).symm
      _ = locS a * (locS ((ψF g) ^ k) * algebraMap S₀_g S_g (IsLocalization.mk' S₀_g 1 m_g)) := by
          rw [hR']
      _ = locS ((ψF g) ^ k) * (locS a * algebraMap S₀_g S_g (IsLocalization.mk' S₀_g 1 m_g)) := by
          ring
  have hsub : IsLocalization.mk' S_g a m_pg = IsLocalization.mk' S_g a m_z := by
    congr 1; exact Subtype.ext hk
  rw [← hsub, hmk]
  refine IsIntegral.mul ?_ isIntegral_algebraMap
  have ha_mem : a ∈ Algebra.adjoin F (s : Set S) := by rw [hs]; trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha_mem
  · intro y hy
    let qy := Q y hy
    have hlc_unit : IsUnit (algebraMap S₀ S₀_g qy.leadingCoeff) :=
      isUnit_of_dvd_unit (map_dvd (algebraMap S₀ S₀_g) (hQ_dvd y hy))
        (IsLocalization.Away.algebraMap_isUnit g)
    obtain ⟨u, hu⟩ := hlc_unit
    let monQ : Polynomial S₀_g := Polynomial.C ((u⁻¹ : S₀_gˣ) : S₀_g) * qy.map (algebraMap S₀ S₀_g)
    refine ⟨monQ, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff]
      have hdeg : monQ.natDegree = qy.natDegree := by
        have h1 : (qy.map (algebraMap S₀ S₀_g)).natDegree = qy.natDegree := by
          apply Polynomial.natDegree_map_eq_of_injective
          exact IsLocalization.injective S₀_g (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_ne))
        rw [← h1]
        exact Polynomial.natDegree_C_mul (Units.ne_zero u⁻¹)
      rw [hdeg]
      dsimp only [monQ]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, ← Polynomial.leadingCoeff, ← hu]
      exact Units.inv_mul u
    · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map]
      have hcomp : (algebraMap S₀_g S_g).comp (algebraMap S₀ S₀_g) = locS.toRingHom.comp ψF.toRingHom :=
        RingHom.ext fun x => hψ_g_comp x
      rw [hcomp, ← Polynomial.eval₂_map]
      have hzero : Polynomial.eval₂ locS.toRingHom (locS y) (qy.map ψF.toRingHom) = 0 := by
        rw [Polynomial.eval₂_map]
        have h1 : Polynomial.eval₂ ψF.toRingHom y qy = 0 := hQ_zero y hy
        have h2 : Polynomial.eval₂ (locS.toRingHom.comp ψF.toRingHom) (locS y) qy =
            locS (Polynomial.eval₂ ψF.toRingHom y qy) :=
          (Polynomial.hom_eval₂ qy ψF.toRingHom locS.toRingHom y).symm
        rw [h2, h1, map_zero]
      rw [hzero, mul_zero]
  · intro r
    have hreq : locS (algebraMap F S r) = algebraMap S₀_g S_g (algebraMap S₀ S₀_g (algebraMap F S₀ r)) := by
      change locS (algebraMap F S r) = ψ_g_ring (algebraMap S₀ S₀_g (algebraMap F S₀ r))
      rw [hψ_g_comp]; congr 1; exact (ψF.commutes r).symm
    rw [hreq]; exact isIntegral_algebraMap
  · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add]; exact hx₁.add hx₂
  · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_mul]; exact hx₁.mul hx₂

/-- **Chevalley's Dominant-Image Lemma** for finitely generated domains over an algebraically closed field:
if `φ : B →ₐ[F] S` is injective, there exists `f : B` (`f ≠ 0`) such that every `p : B →ₐ[F] F`
with `p f ≠ 0` lifts to `q : S →ₐ[F] F` with `q.comp φ = p`. -/
theorem dominant_open_image {F B S : Type*} [Field F] [IsAlgClosed F]
    [CommRing B] [IsDomain B] [Algebra F B] [Algebra.FiniteType F B]
    [CommRing S] [IsDomain S] [Algebra F S] [Algebra.FiniteType F S]
    (φ : B →ₐ[F] S) (hφ : Function.Injective φ) :
    ∃ f : B, f ≠ 0 ∧ ∀ p : B →ₐ[F] F, p f ≠ 0 → ∃ q : S →ₐ[F] F, q.comp φ = p := by
  classical
  letI : Algebra B S := φ.toRingHom.toAlgebra
  have hBS_scalar : IsScalarTower F B S := IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType F S›.out
  -- Define `IsIndep t` as injectivity of `MvPolynomial.aeval (fun i : t => (i : S)) : MvPolynomial t B →ₐ[B] S`.
  let IsIndep : Finset S → Prop := fun t =>
    Function.Injective (MvPolynomial.aeval (R := B) (fun i : t => (i : S)))
  have hEmpty : IsIndep ∅ := by
    intro p₁ p₂ h
    have hconst : ∀ p : MvPolynomial (∅ : Finset S) B, p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
      intro p; ext m
      have hm : m = 0 := by ext ⟨x, hx⟩; exact (Finset.not_mem_empty x hx).elim
      subst hm; simp
    rw [hconst p₁, hconst p₂] at h ⊢
    simp only [MvPolynomial.aeval_C] at h
    exact congr_arg MvPolynomial.C (hφ h)
  -- Pick `t ∈ s.powerset` satisfying `IsIndep t` of maximum cardinality.
  let cand : Finset (Finset S) := s.powerset.filter IsIndep
  have hcand_ne : cand.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset s, hEmpty⟩⟩
  obtain ⟨t, ht_mem, ht_max⟩ := cand.exists_max_image Finset.card hcand_ne
  have ht_sub : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp ht_mem).1
  have ht_indep : IsIndep t := (Finset.mem_filter.mp ht_mem).2
  let S₀ := MvPolynomial t B
  let ψ : S₀ →ₐ[B] S := MvPolynomial.aeval (fun i : t => (i : S))
  have hψ_inj : Function.Injective ψ := ht_indep
  -- For every `y ∈ s`, produce a nonzero polynomial `Q y ∈ Polynomial S₀` killing `y`!
  have hQ_exists : ∀ y ∈ s, ∃ Q : Polynomial S₀, Q ≠ 0 ∧ Polynomial.eval₂ ψ.toRingHom y Q = 0 :=
    fun y hy => exists_killing_poly_of_max_indep s t ht_sub
      (fun u hu hind => ht_max u (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu, hind⟩)) y hy
  choose Q hQ_ne hQ_zero using hQ_exists
  -- Let `g := ∏ y ∈ s, (Q y hy).leadingCoeff ∈ S₀`.
  let g : S₀ := ∏ y : s, (Q y.1 y.2).leadingCoeff
  have hg_ne : g ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro y _
    exact Polynomial.leadingCoeff_ne_zero.mpr (hQ_ne y.1 y.2)
  have hgsupp : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg_ne
  obtain ⟨m, hm⟩ := hgsupp
  let f : B := g.coeff m
  have hf_ne : f ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  refine ⟨f, hf_ne, ?_⟩
  intro p hp
  -- Specialize `g` at `p : B →ₐ[F] F` to get a nonzero polynomial `gF ∈ MvPolynomial t F`.
  let gF : MvPolynomial t F := MvPolynomial.map p.toRingHom g
  have hgF_ne : gF ≠ 0 := by
    intro h0
    have := congr_arg (MvPolynomial.coeff m) h0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
    exact hp this
  obtain ⟨c, hc⟩ := mvPoly_exists_eval_ne_zero hgF_ne
  let p₀ : S₀ →ₐ[F] F :=
    { toRingHom := MvPolynomial.eval₂Hom p.toRingHom c
      commutes' := fun r => by
        change MvPolynomial.eval₂Hom p.toRingHom c (MvPolynomial.C (algebraMap F B r)) = r
        rw [MvPolynomial.eval₂Hom_C]
        exact p.commutes r }
  have hp₀_g : p₀ g ≠ 0 := by
    have heq : p₀ g = MvPolynomial.eval c gF := by
      change MvPolynomial.eval₂Hom p.toRingHom c g = MvPolynomial.eval c (MvPolynomial.map p.toRingHom g)
      rw [MvPolynomial.eval_map]; rfl
    rw [heq]; exact hc
  -- Localize `S₀` at `g` and `S` at `ψ g`!
  let S₀_g := Localization.Away g
  let S_g := Localization.Away (ψ g)
  let ψF : S₀ →ₐ[F] S := ψ.restrictScalars F
  let locS₀ : S₀ →ₐ[F] S₀_g := IsScalarTower.toAlgHom F S₀ S₀_g
  let locS : S →ₐ[F] S_g := IsScalarTower.toAlgHom F S S_g
  have hψg_unit : IsUnit (locS (ψ g)) :=
    IsLocalization.Away.algebraMap_isUnit (ψ g)
  let ψ_g_ring : S₀_g →+* S_g :=
    IsLocalization.Away.lift g (show IsUnit ((locS.toRingHom.comp ψF.toRingHom) g) from hψg_unit)
  have hψ_g_comp : ∀ a : S₀, ψ_g_ring (algebraMap S₀ S₀_g a) = locS (ψ a) := fun a =>
    IsLocalization.Away.lift_eq g hψg_unit a
  letI : Algebra S₀_g S_g := ψ_g_ring.toAlgebra
  have hψ_g_inj : Function.Injective (algebraMap S₀_g S_g) := by
    change Function.Injective ψ_g_ring
    intro x y hxy
    obtain ⟨a₁, m₁, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) x
    obtain ⟨k₁, hk₁⟩ := m₁.2
    obtain ⟨a₂, m₂, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) y
    obtain ⟨k₂, hk₂⟩ := m₂.2
    have hmul : ψ_g_ring (algebraMap S₀ S₀_g a₁ * algebraMap S₀ S₀_g (g ^ k₂)) =
        ψ_g_ring (algebraMap S₀ S₀_g a₂ * algebraMap S₀ S₀_g (g ^ k₁)) := by
      have hx' := IsLocalization.mk'_spec' (M := Submonoid.powers g) S₀_g a₁ m₁
      have hy' := IsLocalization.mk'_spec' (M := Submonoid.powers g) S₀_g a₂ m₂
      have hm1 : (m₁ : S₀) = g ^ k₁ := hk₁.symm
      have hm2 : (m₂ : S₀) = g ^ k₂ := hk₂.symm
      have h1 : ψ_g_ring (IsLocalization.mk' S₀_g a₁ m₁) *
          ψ_g_ring (algebraMap S₀ S₀_g (g ^ k₁)) = ψ_g_ring (algebraMap S₀ S₀_g a₁) := by
        rw [← map_mul, ← hm1, mul_comm, hx']
      have h2 : ψ_g_ring (IsLocalization.mk' S₀_g a₂ m₂) *
          ψ_g_ring (algebraMap S₀ S₀_g (g ^ k₂)) = ψ_g_ring (algebraMap S₀ S₀_g a₂) := by
        rw [← map_mul, ← hm2, mul_comm, hy']
      rw [map_mul, map_mul, ← h1, ← h2, hxy]; ring
    rw [← map_mul, ← map_mul, hψ_g_comp, hψ_g_comp] at hmul
    have hlocS_inj : Function.Injective locS :=
      IsLocalization.injective S_g (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero
        (fun h0 => hg_ne (hψ_inj (by simpa using h0)))))
    have haeq : a₁ * g ^ k₂ = a₂ * g ^ k₁ := hψ_inj (hlocS_inj hmul)
    rw [IsLocalization.mk'_eq_iff_eq]
    change algebraMap S₀ S₀_g _ = algebraMap S₀ S₀_g _
    have hm1 : (m₁ : S₀) = g ^ k₁ := hk₁.symm
    have hm2 : (m₂ : S₀) = g ^ k₂ := hk₂.symm
    have : (m₂ : S₀) * a₁ = (m₁ : S₀) * a₂ := by rw [hm1, hm2, mul_comm _ a₁, mul_comm _ a₂, haeq]
    exact congr_arg (algebraMap S₀ S₀_g) this
  -- Prove `Algebra.IsIntegral S₀_g S_g`: every `y ∈ s` is integral over `S₀_g`, and `(ψ g)⁻¹` is in `range ψ_g`!
  have hInt : Algebra.IsIntegral S₀_g S_g :=
    isIntegral_away_of_killing_polys ψF s hs Q hQ_zero g hg_ne
      (fun y hy => Finset.dvd_prod_of_mem (fun z : s => (Q z.1 z.2).leadingCoeff) (Finset.mem_univ (⟨y, hy⟩ : s)))
      hψg_unit ψ_g_ring hψ_g_comp
  -- Lift `p₀ : S₀ →ₐ[F] F` to `p₀_g : S₀_g →ₐ[F] F`!
  let p₀_g_ring : S₀_g →+* F := IsLocalization.Away.lift g (isUnit_iff_ne_zero.mpr hp₀_g)
  have hp₀_g_comp : ∀ a : S₀, p₀_g_ring (algebraMap S₀ S₀_g a) = p₀ a :=
    fun a => IsLocalization.Away.lift_eq g (isUnit_iff_ne_zero.mpr hp₀_g) a
  let m₀ : Ideal S₀_g := RingHom.ker p₀_g_ring
  have hp₀_g_surj : Function.Surjective p₀_g_ring := fun r =>
    ⟨algebraMap S₀ S₀_g (algebraMap F S₀ r), by rw [hp₀_g_comp, p₀.commutes]; rfl⟩
  have hm₀_max : m₀.IsMaximal := RingHom.ker_isMaximal_of_surjective p₀_g_ring hp₀_g_surj
  -- Lying over `m₀` along the integral injective map `S₀_g → S_g`!
  have hbot_le : (⊥ : Ideal S_g).comap (algebraMap S₀_g S_g) ≤ m₀ := by
    intro x hx
    have h0 : algebraMap S₀_g S_g x = 0 := hx
    have : x = 0 := hψ_g_inj (by simpa using h0)
    rw [this]; exact Ideal.zero_mem m₀
  obtain ⟨Q_max, -, hQ_prime, hQ_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral m₀ (⊥ : Ideal S_g) hbot_le
  have hQ_isMax : Q_max.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q_max (hQ_over.symm ▸ hm₀_max)
  letI : Field (S_g ⧸ Q_max) := Ideal.Quotient.field Q_max
  -- `S_g ⧸ Q_max` is algebraic over `S₀_g ⧸ m₀ ≃ F`, hence isomorphic to `F` (since `F` is alg closed)!
  let incQ : S₀_g ⧸ m₀ →+* S_g ⧸ Q_max :=
    Ideal.quotientMap Q_max (algebraMap S₀_g S_g) hQ_over.symm.le
  let eF : (S₀_g ⧸ m₀) ≃+* F := RingHom.quotientKerEquivOfSurjective hp₀_g_surj
  let jF : F →+* S_g ⧸ Q_max := incQ.comp eF.symm.toRingHom
  have hjF_int : jF.IsIntegral := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, hP_monic, hP_eval⟩ := hInt.isIntegral z
    refine ⟨P.map (eF.toRingHom.comp (Ideal.Quotient.mk m₀)), hP_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : jF.comp (eF.toRingHom.comp (Ideal.Quotient.mk m₀)) =
        (Ideal.Quotient.mk Q_max).comp (algebraMap S₀_g S_g) := by
      ext x
      change incQ (eF.symm (eF (Ideal.Quotient.mk m₀ x))) = _
      rw [eF.symm_apply_apply]
      rfl
    rw [hcomp]
    have h2 := Polynomial.hom_eval₂ P (algebraMap S₀_g S_g) (Ideal.Quotient.mk Q_max) z
    rw [← h2, hP_eval, map_zero]
  have hjF_bij : Function.Bijective jF :=
    ⟨jF.injective, IsAlgClosed.algebraMap_surjective_of_isIntegral' jF hjF_int⟩
  let eQ : (S_g ⧸ Q_max) ≃+* F := (RingEquiv.ofBijective jF hjF_bij).symm
  -- Build `q : S →ₐ[F] F` as `eQ ∘ mk Q_max ∘ locS`!
  have hq_comp_S₀ : ∀ a : S₀, eQ (Ideal.Quotient.mk Q_max (locS (ψ a))) = p₀ a := by
    intro a
    apply (RingEquiv.ofBijective jF hjF_bij).injective
    rw [RingEquiv.apply_symm_apply]
    symm
    change incQ (eF.symm (p₀ a)) = Ideal.Quotient.mk Q_max (locS (ψ a))
    have he : eF (Ideal.Quotient.mk m₀ (algebraMap S₀ S₀_g a)) = p₀ a := hp₀_g_comp a
    rw [← he, eF.symm_apply_apply]
    change Ideal.Quotient.mk Q_max (algebraMap S₀_g S_g (algebraMap S₀ S₀_g a)) = _
    rw [show algebraMap S₀_g S_g (algebraMap S₀ S₀_g a) = locS (ψ a) from hψ_g_comp a]
  let q : S →ₐ[F] F :=
    { toRingHom := eQ.toRingHom.comp ((Ideal.Quotient.mk Q_max).comp locS.toRingHom)
      commutes' := fun r => by
        have h1 := hq_comp_S₀ (algebraMap F S₀ r)
        have h2 : ψ (algebraMap F S₀ r) = algebraMap F S r := ψF.commutes r
        rw [h2, p₀.commutes] at h1
        exact h1 }
  refine ⟨q, ?_⟩
  ext b
  have h1 := hq_comp_S₀ (MvPolynomial.C b)
  have h2 : ψ (MvPolynomial.C b) = φ b := by rw [MvPolynomial.aeval_C]; rfl
  have h3 : p₀ (MvPolynomial.C b) = p b := by
    change MvPolynomial.eval₂Hom p.toRingHom c (MvPolynomial.C b) = p b
    rw [MvPolynomial.eval₂Hom_C]; rfl
  rw [h2, h3] at h1
  exact h1

/-! ## Section 2: Descending Chains of Prime Ideals Stabilize -/

/-- Any `r + 1` elements of an `r`-generated `F`-algebra `B` are `F`-algebraically dependent. -/
private lemma not_algIndep_succ_of_adjoin {F B : Type*} [Field F] [CommRing B] [Algebra F B]
    {r : ℕ} (y : Fin r → B) (hy : Algebra.adjoin F (Set.range y) = ⊤)
    (z : Fin (r + 1) → B) : ¬ AlgebraicIndependent F z := by
  classical
  intro hind
  -- Express each `z i` as `MvPolynomial.aeval y (P i)` for some `P i ∈ MvPolynomial (Fin r) F`.
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := F) y) := by
    intro b
    have hb : b ∈ Algebra.adjoin F (Set.range y) := by rw [hy]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨j, rfl⟩; exact ⟨MvPolynomial.X j, by simp⟩
    · intro c; exact ⟨MvPolynomial.C c, by simp⟩
    · intro a₁ a₂ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩; exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]⟩
    · intro a₁ a₂ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩; exact ⟨p₁ * p₂, by rw [map_mul, hp₁, hp₂]⟩
  choose P hP using fun i => hsurj (z i)
  let D : ℕ := Finset.univ.sup (fun i => (P i).totalDegree)
  let M : ℕ := (r + 1) * D + 1
  let N : ℕ := M ^ r + 1
  have hN_pos : 1 ≤ N := Nat.le_add_left 1 _
  -- Index set of monomials in `z` of individual degree `< N` has size `N ^ (r + 1)`.
  let I_z := Fin (r + 1) → Fin N
  -- Index set of monomials in `y` of individual degree `< M * N` has size `(M * N) ^ r`.
  let I_y := Fin r → Fin (M * N)
  let monY : I_y → B := fun e => ∏ j : Fin r, y j ^ (e j).val
  let W : Submodule F B := Submodule.span F (Set.range monY)
  have hW_fin : FiniteDimensional F W := FiniteDimensional.span_of_finite F (Set.finite_range monY)
  have hW_rank : Module.finrank F W ≤ Fintype.card I_y := by
    calc Module.finrank F W ≤ (Set.range monY).toFinset.card := by
          have := finrank_span_le_card (R := F) (Set.range monY)
          simpa [W] using this
      _ ≤ Fintype.card I_y := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
  -- Every monomial `∏ i, z i ^ (a i)` (`a : I_z`) lies in `W`!
  have hmem_W : ∀ a : I_z, (∏ i : Fin (r + 1), z i ^ (a i).val) ∈ W := by
    intro a
    let Q : MvPolynomial (Fin r) F := ∏ i : Fin (r + 1), (P i) ^ (a i).val
    have hQ_val : MvPolynomial.aeval y Q = ∏ i : Fin (r + 1), z i ^ (a i).val := by
      simp [Q, map_prod, map_pow, hP]
    rw [← hQ_val, MvPolynomial.as_sum Q, map_sum]
    refine Submodule.sum_mem W fun d hd => ?_
    rw [MvPolynomial.aeval_monomial]
    have hdeg_le : d.sum (fun _ k => k) ≤ Q.totalDegree := MvPolynomial.le_totalDegree hd
    have hQ_deg : Q.totalDegree ≤ (r + 1) * N * D := by
      calc Q.totalDegree ≤ ∑ i : Fin (r + 1), ((P i) ^ (a i).val).totalDegree :=
            MvPolynomial.totalDegree_finset_prod _ _
        _ ≤ ∑ i : Fin (r + 1), (a i).val * (P i).totalDegree := by
            apply Finset.sum_le_sum; intro i _; exact MvPolynomial.totalDegree_pow _ _
        _ ≤ ∑ _i : Fin (r + 1), N * D := by
            apply Finset.sum_le_sum; intro i _
            exact Nat.mul_le_mul (le_of_lt (a i).2) (Finset.le_sup (f := fun j => (P j).totalDegree) (Finset.mem_univ i))
        _ = (r + 1) * (N * D) := by simp
        _ = (r + 1) * N * D := by ring
    have hd_lt : ∀ j : Fin r, d j < M * N := by
      intro j
      have hj1 : d j ≤ d.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        by_cases hj : j ∈ d.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
        · rw [Finsupp.not_mem_support_iff.mp hj]; exact Nat.zero_le _
      have hj2 : d j ≤ (r + 1) * N * D := le_trans hj1 (le_trans hdeg_le hQ_deg)
      have hj3 : (r + 1) * N * D < M * N := by
        dsimp only [M]; nlinarith
      exact lt_of_le_of_lt hj2 hj3
    let e : I_y := fun j => ⟨d j, hd_lt j⟩
    have hprod : d.prod (fun j k => y j ^ k) = monY e := by
      simp only [monY, e, Finsupp.prod]
      apply Finset.prod_subset (Finset.subset_univ d.support)
      intro j _ hj
      rw [Finsupp.not_mem_support_iff.mp hj, pow_zero]
    rw [hprod, ← Algebra.smul_def]
    exact Submodule.smul_mem W _ (Submodule.subset_span ⟨e, rfl⟩)
  -- The `I_z`-indexed family `a ↦ ⟨∏ i, z i ^ (a i), hmem_W a⟩` in `W` is `F`-linearly independent (from `hind`),
  -- contradicting `card I_z = N ^ (r + 1) > (M * N) ^ r ≥ finrank F W`!
  let monZ : I_z → W := fun a => ⟨∏ i : Fin (r + 1), z i ^ (a i).val, hmem_W a⟩
  have hLI : LinearIndependent F monZ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∑ a : I_z, c a • (∏ i : Fin (r + 1), z i ^ (a i).val) = 0 := by
      simpa [monZ] using congr_arg Subtype.val hc
    let poly : MvPolynomial (Fin (r + 1)) F :=
      ∑ a : I_z, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).val)) (c a)
    have hpoly_zero : MvPolynomial.aeval z poly = 0 := by
      simp only [poly, map_sum, MvPolynomial.aeval_monomial]
      convert hval using 2 with a
      rw [Algebra.smul_def]
      congr 1
      simp only [Finsupp.prod]
      have hsub := Finset.prod_subset (Finset.subset_univ (Finsupp.equivFunOnFinite.symm (fun i => (a i).val)).support)
        (f := fun i => z i ^ (a i).val) (fun i _ hi => by
          have h0 : (a i).val = 0 := by simpa [Finsupp.not_mem_support_iff] using hi
          dsimp only; rw [h0, pow_zero])
      rw [← hsub]
      apply Finset.prod_congr rfl; intro i _; simp
    have hpoly_eq0 : poly = 0 := by
      have := (algebraicIndependent_iff.mp hind) poly hpoly_zero
      exact this
    intro a
    have hcoeff := congr_arg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i => (a i).val))) hpoly_eq0
    simp only [poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single a] at hcoeff
    · simpa using hcoeff
    · intro b _ hba
      have hne : Finsupp.equivFunOnFinite.symm (fun i => (b i).val) ≠
          Finsupp.equivFunOnFinite.symm (fun i => (a i).val) := by
        intro heq
        apply hba
        have hf := congr_arg Finsupp.equivFunOnFinite heq
        simp only [Equiv.apply_symm_apply] at hf
        ext i; exact congr_fun hf i
      simp [hne]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hcard_le : Fintype.card I_z ≤ Module.finrank F W := hLI.fintype_card_le_finrank
  have hcard_lt : Fintype.card I_y < Fintype.card I_z := by
    simp only [I_y, I_z, Fintype.card_fun, Fintype.card_fin]
    calc (M * N) ^ r = M ^ r * N ^ r := mul_pow M N r
      _ < N * N ^ r := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (M ^ r)) (pow_pos hN_pos r)
      _ = N ^ (r + 1) := by rw [pow_succ']
  omega

/-- If `P ⊊ Q` are prime ideals of an `F`-algebra `B`, then any `F`-algebraically independent
`d`-tuple in `B ⧸ Q` lifts to an `F`-algebraically independent `(d + 1)`-tuple in `B ⧸ P`. -/
private lemma lift_algIndep_of_prime_lt {F B : Type*} [Field F] [CommRing B] [Algebra F B]
    {P Q : Ideal B} [P.IsPrime] [Q.IsPrime] (hPQ : P < Q)
    {d : ℕ} (t : Fin d → B ⧸ Q) (ht : AlgebraicIndependent F t) :
    ∃ s : Fin (d + 1) → B ⧸ P, AlgebraicIndependent F s := by
  classical
  let π : B ⧸ P →ₐ[F] B ⧸ Q :=
    Ideal.Quotient.liftₐ P (Ideal.Quotient.mkₐ F Q) (fun b hb =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr (le_of_lt hPQ hb))
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk P b, rfl⟩
  choose s₀ hs₀ using fun i => hπ_surj (t i)
  -- Pick `z ∈ B ⧸ P` with `z ≠ 0` and `π z = 0`.
  have hnotle : ¬ Q ≤ P := not_le_of_gt hPQ
  rw [SetLike.not_le_iff_exists] at hnotle
  obtain ⟨q₀, hq₀Q, hq₀P⟩ := hnotle
  let z : B ⧸ P := Ideal.Quotient.mk P q₀
  have hz_ne : z ≠ 0 := fun h0 => hq₀P ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hπz : π z = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hq₀Q
  let s : Fin (d + 1) → B ⧸ P := Fin.cons z s₀
  refine ⟨s, ?_⟩
  rw [algebraicIndependent_iff]
  intro f hf
  by_contra hf_ne
  -- Convert `f ∈ MvPolynomial (Fin (d + 1)) F` to `q ∈ Polynomial (MvPolynomial (Fin d) F)` via `finSuccEquiv`.
  let eqv := MvPolynomial.finSuccEquiv F d
  -- Take a nonzero polynomial `q ∈ Polynomial (MvPolynomial (Fin d) F)` of MINIMAL `natDegree` killed by `(z, s₀)`!
  let kills : Polynomial (MvPolynomial (Fin d) F) → Prop := fun q =>
    q ≠ 0 ∧ MvPolynomial.aeval s (eqv.symm q) = 0
  have hex : ∃ n, ∃ q, kills q ∧ q.natDegree = n :=
    ⟨(eqv f).natDegree, eqv f, ⟨fun h0 => hf_ne (eqv.injective (by simpa using h0)),
      by simpa using hf⟩, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨q, ⟨hq_ne, hq_kill⟩, hq_deg⟩ := Nat.find_spec hex
  -- Look at the constant term `c₀ := q.coeff 0 ∈ MvPolynomial (Fin d) F`.
  have hc₀_zero : MvPolynomial.aeval t (q.coeff 0) = 0 := by
    -- Apply `π` to `MvPolynomial.aeval s (eqv.symm q) = 0`!
    have hπ_kill : MvPolynomial.aeval (π ∘ s) (eqv.symm q) = 0 := by
      have h1 := congr_arg π hq_kill
      rw [map_zero] at h1
      have hcomp : π.comp (MvPolynomial.aeval s) = MvPolynomial.aeval (π ∘ s) := by
        apply MvPolynomial.algHom_ext; intro i; simp
      rwa [← AlgHom.comp_apply, hcomp] at h1
    -- For any `r ∈ Polynomial (MvPolynomial (Fin d) F)`, `aeval (Fin.cons 0 t) (eqv.symm r) = aeval t (r.coeff 0)`!
    have hπs : π ∘ s = Fin.cons 0 t := by
      ext i
      cases i using Fin.cases with
      | zero => simp [s, hπz]
      | succ j => simp [s, hs₀]
    rw [hπs] at hπ_kill
    have heval0 : ∀ r : Polynomial (MvPolynomial (Fin d) F),
        MvPolynomial.aeval (Fin.cons (0 : B ⧸ Q) t) (eqv.symm r) = MvPolynomial.aeval t (r.coeff 0) := by
      intro r
      induction r using Polynomial.induction_on' with
      | h_add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | h_monomial k a =>
        have hmon : eqv.symm (Polynomial.monomial k a) =
            MvPolynomial.X 0 ^ k * MvPolynomial.rename Fin.succ a := by
          apply eqv.injective
          rw [eqv.apply_symm_apply, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero]
          have hren : eqv (MvPolynomial.rename Fin.succ a) = Polynomial.C a := by
            induction a using MvPolynomial.induction_on with
            | h_C c =>
              rw [MvPolynomial.rename_C]
              change eqv (algebraMap F (MvPolynomial (Fin (d + 1)) F) c) = Polynomial.C (MvPolynomial.C c)
              rw [AlgEquiv.commutes]; rfl
            | h_add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
            | h_X p j hp =>
              simp only [map_mul, MvPolynomial.rename_X, hp, eqv, MvPolynomial.finSuccEquiv_X_succ]
          rw [hren, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hmon, map_mul, map_pow, MvPolynomial.aeval_X, Fin.cons_zero, MvPolynomial.aeval_rename]
        have hcomp : Fin.cons (0 : B ⧸ Q) t ∘ Fin.succ = t := by ext j; simp
        rw [hcomp]
        cases k with
        | zero => simp
        | succ k' => simp
    rwa [heval0 q] at hπ_kill
  have hc₀_eq0 : q.coeff 0 = 0 := (algebraicIndependent_iff.mp ht) (q.coeff 0) hc₀_zero
  -- Therefore `Polynomial.X ∣ q`, so `q = X * q'` with `q' ≠ 0` and `q'.natDegree < q.natDegree`!
  have hX_dvd : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr hc₀_eq0
  obtain ⟨q', hqq'⟩ := hX_dvd
  have hq'_ne : q' ≠ 0 := fun h0 => hq_ne (by rw [hqq', h0, mul_zero])
  have hq'_deg : q'.natDegree < n₀ := by
    show q'.natDegree < Nat.find hex
    rw [← hq_deg, hqq', Polynomial.natDegree_X_mul hq'_ne]; omega
  have hq'_kill : MvPolynomial.aeval s (eqv.symm q') = 0 := by
    have hX0 : eqv.symm (Polynomial.X * q') = MvPolynomial.X 0 * eqv.symm q' := by
      apply eqv.injective
      rw [eqv.apply_symm_apply, map_mul, MvPolynomial.finSuccEquiv_X_zero, eqv.apply_symm_apply]
    rw [hqq', hX0, map_mul, MvPolynomial.aeval_X] at hq_kill
    change z * MvPolynomial.aeval s (eqv.symm q') = 0 at hq_kill
    exact (mul_eq_zero.mp hq_kill).resolve_left hz_ne
  exact Nat.find_min hex hq'_deg ⟨q', ⟨hq'_ne, hq'_kill⟩, rfl⟩

/-- Any descending chain of prime ideals in an `r`-generated `F`-algebra `B`
stabilizes by step `r`: `∃ k ≤ r, P k = P (k + 1)`. -/
theorem prime_chain_stabilizes {F B : Type*} [Field F] [CommRing B] [Algebra F B]
    {r : ℕ} (y : Fin r → B) (hy : Algebra.adjoin F (Set.range y) = ⊤)
    (P : ℕ → Ideal B) (hprime : ∀ k, (P k).IsPrime) (hanti : ∀ k, P (k + 1) ≤ P k) :
    ∃ k ≤ r, P k = P (k + 1) := by
  by_contra h
  push_neg at h
  have hlt : ∀ k ≤ r, P (k + 1) < P k := fun k hk => lt_of_le_of_ne (hanti k) (h k hk).symm
  -- Build by induction on `m ≤ r + 1` an `F`-alg-independent `m`-tuple in `B ⧸ P m`!
  have hind : ∀ m ≤ r + 1, ∃ s : Fin m → B ⧸ P m, AlgebraicIndependent F s := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_⟩
      rw [algebraicIndependent_iff]
      intro f hf
      have hconst : f = MvPolynomial.C (MvPolynomial.coeff 0 f) := by
        ext m; have hm : m = 0 := by ext i; exact Fin.elim0 i
        subst hm; simp
      rw [hconst] at hf ⊢
      simp only [MvPolynomial.aeval_C] at hf
      haveI : (P 0).IsPrime := hprime 0
      haveI : Nontrivial (B ⧸ P 0) := Ideal.Quotient.nontrivial (hprime 0).ne_top
      have h0 : MvPolynomial.coeff 0 f = 0 := (algebraMap F (B ⧸ P 0)).injective (by simpa using hf)
      rw [h0, map_zero]
    | succ m ih =>
      intro hm
      obtain ⟨t, ht⟩ := ih (Nat.le_of_succ_le hm)
      haveI : (P (m + 1)).IsPrime := hprime (m + 1)
      haveI : (P m).IsPrime := hprime m
      exact lift_algIndep_of_prime_lt (hlt m (Nat.le_of_succ_le_succ hm)) t ht
  obtain ⟨s, hs⟩ := hind (r + 1) le_rfl
  -- `B ⧸ P (r + 1)` is generated over `F` by `r` elements `Ideal.Quotient.mk (P (r + 1)) ∘ y`!
  have hy_quot : Algebra.adjoin F (Set.range (fun i => Ideal.Quotient.mk (P (r + 1)) (y i))) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hb : b ∈ Algebra.adjoin F (Set.range y) := by rw [hy]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
    · intro c; exact Subalgebra.algebraMap_mem _ c
    · intro a₁ a₂ _ _ h₁ h₂; rw [map_add]; exact Subalgebra.add_mem _ h₁ h₂
    · intro a₁ a₂ _ _ h₁ h₂; rw [map_mul]; exact Subalgebra.mul_mem _ h₁ h₂
  exact not_algIndep_succ_of_adjoin _ hy_quot s hs

/-! ## Section 3: Fixed-Field Descent for `G`-Invariant Subspaces -/

/-- If `K / F` is a field extension, `G` acts on `K` by `F`-algebra automorphisms with fixed field `F`,
`V` is an `F`-vector space, and `W : Submodule K (K ⊗[F] V)` is invariant under `g ⊗ id_V` for all `g`,
then `W ∩ (1 ⊗ V) = 0` implies `W = ⊥`. -/
theorem invariant_subspace_eq_bot_of_fixedField
    {F K V G : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module F V]
    (act : G → (K ≃ₐ[F] K))
    (hfix : ∀ c : K, (∀ g : G, act g c = c) → c ∈ Set.range (algebraMap F K))
    (W : Submodule K (K ⊗[F] V))
    (hW_inv : ∀ (g : G) (w : K ⊗[F] V), w ∈ W →
      TensorProduct.map (act g).toLinearMap (LinearMap.id : V →ₗ[F] V) w ∈ W)
    (hW_cap : ∀ v : V, (1 : K) ⊗ₜ[F] v ∈ W → v = 0) :
    W = ⊥ := by
  classical
  -- Pick an `F`-basis `bV` of `V`; then `1 ⊗ₜ bV i` is a `K`-basis of `K ⊗[F] V`!
  let bV := Basis.ofVectorSpace F V
  -- Suppose `W ≠ ⊥`; pick a nonzero `w ∈ W` with minimal support size `|(tensorCoordMap bV w).support|`!
  by_contra hW_ne
  have hex : ∃ n : ℕ, ∃ w : K ⊗[F] V, w ∈ W ∧ w ≠ 0 ∧ (tensorCoordMap bV w).support.card = n := by
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    exact ⟨(tensorCoordMap bV w).support.card, w, hwW, hw0, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨w, hwW, hw0, hw_card⟩ := Nat.find_spec hex
  let fw := tensorCoordMap bV w
  have hfw_ne : fw ≠ 0 := fun h0 => hw0 (tensorCoordMap_injective bV (by simpa [fw] using h0))
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hfw_ne
  have hc₀ : fw i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  -- Rescale `w` by `(fw i₀)⁻¹` so the `i₀`-coordinate is `1`!
  let w₁ : K ⊗[F] V := (fw i₀)⁻¹ • w
  have hw₁W : w₁ ∈ W := Submodule.smul_mem W _ hwW
  have hcoord_smul : ∀ (a : K) (x : K ⊗[F] V) (i),
      tensorCoordMap bV (a • x) i = a * tensorCoordMap bV x i := by
    intro a x i
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c v =>
      rw [TensorProduct.smul_tmul', tensorCoordMap_tmul_apply, tensorCoordMap_tmul_apply,
        smul_eq_mul, Algebra.smul_def, Algebra.smul_def]
      ring
    | add x₁ x₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂, mul_add]
  have hfw₁_i₀ : tensorCoordMap bV w₁ i₀ = 1 := by
    rw [hcoord_smul]; exact inv_mul_cancel₀ hc₀
  have hfw₁_supp : (tensorCoordMap bV w₁).support = fw.support := by
    ext i
    simp only [Finsupp.mem_support_iff, w₁, hcoord_smul, mul_ne_zero_iff, inv_ne_zero, hc₀,
      not_false_eq_true, true_and]
    exact and_iff_right (inv_ne_zero hc₀)
  -- Check if EVERY coordinate `tensorCoordMap bV w₁ i` is fixed by ALL `g : G`!
  have hall_fix : ∀ i, ∀ g : G, act g (tensorCoordMap bV w₁ i) = tensorCoordMap bV w₁ i := by
    intro i g
    -- Compute coordinates of `w₂ := (act g ⊗ id) w₁ - w₁ ∈ W`.
    let w₂ : K ⊗[F] V := TensorProduct.map (act g).toLinearMap LinearMap.id w₁ - w₁
    have hw₂W : w₂ ∈ W := Submodule.sub_mem W (hW_inv g w₁ hw₁W) hw₁W
    have hcoord_act : ∀ (x : K ⊗[F] V) (j),
        tensorCoordMap bV (TensorProduct.map (act g).toLinearMap LinearMap.id x) j =
        act g (tensorCoordMap bV x j) := by
      intro x j
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul c v =>
        simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, LinearMap.id_apply,
          tensorCoordMap_tmul_apply, map_smul]
      | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
    have hcoord_w₂ : ∀ j, tensorCoordMap bV w₂ j =
        act g (tensorCoordMap bV w₁ j) - tensorCoordMap bV w₁ j := by
      intro j; simp [w₂, map_sub, hcoord_act]
    by_contra hne
    have hw₂_ne : w₂ ≠ 0 := by
      intro h0
      have h1 : tensorCoordMap bV w₂ i = 0 := by rw [h0, map_zero]; rfl
      rw [hcoord_w₂] at h1
      exact hne (sub_eq_zero.mp h1)
    have hsupp_ssub : (tensorCoordMap bV w₂).support ⊂ (tensorCoordMap bV w₁).support := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro j hj
        rw [Finsupp.mem_support_iff, hcoord_w₂] at hj
        rw [Finsupp.mem_support_iff]
        intro h0; rw [h0, map_zero, sub_zero] at hj; exact hj rfl
      · intro heq
        have hi₀_in : i₀ ∈ (tensorCoordMap bV w₂).support := by
          rw [heq, hfw₁_supp]; exact hi₀
        rw [Finsupp.mem_support_iff, hcoord_w₂, hfw₁_i₀, map_one, sub_self] at hi₀_in
        exact hi₀_in rfl
    have hcard_lt : (tensorCoordMap bV w₂).support.card < n₀ := by
      show (tensorCoordMap bV w₂).support.card < Nat.find hex
      rw [← hw_card, ← hfw₁_supp]
      exact Finset.card_lt_card hsupp_ssub
    exact Nat.find_min hex hcard_lt ⟨w₂, hw₂W, hw₂_ne, rfl⟩
  -- Hence every coordinate lies in `Set.range (algebraMap F K)`, so `w₁ = 1 ⊗ₜ v` for some `v ∈ V`!
  choose c hc using fun i => hfix (tensorCoordMap bV w₁ i) (hall_fix i)
  let v : V := ∑ i ∈ (tensorCoordMap bV w₁).support, c i • bV i
  have hw₁_eq : w₁ = (1 : K) ⊗ₜ[F] v := by
    rw [← tensorCoordMap_reconstruct bV w₁]
    simp only [v, TensorProduct.tmul_sum, Finsupp.sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← hc i, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  have hv0 : v = 0 := hW_cap v (hw₁_eq ▸ hw₁W)
  have hw₁_0 : w₁ = 0 := by rw [hw₁_eq, hv0, TensorProduct.tmul_zero]
  have h10 : (1 : K) = 0 := by
    rw [← hfw₁_i₀, hw₁_0, map_zero]; rfl
  exact one_ne_zero h10

/-! ## Section 4: Rosenlicht's Unit Lemma (`(F ⊗[ℂ] R)ˣ = Fˣ · Rˣ`) -/

private lemma extendDerivToFrac_wd {D : Type*} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (δ : Derivation ℂ D D) (a₁ a₂ : D) (b₁ b₂ : nonZeroDivisors D)
    (hdiv : algebraMap D (FractionRing D) a₁ / algebraMap D (FractionRing D) b₁.1 =
      algebraMap D (FractionRing D) a₂ / algebraMap D (FractionRing D) b₂.1) :
    let ι := algebraMap D (FractionRing D)
    (ι (δ a₁) * ι b₁.1 - ι a₁ * ι (δ b₁.1)) / (ι b₁.1) ^ 2 =
    (ι (δ a₂) * ι b₂.1 - ι a₂ * ι (δ b₂.1)) / (ι b₂.1) ^ 2 := by
  intro ι
  have hι_inj : Function.Injective ι := IsFractionRing.injective D (FractionRing D)
  have hb₁ : ι b₁.1 ≠ 0 := fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp b₁.2 (hι_inj (by simpa using h0))
  have hb₂ : ι b₂.1 ≠ 0 := fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp b₂.2 (hι_inj (by simpa using h0))
  have heq' : ι a₁ * ι b₂.1 = ι a₂ * ι b₁.1 := (div_eq_div_iff hb₁ hb₂).mp hdiv
  have heq : a₁ * b₂.1 = a₂ * b₁.1 := hι_inj (by simpa only [map_mul] using heq')
  have hdeq : δ a₁ * b₂.1 + a₁ * δ b₂.1 = δ a₂ * b₁.1 + a₂ * δ b₁.1 := by
    have := congr_arg δ heq
    simp only [δ.leibniz, smul_eq_mul] at this
    linear_combination this
  have hdeq' : ι (δ a₁) * ι b₂.1 + ι a₁ * ι (δ b₂.1) = ι (δ a₂) * ι b₁.1 + ι a₂ * ι (δ b₁.1) := by
    simpa only [map_add, map_mul] using congr_arg ι hdeq
  rw [div_eq_div_iff (pow_ne_zero 2 hb₁) (pow_ne_zero 2 hb₂)]
  linear_combination (ι b₁.1 * ι b₂.1) * hdeq' - (ι b₁.1 * ι (δ b₂.1) + ι (δ b₁.1) * ι b₂.1) * heq'

/-- Extend a `ℂ`-derivation on an integral domain `D` to its fraction field `FractionRing D`
via the quotient rule `D(a / b) = (D a * b - a * D b) / b^2`. -/
private noncomputable def extendDerivToFrac {D : Type*} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (δ : Derivation ℂ D D) : Derivation ℂ (FractionRing D) (FractionRing D) := by
  classical
  let ι := algebraMap D (FractionRing D)
  have hι_inj : Function.Injective ι := IsFractionRing.injective D (FractionRing D)
  have hι_ne : ∀ b : nonZeroDivisors D, ι b.1 ≠ 0 := fun b h0 =>
    mem_nonZeroDivisors_iff_ne_zero.mp b.2 (hι_inj (by simpa using h0))
  have hsurj : ∀ x : FractionRing D, ∃ p : D × nonZeroDivisors D, ι p.1 / ι p.2.1 = x := fun x => by
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := D) x
    exact ⟨⟨a, ⟨b, hb⟩⟩, h⟩
  let toFun : FractionRing D → FractionRing D := fun x =>
    let p := Classical.choose (hsurj x)
    (ι (δ p.1) * ι p.2.1 - ι p.1 * ι (δ p.2.1)) / (ι p.2.1) ^ 2
  have htoFun_div : ∀ (a : D) (b : nonZeroDivisors D),
      toFun (ι a / ι b.1) = (ι (δ a) * ι b.1 - ι a * ι (δ b.1)) / (ι b.1) ^ 2 := by
    intro a b
    dsimp only [toFun]
    exact extendDerivToFrac_wd δ _ a _ b (Classical.choose_spec (hsurj (ι a / ι b.1)))
  have hadd : ∀ x y, toFun (x + y) = toFun x + toFun y := fun x y => by
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := hsurj x
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := hsurj y
    have hb₁ : ι b₁.1 ≠ 0 := hι_ne b₁
    have hb₂ : ι b₂.1 ≠ 0 := hι_ne b₂
    have hsum : ι a₁ / ι b₁.1 + ι a₂ / ι b₂.1 = ι (a₁ * b₂.1 + a₂ * b₁.1) / ι (b₁ * b₂).1 := by
      simp only [Submonoid.coe_mul, map_add, map_mul]; field_simp [hb₁, hb₂]
    rw [hsum, htoFun_div, htoFun_div, htoFun_div]
    simp only [Submonoid.coe_mul, map_add, map_mul, δ.leibniz, smul_eq_mul]
    field_simp [hb₁, hb₂]; ring
  have hsmul : ∀ (c : ℂ) (x : FractionRing D), toFun (c • x) = c • toFun x := fun c x => by
    obtain ⟨⟨a, b⟩, rfl⟩ := hsurj x
    have hb : ι b.1 ≠ 0 := hι_ne b
    have hsm : c • (ι a / ι b.1) = ι (c • a) / ι b.1 := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ D (FractionRing D)]
      ring
    rw [hsm, htoFun_div, htoFun_div, Derivation.map_smul]
    simp only [Algebra.smul_def, map_mul]
    have hc : ι (algebraMap ℂ D c) = algebraMap ℂ (FractionRing D) c :=
      (IsScalarTower.algebraMap_apply ℂ D (FractionRing D) c).symm
    rw [hc]; field_simp [hb]; ring
  have hone : toFun 1 = 0 := by
    have h1 : (1 : FractionRing D) = ι 1 / ι (1 : nonZeroDivisors D).1 := by simp
    rw [h1, htoFun_div, Derivation.map_one_eq_zero]; simp
  have hleib : ∀ x y, toFun (x * y) = x • toFun y + y • toFun x := fun x y => by
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := hsurj x
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := hsurj y
    have hb₁ : ι b₁.1 ≠ 0 := hι_ne b₁
    have hb₂ : ι b₂.1 ≠ 0 := hι_ne b₂
    have hmul : (ι a₁ / ι b₁.1) * (ι a₂ / ι b₂.1) = ι (a₁ * a₂) / ι (b₁ * b₂).1 := by
      simp only [Submonoid.coe_mul, map_mul]; ring
    rw [hmul, htoFun_div, htoFun_div, htoFun_div]
    simp only [Submonoid.coe_mul, map_add, map_mul, δ.leibniz, smul_eq_mul]
    field_simp [hb₁, hb₂]; ring
  exact
    { toFun := toFun
      map_add' := hadd
      map_smul' := hsmul
      map_one_eq_zero' := hone
      leibniz' := hleib }

private lemma extendDerivToFrac_algebraMap {D : Type*} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (δ : Derivation ℂ D D) (a : D) :
    extendDerivToFrac δ (algebraMap D (FractionRing D) a) =
      algebraMap D (FractionRing D) (δ a) := by
  classical
  let ι := algebraMap D (FractionRing D)
  have h1 : ι a = ι a / ι (1 : nonZeroDivisors D).1 := by simp
  have hsurj : ∀ x : FractionRing D, ∃ p : D × nonZeroDivisors D, ι p.1 / ι p.2.1 = x := fun x => by
    obtain ⟨u, v, hv, h⟩ := IsFractionRing.div_surjective (A := D) x
    exact ⟨⟨u, ⟨v, hv⟩⟩, h⟩
  -- Since `extendDerivToFrac δ` evaluates via `Classical.choose`, use the quotient rule identity directly!
  have hspec := Classical.choose_spec (hsurj (ι a))
  have hdef : extendDerivToFrac δ (ι a) =
      let p := Classical.choose (hsurj (ι a))
      (ι (δ p.1) * ι p.2.1 - ι p.1 * ι (δ p.2.1)) / (ι p.2.1) ^ 2 := rfl
  rw [hdef]
  set p := Classical.choose (hsurj (ι a))
  have hb : ι p.2.1 ≠ 0 := fun h0 =>
    mem_nonZeroDivisors_iff_ne_zero.mp p.2.2 (IsFractionRing.injective D (FractionRing D) (by
      change algebraMap D (FractionRing D) p.2.1 = 0 at h0; rw [map_zero]; exact h0))
  have heq' : ι p.1 = ι a * ι p.2.1 := (div_eq_iff hb).mp hspec
  have heq : p.1 = a * p.2.1 := IsFractionRing.injective D (FractionRing D) (by simpa [map_mul] using heq')
  have hdeq : δ p.1 = δ a * p.2.1 + a * δ p.2.1 := by
    have := congr_arg δ heq
    simp only [δ.leibniz, smul_eq_mul] at this
    linear_combination this
  have hdeq' : ι (δ p.1) = ι (δ a) * ι p.2.1 + ι a * ι (δ p.2.1) := by
    simpa [map_add, map_mul] using congr_arg ι hdeq
  dsimp only
  rw [hdeq', heq']
  field_simp [hb]; ring

/-- Apply a `ℂ`-derivation `D : E → E` coefficientwise to polynomials in `Polynomial E`. -/
private noncomputable def mapDerivPoly {E : Type*} [Field E] [Algebra ℂ E]
    (D : Derivation ℂ E E) : Derivation ℂ (Polynomial E) (Polynomial E) := by
  classical
  let mapD_lin : Polynomial E →ₗ[ℂ] Polynomial E :=
    { toFun := fun Q => ∑ k ∈ Q.support, Polynomial.monomial k (D (Q.coeff k))
      map_add' := fun Q₁ Q₂ => by
        ext k
        simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_add,
          Finset.sum_ite_eq']
        by_cases h1 : k ∈ Q₁.support <;> by_cases h2 : k ∈ Q₂.support <;>
          by_cases h12 : k ∈ (Q₁ + Q₂).support <;>
          simp_all [Polynomial.mem_support_iff, map_add, map_zero]
        rw [← map_add, h12, map_zero]
      map_smul' := fun c Q => by
        ext k
        simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_smul,
          RingHom.id_apply, Finset.sum_ite_eq']
        by_cases h1 : k ∈ (c • Q).support <;> by_cases h2 : k ∈ Q.support <;>
          simp_all [Polynomial.mem_support_iff, Derivation.map_smul, map_zero] }
  have hcoeff : ∀ (Q : Polynomial E) (k : ℕ), (mapD_lin Q).coeff k = D (Q.coeff k) := by
    intro Q k
    simp only [mapD_lin, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finset_sum_coeff,
      Polynomial.coeff_monomial, Finset.sum_ite_eq']
    by_cases hk : k ∈ Q.support
    · simp [hk]
    · simp [hk, Polynomial.not_mem_support_iff.mp hk, map_zero]
  exact
    { toLinearMap := mapD_lin
      map_one_eq_zero' := by
        ext k; change (mapD_lin 1).coeff k = 0
        rw [hcoeff, Polynomial.coeff_one]; split_ifs <;> simp [Derivation.map_one_eq_zero, map_zero]
      leibniz' := fun Q₁ Q₂ => by
        ext k; change (mapD_lin (Q₁ * Q₂)).coeff k = (Q₁ • mapD_lin Q₂ + Q₂ • mapD_lin Q₁).coeff k
        rw [hcoeff, Polynomial.coeff_add, smul_eq_mul, smul_eq_mul, mul_comm Q₂ (mapD_lin Q₁),
          Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; rintro ⟨i, j⟩ _
        rw [D.leibniz, smul_eq_mul, smul_eq_mul, hcoeff, hcoeff]; ring }

private lemma mapDerivPoly_C {E : Type*} [Field E] [Algebra ℂ E]
    (D : Derivation ℂ E E) (a : E) :
    mapDerivPoly D (Polynomial.C a) = Polynomial.C (D a) := by
  classical
  ext k
  change (∑ j ∈ (Polynomial.C a).support, Polynomial.monomial j (D ((Polynomial.C a).coeff j))).coeff k =
    (Polynomial.C (D a)).coeff k
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  by_cases hk : k ∈ (Polynomial.C a).support
  · rw [if_pos hk, Polynomial.coeff_C, Polynomial.coeff_C]
    split_ifs <;> simp [map_zero]
  · rw [if_neg hk, Polynomial.coeff_C]
    by_cases hk0 : k = 0
    · subst hk0
      have ha0 : a = 0 := by simpa using Polynomial.not_mem_support_iff.mp hk
      simp [ha0]
    · simp [hk0]

private lemma extend_deriv_one_of_quot {F E Q : Type} [Field F] [Algebra ℂ F]
    [Field E] [Algebra ℂ E] [Field Q] [Algebra ℂ Q]
    (emb : E →ₐ[ℂ] F) (D : Derivation ℂ E E) (z : F) (P : Polynomial E)
    (mkQ : Polynomial E →ₐ[ℂ] Q) (hmkQ_surj : Function.Surjective mkQ)
    (hmkQ_ker : ∀ R : Polynomial E, mkQ R = 0 ↔ P ∣ R)
    (emb' : Q →ₐ[ℂ] F)
    (hemb'_C : ∀ x : E, emb' (mkQ (Polynomial.C x)) = emb x)
    (hemb'_X : emb' (mkQ Polynomial.X) = z)
    (hmkP'_ne : mkQ (Polynomial.derivative P) ≠ 0) :
    ∃ (E' : Type) (_ : Field E') (_ : Algebra ℂ E')
      (j : E →ₐ[ℂ] E') (emb'' : E' →ₐ[ℂ] F) (D' : Derivation ℂ E' E'),
      emb''.comp j = emb ∧ z ∈ Set.range emb'' ∧ ∀ x : E, D' (j x) = j (D x) := by
  classical
  let mapD := mapDerivPoly D
  let w : Q := -(mkQ (mapD P)) / mkQ (Polynomial.derivative P)
  have hw_eq : mkQ (Polynomial.derivative P) * w = -(mkQ (mapD P)) :=
    mul_div_cancel₀ _ hmkP'_ne
  let δ_poly : Polynomial E →ₗ[ℂ] Q :=
    { toFun := fun R => mkQ (mapD R) + mkQ (Polynomial.derivative R) * w
      map_add' := fun R₁ R₂ => by simp [map_add, add_mul]; ring
      map_smul' := fun c R => by
        have hder : Polynomial.derivative (c • R) = c • Polynomial.derivative R := by
          ext k; simp [Polynomial.coeff_derivative, mul_smul_comm]
        simp only [Derivation.map_smul, map_smul, hder, RingHom.id_apply, smul_add, smul_mul_assoc] }
  have hδ_leib : ∀ R₁ R₂ : Polynomial E,
      δ_poly (R₁ * R₂) = mkQ R₁ * δ_poly R₂ + mkQ R₂ * δ_poly R₁ := by
    intro R₁ R₂
    simp only [δ_poly, LinearMap.coe_mk, AddHom.coe_mk, mapD.leibniz, smul_eq_mul,
      Polynomial.derivative_mul, map_add, map_mul]
    ring
  have hδ_P : δ_poly P = 0 := by
    change mkQ (mapD P) + mkQ (Polynomial.derivative P) * w = 0
    rw [hw_eq]; ring
  have hδ_ker : ∀ R : Polynomial E, mkQ R = 0 → δ_poly R = 0 := by
    intro R hR
    obtain ⟨U, rfl⟩ := (hmkQ_ker R).mp hR
    rw [hδ_leib, hδ_P, (hmkQ_ker P).mpr dvd_rfl]; ring
  choose lift hlift using hmkQ_surj
  let D' : Derivation ℂ Q Q :=
    { toFun := fun y => δ_poly (lift y)
      map_add' := fun y₁ y₂ => by
        have h0 := hδ_ker (lift (y₁ + y₂) - (lift y₁ + lift y₂))
          (by rw [map_sub, map_add, hlift, hlift, hlift, sub_self])
        rw [map_sub, map_add] at h0; exact sub_eq_zero.mp h0
      map_smul' := fun c y => by
        have h0 := hδ_ker (lift (c • y) - c • lift y)
          (by rw [map_sub, map_smul, hlift, hlift, sub_self])
        rw [map_sub, map_smul] at h0; exact sub_eq_zero.mp h0
      map_one_eq_zero' := by
        have h0 := hδ_ker (lift 1 - 1) (by rw [map_sub, map_one, hlift, sub_self])
        rw [map_sub] at h0
        have hδ1 : δ_poly 1 = 0 := by simp [δ_poly, Derivation.map_one_eq_zero]
        rw [hδ1, sub_zero] at h0; exact h0
      leibniz' := fun y₁ y₂ => by
        have h0 := hδ_ker (lift (y₁ * y₂) - lift y₁ * lift y₂)
          (by rw [map_sub, map_mul, hlift, hlift, hlift, sub_self])
        rw [map_sub, hδ_leib, hlift, hlift] at h0
        change δ_poly (lift (y₁ * y₂)) = y₁ * δ_poly (lift y₂) + y₂ * δ_poly (lift y₁)
        exact sub_eq_zero.mp h0 }
  let j : E →ₐ[ℂ] Q := mkQ.comp
    { toRingHom := Polynomial.C
      commutes' := fun _ => rfl }
  refine ⟨Q, inferInstance, inferInstance, j, emb', D', ?_, ?_, ?_⟩
  · ext x; exact hemb'_C x
  · exact ⟨mkQ Polynomial.X, hemb'_X⟩
  · intro x
    have h0 := hδ_ker (lift (mkQ (Polynomial.C x)) - Polynomial.C x)
      (by rw [map_sub, hlift, sub_self])
    rw [map_sub] at h0
    have hδC : δ_poly (Polynomial.C x) = mkQ (Polynomial.C (D x)) := by
      simp only [δ_poly, LinearMap.coe_mk, AddHom.coe_mk, mapD, mapDerivPoly_C,
        Polynomial.derivative_C, map_zero, zero_mul, add_zero]
    exact (sub_eq_zero.mp h0).trans hδC

/-- Extend a `ℂ`-derivation `D : E → E` along a single element `z : F` (using plain `Type` fields,
no `IntermediateField` subtypes). -/
private lemma extend_deriv_one {F : Type} [Field F] [Algebra ℂ F]
    {E : Type} [Field E] [Algebra ℂ E] (emb : E →ₐ[ℂ] F)
    (D : Derivation ℂ E E) (z : F) :
    ∃ (E' : Type) (_ : Field E') (_ : Algebra ℂ E')
      (j : E →ₐ[ℂ] E') (emb' : E' →ₐ[ℂ] F) (D' : Derivation ℂ E' E'),
      emb'.comp j = emb ∧ z ∈ Set.range emb' ∧ ∀ x : E, D' (j x) = j (D x) := by
  classical
  let evZ : Polynomial E →ₐ[ℂ] F :=
    { toRingHom := Polynomial.eval₂RingHom emb.toRingHom z
      commutes' := fun c => by
        change Polynomial.eval₂ emb.toRingHom z (Polynomial.C (algebraMap ℂ E c)) = algebraMap ℂ F c
        rw [Polynomial.eval₂_C]; exact emb.commutes c }
  by_cases halg : ∃ P : Polynomial E, P ≠ 0 ∧ evZ P = 0
  · -- Case 1: `z` is algebraic over `E`! Pick nonzero `P` of minimal `natDegree` with `evZ P = 0`.
    have hex : ∃ n, ∃ P : Polynomial E, P ≠ 0 ∧ evZ P = 0 ∧ P.natDegree = n := by
      obtain ⟨P, hP0, hPz⟩ := halg; exact ⟨P.natDegree, P, hP0, hPz, rfl⟩
    let n₀ := Nat.find hex
    obtain ⟨P, hP_ne0, hPz, hP_deg⟩ := Nat.find_spec hex
    have hP_deg_pos : 0 < P.natDegree := by
      by_contra h0
      have hd0 : P.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hP_ne0 hPz
      have hc0 : P.coeff 0 = 0 := emb.injective (by simpa [evZ, Polynomial.eval₂_C] using hPz)
      exact hP_ne0 (by rw [hc0, map_zero])
    have hP_irr : Irreducible P := by
      refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
      intro Q₁ Q₂ hfac
      by_contra hboth; push_neg at hboth
      rcases hboth with ⟨hQ₁_nu, hQ₂_nu⟩
      have hQ₁_ne : Q₁ ≠ 0 := fun h => hP_ne0 (by rw [hfac, h, zero_mul])
      have hQ₂_ne : Q₂ ≠ 0 := fun h => hP_ne0 (by rw [hfac, h, mul_zero])
      have hQ₁_pos : 0 < Q₁.natDegree := by
        by_contra h0
        have hd0 : Q₁.natDegree = 0 := Nat.eq_zero_of_not_pos h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hQ₁_nu hQ₁_ne
        exact hQ₁_nu ((isUnit_iff_ne_zero.mpr (fun h => hQ₁_ne (by rw [h, map_zero]))).map Polynomial.C)
      have hQ₂_pos : 0 < Q₂.natDegree := by
        by_contra h0
        have hd0 : Q₂.natDegree = 0 := Nat.eq_zero_of_not_pos h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hQ₂_nu hQ₂_ne
        exact hQ₂_nu ((isUnit_iff_ne_zero.mpr (fun h => hQ₂_ne (by rw [h, map_zero]))).map Polynomial.C)
      have hdeg_add : P.natDegree = Q₁.natDegree + Q₂.natDegree := by
        rw [hfac, Polynomial.natDegree_mul hQ₁_ne hQ₂_ne]
      rw [hfac, map_mul] at hPz
      rcases mul_eq_zero.mp hPz with h1 | h2
      · exact Nat.find_min hex (show Q₁.natDegree < Nat.find hex by omega) ⟨Q₁, hQ₁_ne, h1, rfl⟩
      · exact Nat.find_min hex (show Q₂.natDegree < Nat.find hex by omega) ⟨Q₂, hQ₂_ne, h2, rfl⟩
    letI : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP_irr
    let mkQ : Polynomial E →ₐ[ℂ] Polynomial E ⧸ Ideal.span {P} := Ideal.Quotient.mkₐ ℂ (Ideal.span {P})
    let j : E →ₐ[ℂ] Polynomial E ⧸ Ideal.span {P} := mkQ.comp
      { toRingHom := Polynomial.C
        commutes' := fun _ => rfl }
    let emb' : Polynomial E ⧸ Ideal.span {P} →ₐ[ℂ] F := Ideal.Quotient.liftₐ (Ideal.span {P}) evZ (fun Q hQ => by
      rw [Ideal.mem_span_singleton] at hQ; obtain ⟨R, rfl⟩ := hQ; rw [map_mul, hPz, zero_mul])
    -- `mkQ (Polynomial.derivative P) ≠ 0` since `char E = 0` and `0 < P.natDegree`!
    have hP'_ne0 : Polynomial.derivative P ≠ 0 := by
      intro h0
      have hlc : (Polynomial.derivative P).coeff (P.natDegree - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
      have hcast : ((P.natDegree - 1 : ℕ) : E) + 1 = ((P.natDegree : ℕ) : E) :=
        calc ((P.natDegree - 1 : ℕ) : E) + 1
            = ((P.natDegree - 1 : ℕ) : E) + ((1 : ℕ) : E) := by rw [Nat.cast_one]
          _ = ((P.natDegree - 1 + 1 : ℕ) : E) := (Nat.cast_add _ _).symm
          _ = ((P.natDegree : ℕ) : E) := by rw [Nat.sub_add_cancel hP_deg_pos]
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hP_deg_pos, ← Polynomial.leadingCoeff,
        hcast] at hlc
      haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
      have hnat : ((P.natDegree : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hP_deg_pos)
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP_ne0) hnat hlc
    have hmkP'_ne : mkQ (Polynomial.derivative P) ≠ 0 := by
      intro h0
      have hdvd : P ∣ Polynomial.derivative P :=
        Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
      have hle := Polynomial.natDegree_le_of_dvd hdvd hP'_ne0
      have hlt := Polynomial.natDegree_derivative_lt (Nat.pos_iff_ne_zero.mp hP_deg_pos)
      omega
    exact @extend_deriv_one_of_quot F E (Polynomial E ⧸ Ideal.span {P}) _ _ _ _
      (Ideal.Quotient.field (Ideal.span {P})) inferInstance
      emb D z P mkQ Ideal.Quotient.mk_surjective
      (fun R => by rw [← Ideal.mem_span_singleton]; exact Ideal.Quotient.eq_zero_iff_mem)
      emb'
      (fun x => by change evZ (Polynomial.C x) = emb x; simp [evZ, Polynomial.eval₂_C])
      (by change evZ Polynomial.X = z; simp [evZ, Polynomial.eval₂_X])
      hmkP'_ne
  · -- Case 2: `z` is transcendental over `E`! Set `E' := FractionRing (Polynomial E)`!
    push_neg at halg
    have hevZ_inj : Function.Injective evZ := by
      intro P₁ P₂ h
      by_contra hne
      exact halg (P₁ - P₂) (sub_ne_zero.mpr hne) (by rw [map_sub, h, sub_self])
    let E' := FractionRing (Polynomial E)
    let emb' : E' →ₐ[ℂ] F := IsFractionRing.liftAlgHom hevZ_inj
    let j : E →ₐ[ℂ] E' := (IsScalarTower.toAlgHom ℂ (Polynomial E) E').comp
      { toRingHom := Polynomial.C
        commutes' := fun _ => rfl }
    let D' : Derivation ℂ E' E' := extendDerivToFrac (mapDerivPoly D)
    refine ⟨E', inferInstance, inferInstance, j, emb', D', ?_, ?_, ?_⟩
    · ext x
      change IsFractionRing.lift hevZ_inj (algebraMap (Polynomial E) E' (Polynomial.C x)) = emb x
      rw [IsFractionRing.lift_algebraMap]; simp [evZ, Polynomial.eval₂_C]
    · refine ⟨algebraMap (Polynomial E) E' Polynomial.X, ?_⟩
      change IsFractionRing.lift hevZ_inj (algebraMap (Polynomial E) E' Polynomial.X) = z
      rw [IsFractionRing.lift_algebraMap]; simp [evZ, Polynomial.eval₂_X]
    · intro x
      change extendDerivToFrac (mapDerivPoly D) (algebraMap (Polynomial E) E' (Polynomial.C x)) = _
      rw [extendDerivToFrac_algebraMap, mapDerivPoly_C]; rfl

/-- Given a field `F` over `ℂ`, a finite set `S : Finset F`, and `c ∈ S` not in `range (algebraMap ℂ F)`,
there exists a field `E` over `ℂ`, `emb : E →ₐ[ℂ] F`, `D : Derivation ℂ E E`, and `cE : E` with
`S ⊆ range emb`, `emb cE = c`, and `D cE ≠ 0`. -/
private lemma exists_field_emb_deriv_ne_zero {F : Type} [Field F] [Algebra ℂ F]
    (S : Finset F) (c : F) (_hcS : c ∈ S) (hc_not : c ∉ Set.range (algebraMap ℂ F)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℂ E) (emb : E →ₐ[ℂ] F)
      (D : Derivation ℂ E E) (cE : E),
      (∀ x ∈ S, x ∈ Set.range emb) ∧ emb cE = c ∧ D cE ≠ 0 := by
  classical
  -- Step 1: `c` is transcendental over `ℂ` (since `ℂ` is alg closed and `c ∉ range (algebraMap ℂ F)`).
  have hc_trans : ∀ P : Polynomial ℂ, P ≠ 0 → Polynomial.aeval c P ≠ 0 := by
    have hgen : ∀ (n : ℕ) (Q : Polynomial ℂ), Q ≠ 0 → Q.natDegree ≤ n →
        Polynomial.aeval c Q = 0 → ∃ α : ℂ, algebraMap ℂ F α = c := by
      intro n
      induction n with
      | zero =>
        intro Q hQ_ne hQ_deg hQ_eval
        have h0 : Q.natDegree = 0 := Nat.le_zero.mp hQ_deg
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hQ_ne hQ_eval
        simp only [Polynomial.aeval_C] at hQ_eval
        have : Q.coeff 0 = 0 := (algebraMap ℂ F).injective (by simpa using hQ_eval)
        exact (hQ_ne (by rw [this, map_zero])).elim
      | succ n ih =>
        intro Q hQ_ne hQ_deg hQ_eval
        by_cases hd0 : Q.natDegree = 0
        · exact ih Q hQ_ne (by omega) hQ_eval
        · have hdeg_ne : Q.degree ≠ 0 := by
            rw [Polynomial.degree_eq_natDegree hQ_ne]; exact_mod_cast hd0
          obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Q hdeg_ne
          obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr hα
          have hR_ne : R ≠ 0 := fun h0 => hQ_ne (by rw [hQR, h0, mul_zero])
          rw [hQR, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hQ_eval
          rcases mul_eq_zero.mp hQ_eval with hlin | hR_eval
          · exact ⟨α, (sub_eq_zero.mp hlin).symm⟩
          · have hR_deg : R.natDegree ≤ n := by
              have h1 : Q.natDegree = 1 + R.natDegree := by
                rw [hQR, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hR_ne,
                  Polynomial.natDegree_X_sub_C]
              omega
            exact ih R hR_ne hR_deg hR_eval
    intro P hP h0
    exact hc_not (hgen P.natDegree P hP le_rfl h0)
  -- Base field `E₀ := FractionRing (Polynomial ℂ)` with `emb₀ (X) = c` and `D₀ (X) = 1`!
  let E₀ := FractionRing (Polynomial ℂ)
  have hev₀_inj : Function.Injective (Polynomial.aeval (R := ℂ) c) := by
    intro P₁ P₂ h; by_contra hne
    exact hc_trans (P₁ - P₂) (sub_ne_zero.mpr hne) (by rw [map_sub, h, sub_self])
  let emb₀ : E₀ →ₐ[ℂ] F := IsFractionRing.liftAlgHom hev₀_inj
  let dPoly : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ) :=
    { toLinearMap := Polynomial.derivative
      map_one_eq_zero' := Polynomial.derivative_one
      leibniz' := fun p q => by rw [Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul, add_comm]; ring }
  let D₀ : Derivation ℂ E₀ E₀ := extendDerivToFrac dPoly
  let c₀ : E₀ := algebraMap (Polynomial ℂ) E₀ Polynomial.X
  have hemb₀_c : emb₀ c₀ = c := by
    change IsFractionRing.lift hev₀_inj (algebraMap (Polynomial ℂ) E₀ Polynomial.X) = c
    rw [IsFractionRing.lift_algebraMap]; simp
  have hD₀_c : D₀ c₀ = 1 := by
    change extendDerivToFrac dPoly (algebraMap (Polynomial ℂ) E₀ Polynomial.X) = 1
    rw [extendDerivToFrac_algebraMap]
    have hdX : dPoly Polynomial.X = 1 := Polynomial.derivative_X
    rw [hdX, map_one]
  -- Induct on `T : Finset F` using `extend_deriv_one`!
  have hind : ∀ T : Finset F,
      ∃ (E : Type) (_ : Field E) (_ : Algebra ℂ E) (emb : E →ₐ[ℂ] F)
        (D : Derivation ℂ E E) (cE : E),
        (∀ x ∈ T, x ∈ Set.range emb) ∧ emb cE = c ∧ D cE = 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨E₀, inferInstance, inferInstance, emb₀, D₀, c₀,
        fun _ h => (Finset.not_mem_empty _ h).elim, hemb₀_c, hD₀_c⟩
    | @insert a T' _ ih =>
      obtain ⟨E, _, _, emb, D, cE, hT', hce, hDc⟩ := ih
      obtain ⟨E', _, _, j, emb', D', hj, ha_mem, hD_ext⟩ := extend_deriv_one emb D a
      refine ⟨E', inferInstance, inferInstance, emb', D', j cE, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha_mem
        · obtain ⟨y, rfl⟩ := hT' x hx'
          exact ⟨j y, by rw [← AlgHom.comp_apply, hj]⟩
      · rw [← AlgHom.comp_apply, hj, hce]
      · rw [hD_ext cE, hDc, map_one]
  obtain ⟨E, _, _, emb, D, cE, hSE, hce, hDc⟩ := hind S
  exact ⟨E, inferInstance, inferInstance, emb, D, cE, hSE, hce, by rw [hDc]; exact one_ne_zero⟩

private lemma gauss_val_abstract_unit {E K O : Type} [Field E] [Algebra ℂ E]
    [Field K] [Algebra ℂ K] [CommRing O] [IsLocalRing O] [Algebra ℂ O]
    (embO : O →ₐ[ℂ] K) (hembO_inj : Function.Injective embO)
    (bE : Basis (Basis.ofVectorSpaceIndex ℂ E) ℂ E)
    (xTilde yTilde : E ⊗[ℂ] O)
    (βx βy : Basis.ofVectorSpaceIndex ℂ E)
    (hx1 : ((tensorCoordMap bE).comp (TensorProduct.comm ℂ E K).toLinearMap)
      (Algebra.TensorProduct.map (AlgHom.id ℂ E) embO xTilde) βx = 1)
    (hy1 : ((tensorCoordMap bE).comp (TensorProduct.comm ℂ E K).toLinearMap)
      (Algebra.TensorProduct.map (AlgHom.id ℂ E) embO yTilde) βy = 1) :
    let incO : E ⊗[ℂ] O →ₐ[ℂ] E ⊗[ℂ] K := Algebra.TensorProduct.map (AlgHom.id ℂ E) embO
    let coordK : E ⊗[ℂ] K →ₗ[ℂ] (Basis.ofVectorSpaceIndex ℂ E →₀ K) :=
      (tensorCoordMap bE).comp (TensorProduct.comm ℂ E K).toLinearMap
    (∀ β, ∃ o : O, coordK (incO (xTilde * yTilde)) β = embO o) ∧
    (∃ (β₀ : Basis.ofVectorSpaceIndex ℂ E) (o : O),
      IsUnit o ∧ coordK (incO (xTilde * yTilde)) β₀ = embO o) := by
  classical
  intro incO coordK
  let coordO : E ⊗[ℂ] O →ₗ[ℂ] (Basis.ofVectorSpaceIndex ℂ E →₀ O) :=
    (tensorCoordMap bE).comp (TensorProduct.comm ℂ E O).toLinearMap
  have hcoord_incO : ∀ (z : E ⊗[ℂ] O) (β), coordK (incO z) β = embO (coordO z β) := by
    intro z β
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul e o =>
      change tensorCoordMap bE (embO o ⊗ₜ[ℂ] e) β = embO (tensorCoordMap bE (o ⊗ₜ[ℂ] e) β)
      rw [tensorCoordMap_tmul_apply, tensorCoordMap_tmul_apply, map_smul]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  refine ⟨fun β => ⟨coordO (xTilde * yTilde) β, hcoord_incO _ β⟩, ?_⟩
  let k₀ := O ⧸ IsLocalRing.maximalIdeal O
  letI : Field k₀ := Ideal.Quotient.field (IsLocalRing.maximalIdeal O)
  let proj : E ⊗[ℂ] O →ₐ[ℂ] E ⊗[ℂ] k₀ :=
    Algebra.TensorProduct.map (AlgHom.id ℂ E) (Ideal.Quotient.mkₐ ℂ (IsLocalRing.maximalIdeal O))
  let coordRes : E ⊗[ℂ] k₀ →ₗ[ℂ] (Basis.ofVectorSpaceIndex ℂ E →₀ k₀) :=
    (tensorCoordMap bE).comp (TensorProduct.comm ℂ E k₀).toLinearMap
  have hcoord_proj : ∀ (z : E ⊗[ℂ] O) (β),
      coordRes (proj z) β = Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (coordO z β) := by
    intro z β
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul e o =>
      change tensorCoordMap bE ((Ideal.Quotient.mkₐ ℂ (IsLocalRing.maximalIdeal O) o) ⊗ₜ[ℂ] e) β =
        Ideal.Quotient.mkₐ ℂ (IsLocalRing.maximalIdeal O) (tensorCoordMap bE (o ⊗ₜ[ℂ] e) β)
      rw [tensorCoordMap_tmul_apply, tensorCoordMap_tmul_apply, map_smul]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hxT_res_ne : proj xTilde ≠ 0 := by
    intro h0
    have h1 : coordRes (proj xTilde) βx = 0 := by rw [h0, map_zero]; rfl
    rw [hcoord_proj] at h1
    have hcx : coordO xTilde βx = 1 := hembO_inj (by rw [← hcoord_incO, map_one]; exact hx1)
    rw [hcx, map_one] at h1; exact one_ne_zero h1
  have hyT_res_ne : proj yTilde ≠ 0 := by
    intro h0
    have h1 : coordRes (proj yTilde) βy = 0 := by rw [h0, map_zero]; rfl
    rw [hcoord_proj] at h1
    have hcy : coordO yTilde βy = 1 := hembO_inj (by rw [← hcoord_incO, map_one]; exact hy1)
    rw [hcy, map_one] at h1; exact one_ne_zero h1
  haveI : IsDomain (E ⊗[ℂ] k₀) := tensor_isDomain_of_algClosed
  have hprod_ne : proj (xTilde * yTilde) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hxT_res_ne hyT_res_ne
  have hres_ne : coordRes (proj (xTilde * yTilde)) ≠ 0 := fun h0 =>
    hprod_ne ((TensorProduct.comm ℂ E k₀).injective (tensorCoordMap_injective bE (by simpa [coordRes] using h0)))
  obtain ⟨β₀, hβ₀⟩ := Finsupp.support_nonempty_iff.mpr hres_ne
  have hβ₀_ne : Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (coordO (xTilde * yTilde) β₀) ≠ 0 := by
    rw [← hcoord_proj]; exact Finsupp.mem_support_iff.mp hβ₀
  have hnot_m : coordO (xTilde * yTilde) β₀ ∉ IsLocalRing.maximalIdeal O :=
    fun hm => hβ₀_ne ((Ideal.Quotient.eq_zero_iff_mem).mpr hm)
  exact ⟨β₀, coordO (xTilde * yTilde) β₀, (IsLocalRing.not_mem_maximalIdeal).mp hnot_m, hcoord_incO _ β₀⟩

private lemma gauss_coord_scale {E K : Type} [Field E] [Algebra ℂ E] [Field K] [Algebra ℂ K]
    (bE : Basis (Basis.ofVectorSpaceIndex ℂ E) ℂ E) (k : K) (z : E ⊗[ℂ] K)
    (β : Basis.ofVectorSpaceIndex ℂ E) :
    ((tensorCoordMap bE).comp (TensorProduct.comm ℂ E K).toLinearMap) (((1 : E) ⊗ₜ[ℂ] k) * z) β =
      k * ((tensorCoordMap bE).comp (TensorProduct.comm ℂ E K).toLinearMap) z β := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul e k' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    change tensorCoordMap bE ((k * k') ⊗ₜ[ℂ] e) β = k * tensorCoordMap bE (k' ⊗ₜ[ℂ] e) β
    rw [tensorCoordMap_tmul_apply, tensorCoordMap_tmul_apply, Algebra.smul_def, Algebra.smul_def]
    ring
  | add z₁ z₂ h₁ h₂ =>
    rw [mul_add, map_add, Finsupp.coe_add, Pi.add_apply, h₁, h₂, map_add, Finsupp.coe_add, Pi.add_apply, mul_add]

private lemma gauss_scale_factor {E K O : Type} [Field E] [Algebra ℂ E] [Field K] [Algebra ℂ K]
    [CommRing O] [Algebra ℂ O] (embO : O →ₐ[ℂ] K)
    (bE : Basis (Basis.ofVectorSpaceIndex ℂ E) ℂ E)
    (x : E ⊗[ℂ] K) (kx : K) (hkx_ne : kx ≠ 0)
    (fO : Basis.ofVectorSpaceIndex ℂ E → O)
    (hfO : ∀ β, embO (fO β) = ((tensorCoordMap bE).comp (TensorProduct.comm ℂ E K).toLinearMap) x β / kx) :
    let coordK := (tensorCoordMap bE).comp (TensorProduct.comm ℂ E K).toLinearMap
    let xTilde : E ⊗[ℂ] O := ∑ β ∈ (coordK x).support, bE β ⊗ₜ[ℂ] fO β
    x = ((1 : E) ⊗ₜ[ℂ] kx) * Algebra.TensorProduct.map (AlgHom.id ℂ E) embO xTilde := by
  classical
  intro coordK xTilde
  have hrec := congr_arg (TensorProduct.comm ℂ E K).symm (tensorCoordMap_reconstruct bE ((TensorProduct.comm ℂ E K) x))
  rw [LinearEquiv.symm_apply_apply, Finsupp.sum, map_sum] at hrec
  have hrec' : ∑ β ∈ (coordK x).support, bE β ⊗ₜ[ℂ] (coordK x β) = x := by
    refine (Finset.sum_congr rfl fun β _ => ?_).trans hrec
    exact ((TensorProduct.comm ℂ E K).symm_apply_eq.mpr (TensorProduct.comm_tmul ℂ E K (bE β) (coordK x β))).symm
  rw [← hrec', map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro β _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hfO β]
  exact congr_arg (bE β ⊗ₜ[ℂ] ·) (mul_div_cancel₀ _ hkx_ne).symm

/-- Gauss valuation multiplicativity helper on `E ⊗[ℂ] K` for a valuation subring `O₀` of `K` containing `ℂ`. -/
private lemma gauss_val_mul {E K : Type} [Field E] [Algebra ℂ E] [Field K] [Algebra ℂ K]
    (O₀ : ValuationSubring K) (hC_sub_O₀ : ∀ c : ℂ, algebraMap ℂ K c ∈ O₀)
    (bE : Basis (Basis.ofVectorSpaceIndex ℂ E) ℂ E) :
    let v₀ := O₀.valuation
    let coordK : E ⊗[ℂ] K →ₗ[ℂ] (Basis.ofVectorSpaceIndex ℂ E →₀ K) :=
      (tensorCoordMap bE).comp (TensorProduct.comm ℂ E K).toLinearMap
    let valG : E ⊗[ℂ] K → O₀.ValueGroup := fun x =>
      (coordK x).support.sup (fun β => v₀ (coordK x β))
    ∀ x y : E ⊗[ℂ] K, valG (x * y) = valG x * valG y := by
  classical
  intro v₀ coordK valG x y
  have hvalG_le_iff : ∀ (z : E ⊗[ℂ] K) (γ : O₀.ValueGroup),
      valG z ≤ γ ↔ ∀ β, v₀ (coordK z β) ≤ γ := by
    intro z γ
    simp only [valG, Finset.sup_le_iff]
    constructor
    · intro h β
      by_cases hβ : β ∈ (coordK z).support
      · exact h β hβ
      · rw [Finsupp.not_mem_support_iff.mp hβ, map_zero]; exact bot_le
    · intro h β _; exact h β
  by_cases hx : x = 0
  · subst hx; simp only [zero_mul, valG, map_zero, Finsupp.support_zero, Finset.sup_empty]
    change (0 : O₀.ValueGroup) = 0 * _; rw [zero_mul]
  by_cases hy : y = 0
  · subst hy; simp only [mul_zero, valG, map_zero, Finsupp.support_zero, Finset.sup_empty]
    change (0 : O₀.ValueGroup) = _ * 0; rw [mul_zero]
  have hx_supp : (coordK x).support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h0 => hx ((TensorProduct.comm ℂ E K).injective (tensorCoordMap_injective bE (by simpa [coordK] using h0))))
  have hy_supp : (coordK y).support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h0 => hy ((TensorProduct.comm ℂ E K).injective (tensorCoordMap_injective bE (by simpa [coordK] using h0))))
  obtain ⟨βx, hβx_mem, hβx_max⟩ := (coordK x).support.exists_max_image (fun β => v₀ (coordK x β)) hx_supp
  obtain ⟨βy, hβy_mem, hβy_max⟩ := (coordK y).support.exists_max_image (fun β => v₀ (coordK y β)) hy_supp
  let kx : K := coordK x βx
  let ky : K := coordK y βy
  have hkx_ne : kx ≠ 0 := Finsupp.mem_support_iff.mp hβx_mem
  have hky_ne : ky ≠ 0 := Finsupp.mem_support_iff.mp hβy_mem
  have hval_x : valG x = v₀ kx := le_antisymm
    (Finset.sup_le fun β hβ => hβx_max β hβ)
    (Finset.le_sup (f := fun β => v₀ (coordK x β)) hβx_mem)
  have hval_y : valG y = v₀ ky := le_antisymm
    (Finset.sup_le fun β hβ => hβy_max β hβ)
    (Finset.le_sup (f := fun β => v₀ (coordK y β)) hβy_mem)
  letI : Algebra ℂ O₀ := RingHom.toAlgebra ((algebraMap ℂ K).codRestrict O₀.toSubring hC_sub_O₀)
  let embO : O₀ →ₐ[ℂ] K :=
    { toRingHom := O₀.toSubring.subtype
      commutes' := fun _ => rfl }
  have hkx_div : ∀ β, coordK x β / kx ∈ O₀ := fun β => by
    rw [← O₀.valuation_le_one_iff, map_div₀]
    have hle : v₀ (coordK x β) ≤ v₀ kx := by rw [← hval_x]; exact (hvalG_le_iff x _).mp le_rfl β
    have hpos : (0 : O₀.ValueGroup) < v₀ kx :=
      lt_of_le_of_ne bot_le (ne_comm.mp (by rw [v₀.ne_zero_iff]; exact hkx_ne))
    exact (div_le_one₀ hpos).mpr hle
  have hky_div : ∀ β, coordK y β / ky ∈ O₀ := fun β => by
    rw [← O₀.valuation_le_one_iff, map_div₀]
    have hle : v₀ (coordK y β) ≤ v₀ ky := by rw [← hval_y]; exact (hvalG_le_iff y _).mp le_rfl β
    have hpos : (0 : O₀.ValueGroup) < v₀ ky :=
      lt_of_le_of_ne bot_le (ne_comm.mp (by rw [v₀.ne_zero_iff]; exact hky_ne))
    exact (div_le_one₀ hpos).mpr hle
  let xTilde : E ⊗[ℂ] O₀ := ∑ β ∈ (coordK x).support, bE β ⊗ₜ[ℂ] (⟨coordK x β / kx, hkx_div β⟩ : O₀)
  let yTilde : E ⊗[ℂ] O₀ := ∑ β ∈ (coordK y).support, bE β ⊗ₜ[ℂ] (⟨coordK y β / ky, hky_div β⟩ : O₀)
  let incO : E ⊗[ℂ] O₀ →ₐ[ℂ] E ⊗[ℂ] K := Algebra.TensorProduct.map (AlgHom.id ℂ E) embO
  have hx_eq : x = ((1 : E) ⊗ₜ[ℂ] kx) * incO xTilde :=
    gauss_scale_factor embO bE x kx hkx_ne (fun β => ⟨coordK x β / kx, hkx_div β⟩) (fun _ => rfl)
  have hy_eq : y = ((1 : E) ⊗ₜ[ℂ] ky) * incO yTilde :=
    gauss_scale_factor embO bE y ky hky_ne (fun β => ⟨coordK y β / ky, hky_div β⟩) (fun _ => rfl)
  have hxy_eq : x * y = ((1 : E) ⊗ₜ[ℂ] (kx * ky)) * incO (xTilde * yTilde) := by
    rw [hx_eq, hy_eq, map_mul]
    calc ((1 : E) ⊗ₜ[ℂ] kx) * incO xTilde * (((1 : E) ⊗ₜ[ℂ] ky) * incO yTilde)
        = (((1 : E) ⊗ₜ[ℂ] kx) * ((1 : E) ⊗ₜ[ℂ] ky)) * (incO xTilde * incO yTilde) := by ring
      _ = ((1 : E) ⊗ₜ[ℂ] (kx * ky)) * (incO xTilde * incO yTilde) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hx1 : coordK (incO xTilde) βx = 1 := by
    have h1 := congr_arg (fun z => coordK z βx) hx_eq
    dsimp only [coordK] at h1
    rw [gauss_coord_scale] at h1
    exact mul_left_cancel₀ hkx_ne (by rw [mul_one, ← h1])
  have hy1 : coordK (incO yTilde) βy = 1 := by
    have h1 := congr_arg (fun z => coordK z βy) hy_eq
    dsimp only [coordK] at h1
    rw [gauss_coord_scale] at h1
    exact mul_left_cancel₀ hky_ne (by rw [mul_one, ← h1])
  obtain ⟨hall_in_O, β₀, o₀, ho₀_unit, ho₀_eq⟩ :=
    gauss_val_abstract_unit embO Subtype.val_injective bE xTilde yTilde βx βy hx1 hy1
  rw [hval_x, hval_y, ← map_mul v₀, hxy_eq]
  apply le_antisymm
  · rw [hvalG_le_iff]; intro β
    obtain ⟨o, ho⟩ := hall_in_O β
    dsimp only [coordK]
    rw [gauss_coord_scale, ho, map_mul v₀ (kx * ky) (embO o)]
    calc v₀ (kx * ky) * v₀ (embO o)
        ≤ v₀ (kx * ky) * 1 := mul_le_mul_left' ((O₀.valuation_le_one_iff _).mpr o.2) _
      _ = v₀ (kx * ky) := mul_one _
  · have hv₀_eq1 : v₀ (embO o₀) = 1 := by
      obtain ⟨u₀, hu₀'⟩ := ho₀_unit
      apply le_antisymm ((O₀.valuation_le_one_iff _).mpr o₀.2)
      have hinv_le : v₀ (embO ((u₀⁻¹ : O₀ˣ) : O₀)) ≤ 1 :=
        (O₀.valuation_le_one_iff _).mpr ((u₀⁻¹ : O₀ˣ) : O₀).2
      have hmul1 : v₀ (embO o₀) * v₀ (embO ((u₀⁻¹ : O₀ˣ) : O₀)) = 1 := by
        rw [← map_mul, ← map_mul, ← hu₀', Units.mul_inv, map_one, map_one]
      calc (1 : O₀.ValueGroup) = v₀ (embO o₀) * v₀ (embO ((u₀⁻¹ : O₀ˣ) : O₀)) := hmul1.symm
        _ ≤ v₀ (embO o₀) * 1 := mul_le_mul_left' hinv_le _
        _ = v₀ (embO o₀) := mul_one _
    calc v₀ (kx * ky) = v₀ (kx * ky) * v₀ (embO o₀) := by rw [hv₀_eq1, mul_one]
      _ = v₀ (coordK (((1 : E) ⊗ₜ[ℂ] (kx * ky)) * incO (xTilde * yTilde)) β₀) := by
          dsimp only [coordK]; rw [gauss_coord_scale, ho₀_eq]
          exact (map_mul v₀ (kx * ky) (embO o₀)).symm
      _ ≤ valG (((1 : E) ⊗ₜ[ℂ] (kx * ky)) * incO (xTilde * yTilde)) :=
          (hvalG_le_iff _ _).mp le_rfl β₀

private lemma not_isUnit_algebraMap_atPrime {S : Type*} [CommRing S] [IsDomain S]
    (m : Ideal S) [m.IsPrime] (x : S) (hx : x ∈ m) :
    ¬ IsUnit (algebraMap S (Localization.AtPrime m) x) := by
  intro hunit
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hunit
  obtain ⟨a, s, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl u
  have hmul_s : algebraMap S (Localization.AtPrime m) (x * a) =
      algebraMap S (Localization.AtPrime m) s.1 := by
    rw [map_mul, ← mul_one (algebraMap S (Localization.AtPrime m) s.1), ← hu]
    have hspec := IsLocalization.mk'_spec' (M := m.primeCompl) (Localization.AtPrime m) a s
    calc algebraMap S (Localization.AtPrime m) x * algebraMap S (Localization.AtPrime m) a
        = algebraMap S (Localization.AtPrime m) x *
            (algebraMap S (Localization.AtPrime m) s.1 * IsLocalization.mk' (Localization.AtPrime m) a s) := by
            rw [hspec]
      _ = algebraMap S (Localization.AtPrime m) s.1 *
            (algebraMap S (Localization.AtPrime m) x * IsLocalization.mk' (Localization.AtPrime m) a s) := by ring
  have hinj_loc : Function.Injective (algebraMap S (Localization.AtPrime m)) :=
    IsLocalization.injective (Localization.AtPrime m) (M := m.primeCompl) (fun y hy =>
      mem_nonZeroDivisors_of_ne_zero (fun h0 => hy (h0 ▸ Ideal.zero_mem m)))
  have hs_eq : x * a = s.1 := hinj_loc hmul_s
  exact s.2 (hs_eq ▸ Ideal.mul_mem_right a m hx)

private lemma exists_valuationSubring_not_mem {K : Type} [Field K] [Algebra ℂ K]
    (x : K) (hnot_int : ¬ IsIntegral ℂ x) :
    ∃ O₀ : ValuationSubring K, (∀ c : ℂ, algebraMap ℂ K c ∈ O₀) ∧ x ∉ O₀ := by
  classical
  have hr_ne0 : x ≠ 0 := fun h0 => hnot_int (h0 ▸ isIntegral_zero)
  let t : K := x⁻¹
  let S_t : Subalgebra ℂ K := Algebra.adjoin ℂ ({t} : Set K)
  let t_sub : S_t := ⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩
  have ht_not_unit : ¬ IsUnit t_sub := by
    intro hunit
    obtain ⟨inv_t, hinv⟩ := hunit.exists_right_inv
    have hmem_inv : (inv_t : K) ∈ Algebra.adjoin ℂ ({t} : Set K) := inv_t.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_inv
    obtain ⟨P, hP⟩ := hmem_inv
    have hinv_eq : (inv_t : K) = x := by
      have h1 : t * (inv_t : K) = 1 := congr_arg Subtype.val hinv
      have h2 : t * x = 1 := inv_mul_cancel₀ hr_ne0
      exact mul_left_cancel₀ (inv_ne_zero hr_ne0) (h1.trans h2.symm)
    rw [hinv_eq] at hP
    let d := P.natDegree
    let Q : Polynomial ℂ :=
      Polynomial.X ^ (d + 1) - ∑ k ∈ Finset.range (d + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ (d - k)
    refine hnot_int ⟨Q, ?_, ?_⟩
    · have hsum_deg : (∑ k ∈ Finset.range (d + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ (d - k)).natDegree ≤ d := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        apply Finset.sup_le; intro k hk
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_X_pow]; omega
      have hlt : (∑ k ∈ Finset.range (d + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ (d - k)).degree <
          (Polynomial.X ^ (d + 1) : Polynomial ℂ).degree := by
        by_cases hs0 : (∑ k ∈ Finset.range (d + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ (d - k)) = 0
        · rw [hs0, Polynomial.degree_zero, Polynomial.degree_X_pow]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hs0, Polynomial.degree_X_pow]
          exact_mod_cast Nat.lt_succ_of_le hsum_deg
      rw [Polynomial.Monic, Polynomial.leadingCoeff_sub_of_degree_lt hlt]
      exact Polynomial.monic_X_pow (d + 1)
    · change Polynomial.aeval t P = x at hP
      change Polynomial.aeval x Q = 0
      have hmul : x ^ d * Polynomial.aeval t P = x ^ d * x := congr_arg (x ^ d * ·) hP
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum] at hmul
      simp only [Q, map_sub, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
      rw [sub_eq_zero, pow_succ, ← hmul]
      apply Finset.sum_congr rfl; intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Algebra.smul_def, show x ^ d * (algebraMap ℂ K (P.coeff k) * t ^ k) =
          algebraMap ℂ K (P.coeff k) * (x ^ d * t ^ k) by ring]
      congr 1
      have hd_eq : x ^ d * t ^ k = x ^ (d - k) := by
        conv_lhs => rw [← Nat.sub_add_cancel hkd]
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_ne0, one_pow, mul_one]
      exact hd_eq
  obtain ⟨m, hm_max, ht_mem_m⟩ := Ideal.exists_le_maximal (Ideal.span {t_sub})
    (Ideal.span_singleton_ne_top ht_not_unit)
  have htm : t_sub ∈ m := ht_mem_m (Ideal.subset_span (Set.mem_singleton t_sub))
  letI : m.IsPrime := hm_max.isPrime
  have hnot0 : ∀ y ∈ m.primeCompl, S_t.val.toRingHom y ≠ 0 := by
    intro y hy h0; exact hy ((Subtype.ext h0 : y = 0) ▸ Ideal.zero_mem m)
  let f_loc0 : Localization.AtPrime m →+* K :=
    IsLocalization.lift (M := m.primeCompl) (g := S_t.val.toRingHom)
      (fun y => isUnit_iff_ne_zero.mpr (hnot0 y.1 y.2))
  let f_loc : @RingHom (Localization.AtPrime m) K
      (@Semiring.toNonAssocSemiring (Localization.AtPrime m)
        (@CommSemiring.toSemiring (Localization.AtPrime m) CommRing.toCommSemiring))
      Semiring.toNonAssocSemiring :=
    { toFun := f_loc0
      map_one' := f_loc0.map_one
      map_mul' := f_loc0.map_mul
      map_zero' := f_loc0.map_zero
      map_add' := f_loc0.map_add }
  obtain ⟨O₀, hO₀_range, hO₀_loc⟩ := IsLocalRing.exists_factor_valuationRing f_loc
  refine ⟨O₀, ?_, ?_⟩
  · intro c
    have h1 := hO₀_range (algebraMap S_t (Localization.AtPrime m) (algebraMap ℂ S_t c))
    have h2 : f_loc (algebraMap S_t (Localization.AtPrime m) (algebraMap ℂ S_t c)) = algebraMap ℂ K c := by
      change f_loc0 (algebraMap S_t (Localization.AtPrime m) (algebraMap ℂ S_t c)) = _
      rw [IsLocalization.lift_eq]; rfl
    rwa [h2] at h1
  · intro hr_in
    have ht_in : t ∈ O₀ := by
      have h1 := hO₀_range (algebraMap S_t (Localization.AtPrime m) t_sub)
      have h2 : f_loc (algebraMap S_t (Localization.AtPrime m) t_sub) = t := by
        change f_loc0 (algebraMap S_t (Localization.AtPrime m) t_sub) = _
        rw [IsLocalization.lift_eq]; rfl
      rwa [h2] at h1
    have ht_unit_O₀ : IsUnit (⟨t, ht_in⟩ : O₀) :=
      isUnit_iff_exists_inv.mpr ⟨⟨x, hr_in⟩, Subtype.ext (inv_mul_cancel₀ hr_ne0)⟩
    have hval_t : (f_loc.codRestrict O₀.toSubring hO₀_range) (algebraMap S_t (Localization.AtPrime m) t_sub) = ⟨t, ht_in⟩ :=
      Subtype.ext (by
        change f_loc0 (algebraMap S_t (Localization.AtPrime m) t_sub) = t
        rw [IsLocalization.lift_eq]; rfl)
    have ht_unit_Lm : IsUnit (algebraMap S_t (Localization.AtPrime m) t_sub) :=
      hO₀_loc.map_nonunit _ (hval_t ▸ ht_unit_O₀)
    exact not_isUnit_algebraMap_atPrime m t_sub htm ht_unit_Lm

private lemma gauss_val_deriv_le {E K : Type} [Field E] [Algebra ℂ E] [Field K] [Algebra ℂ K]
    (D : Derivation ℂ E E) (O₀ : ValuationSubring K) (hC_sub_O₀ : ∀ c : ℂ, algebraMap ℂ K c ∈ O₀)
    (bE : Basis (Basis.ofVectorSpaceIndex ℂ E) ℂ E) (z : E ⊗[ℂ] K) :
    let v₀ := O₀.valuation
    let coordK : E ⊗[ℂ] K →ₗ[ℂ] (Basis.ofVectorSpaceIndex ℂ E →₀ K) :=
      (tensorCoordMap bE).comp (TensorProduct.comm ℂ E K).toLinearMap
    let valG : E ⊗[ℂ] K → O₀.ValueGroup := fun x =>
      (coordK x).support.sup (fun β => v₀ (coordK x β))
    valG (TensorProduct.map D.toLinearMap (LinearMap.id : K →ₗ[ℂ] K) z) ≤ valG z := by
  classical
  intro v₀ coordK valG
  have hvalG_le_iff : ∀ (w : E ⊗[ℂ] K) (γ : O₀.ValueGroup),
      valG w ≤ γ ↔ ∀ β, v₀ (coordK w β) ≤ γ := by
    intro w γ; simp only [valG, Finset.sup_le_iff]
    constructor
    · intro h β
      by_cases hβ : β ∈ (coordK w).support
      · exact h β hβ
      · rw [Finsupp.not_mem_support_iff.mp hβ, map_zero]; exact bot_le
    · intro h β _; exact h β
  rw [hvalG_le_iff]; intro β
  have hrec := congr_arg (TensorProduct.comm ℂ E K).symm
    (tensorCoordMap_reconstruct bE ((TensorProduct.comm ℂ E K) z))
  rw [LinearEquiv.symm_apply_apply, Finsupp.sum,
    show (TensorProduct.comm ℂ E K).symm (∑ x ∈ (tensorCoordMap bE ((TensorProduct.comm ℂ E K) z)).support,
        tensorCoordMap bE ((TensorProduct.comm ℂ E K) z) x ⊗ₜ[ℂ] bE x) =
      ∑ x ∈ (tensorCoordMap bE ((TensorProduct.comm ℂ E K) z)).support,
        (TensorProduct.comm ℂ E K).symm (tensorCoordMap bE ((TensorProduct.comm ℂ E K) z) x ⊗ₜ[ℂ] bE x) from
      map_sum (TensorProduct.comm ℂ E K).symm.toLinearMap _ _] at hrec
  have hrec' : ∑ γ ∈ (coordK z).support, bE γ ⊗ₜ[ℂ] (coordK z γ) = z := by
    refine (Finset.sum_congr rfl fun γ _ => ?_).trans hrec
    exact ((TensorProduct.comm ℂ E K).symm_apply_eq.mpr
      (TensorProduct.comm_tmul ℂ E K (bE γ) (coordK z γ))).symm
  conv_lhs => rw [← hrec']
  rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  apply v₀.map_sum_le
  intro γ _
  have htm : coordK (TensorProduct.map D.toLinearMap (LinearMap.id : K →ₗ[ℂ] K) (bE γ ⊗ₜ[ℂ] coordK z γ)) β =
      algebraMap ℂ K (bE.repr (D (bE γ)) β) * coordK z γ := by
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change tensorCoordMap bE ((TensorProduct.comm ℂ E K) (D (bE γ) ⊗ₜ[ℂ] coordK z γ)) β = _
    rw [TensorProduct.comm_tmul, tensorCoordMap_tmul_apply, Algebra.smul_def]
  rw [htm, map_mul]
  calc v₀ (algebraMap ℂ K (bE.repr (D (bE γ)) β)) * v₀ (coordK z γ)
      ≤ 1 * v₀ (coordK z γ) := mul_le_mul_right' ((O₀.valuation_le_one_iff _).mpr (hC_sub_O₀ _)) _
    _ = v₀ (coordK z γ) := one_mul _
    _ ≤ valG z := (hvalG_le_iff _ _).mp le_rfl γ

private lemma coord_emb_map {E R K : Type} [Field E] [Algebra ℂ E]
    [CommRing R] [Algebra ℂ R] [CommRing K] [Algebra ℂ K] (f : R →ₐ[ℂ] K)
    (bE : Basis (Basis.ofVectorSpaceIndex ℂ E) ℂ E) (α : Basis.ofVectorSpaceIndex ℂ E)
    (z : E ⊗[ℂ] R) :
    ((tensorCoordMap bE).comp (TensorProduct.comm ℂ E K).toLinearMap)
      (Algebra.TensorProduct.map (AlgHom.id ℂ E) f z) α =
    f (tensorCoordMap bE ((TensorProduct.comm ℂ E R) z) α) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul e r' =>
    change tensorCoordMap bE (f r' ⊗ₜ[ℂ] e) α = f (tensorCoordMap bE (r' ⊗ₜ[ℂ] e) α)
    rw [tensorCoordMap_tmul_apply, tensorCoordMap_tmul_apply, map_smul]
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, map_add, Finsupp.coe_add, Pi.add_apply, h₁, h₂, map_add, map_add, Finsupp.coe_add, Pi.add_apply, map_add]

/-- For any `ℂ`-derivation `D : E → E` and unit `uE` (`vE * uE = 1`) in `E ⊗[ℂ] R`,
every `E`-basis coordinate of `vE * (D ⊗ id) uE` lies in `ℂ ⊆ R`. -/
private lemma log_deriv_coord_in_C {R E : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [Field E] [Algebra ℂ E] (D : Derivation ℂ E E)
    (uE vE : E ⊗[ℂ] R) (hvuE : vE * uE = 1)
    (bE : Basis (Basis.ofVectorSpaceIndex ℂ E) ℂ E) (α : Basis.ofVectorSpaceIndex ℂ E) :
    let δ : E ⊗[ℂ] R →ₗ[ℂ] E ⊗[ℂ] R := TensorProduct.map D.toLinearMap (LinearMap.id : R →ₗ[ℂ] R)
    tensorCoordMap bE ((TensorProduct.comm ℂ E R) (vE * δ uE)) α ∈ Set.range (algebraMap ℂ R) := by
  classical
  intro δ
  let w : E ⊗[ℂ] R := vE * δ uE
  let r : R := tensorCoordMap bE ((TensorProduct.comm ℂ E R) w) α
  let K := FractionRing R
  let embK : E ⊗[ℂ] R →ₐ[ℂ] E ⊗[ℂ] K :=
    Algebra.TensorProduct.map (AlgHom.id ℂ E) (IsScalarTower.toAlgHom ℂ R K)
  have hr_int : IsIntegral ℂ (algebraMap R K r) := by
    by_contra hnot_int
    obtain ⟨O₀, hC_sub_O₀, hr_not_O₀⟩ := exists_valuationSubring_not_mem (algebraMap R K r) hnot_int
    let v₀ := O₀.valuation
    let coordK : E ⊗[ℂ] K →ₗ[ℂ] (Basis.ofVectorSpaceIndex ℂ E →₀ K) :=
      (tensorCoordMap bE).comp (TensorProduct.comm ℂ E K).toLinearMap
    let valG : E ⊗[ℂ] K → O₀.ValueGroup := fun x =>
      (coordK x).support.sup (fun β => v₀ (coordK x β))
    have hvalG_le_iff : ∀ (z : E ⊗[ℂ] K) (γ : O₀.ValueGroup),
        valG z ≤ γ ↔ ∀ β, v₀ (coordK z β) ≤ γ := by
      intro z γ; simp only [valG, Finset.sup_le_iff]
      constructor
      · intro h β
        by_cases hβ : β ∈ (coordK z).support
        · exact h β hβ
        · rw [Finsupp.not_mem_support_iff.mp hβ, map_zero]; exact bot_le
      · intro h β _; exact h β
    have hvalG_one : valG 1 = 1 := by
      have hv₀_C : ∀ c : ℂ, c ≠ 0 → v₀ (algebraMap ℂ K c) = 1 := by
        intro c hc
        apply le_antisymm ((O₀.valuation_le_one_iff _).mpr (hC_sub_O₀ c))
        have hinv : v₀ (algebraMap ℂ K c⁻¹) ≤ 1 := (O₀.valuation_le_one_iff _).mpr (hC_sub_O₀ c⁻¹)
        have hmul : v₀ (algebraMap ℂ K c) * v₀ (algebraMap ℂ K c⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
        calc (1 : O₀.ValueGroup) = v₀ (algebraMap ℂ K c) * v₀ (algebraMap ℂ K c⁻¹) := hmul.symm
          _ ≤ v₀ (algebraMap ℂ K c) * 1 := mul_le_mul_left' hinv _
          _ = v₀ (algebraMap ℂ K c) := mul_one _
      apply le_antisymm
      · rw [hvalG_le_iff]; intro β
        change v₀ (tensorCoordMap bE ((1 : K) ⊗ₜ[ℂ] (1 : E)) β) ≤ 1
        rw [tensorCoordMap_tmul_apply, Algebra.smul_def, mul_one]
        exact (O₀.valuation_le_one_iff _).mpr (hC_sub_O₀ _)
      · have h1_supp : (bE.repr (1 : E)).support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
          intro h0; exact one_ne_zero (bE.repr.injective (by simp [h0])))
        obtain ⟨β₀, hβ₀⟩ := h1_supp
        calc (1 : O₀.ValueGroup) = v₀ (algebraMap ℂ K (bE.repr (1 : E) β₀)) :=
              (hv₀_C _ (Finsupp.mem_support_iff.mp hβ₀)).symm
          _ = v₀ (coordK 1 β₀) := by
              change _ = v₀ (tensorCoordMap bE ((1 : K) ⊗ₜ[ℂ] (1 : E)) β₀)
              rw [tensorCoordMap_tmul_apply, Algebra.smul_def, mul_one]
          _ ≤ valG 1 := (hvalG_le_iff 1 (valG 1)).mp le_rfl β₀
    have hvalG_mul := gauss_val_mul O₀ hC_sub_O₀ bE
    have hvalG_δ : valG (embK (δ uE)) ≤ valG (embK uE) := by
      have hδK : ∀ z : E ⊗[ℂ] R, embK (δ z) = TensorProduct.map D.toLinearMap (LinearMap.id : K →ₗ[ℂ] K) (embK z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul e r' => simp [embK, δ, Algebra.TensorProduct.map_tmul]
        | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
      rw [hδK uE]
      exact gauss_val_deriv_le D O₀ hC_sub_O₀ bE (embK uE)
    have hvalG_w : valG (embK w) ≤ 1 := by
      have hprod : valG (embK vE) * valG (embK uE) = 1 := by
        rw [← hvalG_mul, ← map_mul, hvuE, map_one]; exact hvalG_one
      calc valG (embK w) = valG (embK vE * embK (δ uE)) := by rw [← map_mul]
        _ = valG (embK vE) * valG (embK (δ uE)) := hvalG_mul _ _
        _ ≤ valG (embK vE) * valG (embK uE) := mul_le_mul_left' hvalG_δ _
        _ = 1 := hprod
    have hcoord_w : coordK (embK w) α = algebraMap R K r :=
      coord_emb_map (IsScalarTower.toAlgHom ℂ R K) bE α w
    exact hr_not_O₀ ((O₀.valuation_le_one_iff _).mp (hcoord_w ▸ le_trans ((hvalG_le_iff _ _).mp le_rfl α) hvalG_w))
  obtain ⟨P, hP_monic, hP_eval⟩ := hr_int
  have hgen : ∀ (n : ℕ) (Q : Polynomial ℂ), Q ≠ 0 → Q.natDegree ≤ n →
      Polynomial.aeval (algebraMap R K r) Q = 0 → ∃ c : ℂ, algebraMap ℂ K c = algebraMap R K r := by
    intro n
    induction n with
    | zero =>
      intro Q hQ_ne hQ_deg hQ_eval
      have h0 : Q.natDegree = 0 := Nat.le_zero.mp hQ_deg
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hQ_ne hQ_eval
      simp only [Polynomial.aeval_C] at hQ_eval
      have : Q.coeff 0 = 0 := (algebraMap ℂ K).injective (by simpa using hQ_eval)
      exact (hQ_ne (by rw [this, map_zero])).elim
    | succ n ih =>
      intro Q hQ_ne hQ_deg hQ_eval
      by_cases hd0 : Q.natDegree = 0
      · exact ih Q hQ_ne (by omega) hQ_eval
      · have hdeg_ne : Q.degree ≠ 0 := by rw [Polynomial.degree_eq_natDegree hQ_ne]; exact_mod_cast hd0
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_root Q hdeg_ne
        obtain ⟨Q', hQQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hc
        have hQ'_ne : Q' ≠ 0 := fun h0 => hQ_ne (by rw [hQQ', h0, mul_zero])
        rw [hQQ', map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hQ_eval
        rcases mul_eq_zero.mp hQ_eval with hlin | hQ'_eval
        · exact ⟨c, (sub_eq_zero.mp hlin).symm⟩
        · have hQ'_deg : Q'.natDegree ≤ n := by
            have h1 : Q.natDegree = 1 + Q'.natDegree := by
              rw [hQQ', Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hQ'_ne,
                Polynomial.natDegree_X_sub_C]
            omega
          exact ih Q' hQ'_ne hQ'_deg hQ'_eval
  obtain ⟨c, hc⟩ := hgen P.natDegree P hP_monic.ne_zero le_rfl hP_eval
  refine ⟨c, IsFractionRing.injective R K ?_⟩
  rw [← IsScalarTower.algebraMap_apply ℂ R K]; exact hc

/-- **Rosenlicht's Unit Lemma** for `F ⊗[ℂ] R` (`R` a finitely generated `ℂ`-domain, `F` a field over `ℂ`):
every unit `u ∈ (F ⊗[ℂ] R)ˣ` specializing to `1` at `p₀ : R →ₐ[ℂ] ℂ` lies in `1 ⊗ R`! -/
theorem rosenlicht_unit_tensor {R F : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] [Field F] [Algebra ℂ F]
    (p₀ : R →ₐ[ℂ] ℂ) (u : (F ⊗[ℂ] R)ˣ)
    (hu₀ : Algebra.TensorProduct.lift (AlgHom.id ℂ F) ((Algebra.ofId ℂ F).comp p₀)
      (fun _ _ => Commute.all _ _) u.1 = 1) :
    ∃ r : R, u.1 = (1 : F) ⊗ₜ[ℂ] r := by
  classical
  let bR := Basis.ofVectorSpace ℂ R
  let fu := tensorCoordMap bR u.1
  let fu_inv := tensorCoordMap bR u⁻¹.1
  have hall_in_C : ∀ i, fu i ∈ Set.range (algebraMap ℂ F) := by
    intro i₀
    by_contra hnot
    let S : Finset F := insert (fu i₀) (fu.support.image fu ∪ fu_inv.support.image fu_inv)
    have hmem_S : fu i₀ ∈ S := Finset.mem_insert_self _ _
    obtain ⟨E, _, _, emb, D, cE, hSE, hce, hDc_ne⟩ := exists_field_emb_deriv_ne_zero S (fu i₀) hmem_S hnot
    have hfu_E : ∀ i ∈ fu.support, ∃ e : E, emb e = fu i := fun i hi =>
      hSE _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
    have hfu_inv_E : ∀ i ∈ fu_inv.support, ∃ e : E, emb e = fu_inv i := fun i hi =>
      hSE _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
    choose eu heu using hfu_E
    choose ev hev using hfu_inv_E
    let uE : E ⊗[ℂ] R := ∑ i ∈ fu.support.attach, eu i.1 i.2 ⊗ₜ[ℂ] bR i.1
    let vE : E ⊗[ℂ] R := ∑ i ∈ fu_inv.support.attach, ev i.1 i.2 ⊗ₜ[ℂ] bR i.1
    let incE : E ⊗[ℂ] R →ₐ[ℂ] F ⊗[ℂ] R := Algebra.TensorProduct.map emb (AlgHom.id ℂ R)
    have hincE_inj : Function.Injective incE :=
      tensor_map_id_injective emb.toLinearMap emb.injective
    have hincE_u : incE uE = u.1 := by
      rw [← tensorCoordMap_reconstruct bR u.1]
      simp only [uE, incE, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Finsupp.sum, fu]
      calc ∑ i ∈ (tensorCoordMap bR u.1).support.attach, emb (eu i.1 i.2) ⊗ₜ[ℂ] bR i.1
          = ∑ i ∈ (tensorCoordMap bR u.1).support.attach, (tensorCoordMap bR u.1 i.1) ⊗ₜ[ℂ] bR i.1 := by
            apply Finset.sum_congr rfl; intro i _; rw [heu i.1 i.2]
        _ = ∑ i ∈ (tensorCoordMap bR u.1).support, (tensorCoordMap bR u.1 i) ⊗ₜ[ℂ] bR i :=
            Finset.sum_attach (tensorCoordMap bR u.1).support (fun i => tensorCoordMap bR u.1 i ⊗ₜ[ℂ] bR i)
    have hincE_v : incE vE = u⁻¹.1 := by
      rw [← tensorCoordMap_reconstruct bR u⁻¹.1]
      simp only [vE, incE, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Finsupp.sum, fu_inv]
      calc ∑ i ∈ (tensorCoordMap bR u⁻¹.1).support.attach, emb (ev i.1 i.2) ⊗ₜ[ℂ] bR i.1
          = ∑ i ∈ (tensorCoordMap bR u⁻¹.1).support.attach, (tensorCoordMap bR u⁻¹.1 i.1) ⊗ₜ[ℂ] bR i.1 := by
            apply Finset.sum_congr rfl; intro i _; rw [hev i.1 i.2]
        _ = ∑ i ∈ (tensorCoordMap bR u⁻¹.1).support, (tensorCoordMap bR u⁻¹.1 i) ⊗ₜ[ℂ] bR i :=
            Finset.sum_attach (tensorCoordMap bR u⁻¹.1).support (fun i => tensorCoordMap bR u⁻¹.1 i ⊗ₜ[ℂ] bR i)
    have huvE : uE * vE = 1 := hincE_inj (by rw [map_mul, map_one, hincE_u, hincE_v, u.mul_inv])
    have hvuE : vE * uE = 1 := hincE_inj (by rw [map_mul, map_one, hincE_u, hincE_v, u.inv_mul])
    let δ : E ⊗[ℂ] R →ₗ[ℂ] E ⊗[ℂ] R := TensorProduct.map D.toLinearMap (LinearMap.id : R →ₗ[ℂ] R)
    let w : E ⊗[ℂ] R := vE * δ uE
    let bE := Basis.ofVectorSpace ℂ E
    have hr_in_C : ∀ α, tensorCoordMap bE ((TensorProduct.comm ℂ E R) w) α ∈ Set.range (algebraMap ℂ R) :=
      fun α => log_deriv_coord_in_C D uE vE hvuE bE α
    choose rc hrc using hr_in_C
    let e₀ : E := ∑ α ∈ (tensorCoordMap bE ((TensorProduct.comm ℂ E R) w)).support, rc α • bE α
    have hw_eq : w = e₀ ⊗ₜ[ℂ] (1 : R) := by
      have hrec := congr_arg (TensorProduct.comm ℂ E R).symm
        (tensorCoordMap_reconstruct bE ((TensorProduct.comm ℂ E R) w))
      rw [LinearEquiv.symm_apply_apply] at hrec
      rw [← hrec]
      simp only [e₀, TensorProduct.sum_tmul, Finsupp.sum, map_sum]
      apply Finset.sum_congr rfl; intro α _
      change bE α ⊗ₜ[ℂ] (tensorCoordMap bE ((TensorProduct.comm ℂ E R) w) α) = (rc α • bE α) ⊗ₜ[ℂ] (1 : R)
      rw [← hrc α, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    let ev₀ : E ⊗[ℂ] R →ₐ[ℂ] E :=
      Algebra.TensorProduct.lift (AlgHom.id ℂ E) ((Algebra.ofId ℂ E).comp p₀) (fun _ _ => Commute.all _ _)
    have hev₀_uE : ev₀ uE = 1 := by
      apply emb.injective
      change emb (ev₀ uE) = emb 1
      have hcomm : ∀ z : E ⊗[ℂ] R, emb (ev₀ z) =
          Algebra.TensorProduct.lift (AlgHom.id ℂ F) ((Algebra.ofId ℂ F).comp p₀)
            (fun _ _ => Commute.all _ _) (incE z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul e r' =>
          simp only [ev₀, incE, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
            AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply, map_mul, emb.commutes]
        | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
      rw [hcomm uE, hincE_u, hu₀, map_one]
    have hev₀_δ : ev₀ (δ uE) = D (ev₀ uE) := by
      have hgen : ∀ z : E ⊗[ℂ] R, ev₀ (δ z) = D (ev₀ z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul e r' =>
          simp only [δ, TensorProduct.map_tmul, Derivation.coeFn_coe, LinearMap.id_apply,
            ev₀, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
            Algebra.ofId_apply]
          rw [mul_comm (D e), mul_comm e, ← Algebra.smul_def, ← Algebra.smul_def, Derivation.map_smul]
        | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
      exact hgen uE
    have he₀_0 : e₀ = 0 := by
      have h1 : ev₀ w = e₀ := by rw [hw_eq]; simp [ev₀]
      rw [← h1]
      show ev₀ (vE * δ uE) = 0
      rw [map_mul, hev₀_δ, hev₀_uE, Derivation.map_one_eq_zero, mul_zero]
    have hδu_0 : δ uE = 0 := by
      calc δ uE = 1 * δ uE := (one_mul _).symm
        _ = (uE * vE) * δ uE := by rw [huvE]
        _ = uE * w := by rw [mul_assoc]
        _ = 0 := by rw [hw_eq, he₀_0, TensorProduct.zero_tmul, mul_zero]
    have hcoord_δ : ∀ (z : E ⊗[ℂ] R) (j), tensorCoordMap bR (δ z) j = D (tensorCoordMap bR z j) := by
      intro z j
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul e r' =>
        simp only [δ, TensorProduct.map_tmul, Derivation.coeFn_coe, LinearMap.id_apply,
          tensorCoordMap_tmul_apply, Derivation.map_smul]
      | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
    have hcoord_uE : tensorCoordMap bR uE i₀ = cE := by
      apply emb.injective
      change emb (tensorCoordMap bR uE i₀) = emb cE
      have hcomm : ∀ (z : E ⊗[ℂ] R) (j), emb (tensorCoordMap bR z j) = tensorCoordMap bR (incE z) j := by
        intro z j
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul e r' =>
          simp only [incE, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorCoordMap_tmul_apply,
            map_smul]
        | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
      rw [hcomm uE i₀, hincE_u, hce]
    have hD0 : D cE = 0 := by
      rw [← hcoord_uE, ← hcoord_δ, hδu_0, map_zero]; rfl
    exact hDc_ne hD0
  choose c hc using hall_in_C
  refine ⟨∑ i ∈ fu.support, c i • bR i, ?_⟩
  rw [← tensorCoordMap_reconstruct bR u.1]
  simp only [TensorProduct.tmul_sum, Finsupp.sum, fu]
  apply Finset.sum_congr rfl; intro i _
  rw [← hc i, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

/-! ## Section 5: Formal Logarithm & Exponential for Commuting Nilpotent Operators -/

section UnipLogExp

/-- Evaluate a rational polynomial `P ∈ ℚ[X]` at an element `a` of any (possibly non-commutative) `ℚ`-algebra `R`. -/
noncomputable def evalQ {R : Type*} [Ring R] [Algebra ℚ R] (a : R) (P : Polynomial ℚ) : R :=
  Polynomial.eval₂RingHom' (algebraMap ℚ R) a (fun q => Algebra.commute_algebraMap_left q a) P

/-- Truncated formal logarithm polynomial `L_m(X) = ∑_{k=1}^{m-1} ((-1)^{k-1} / k) X^k ∈ ℚ[X]`. -/
noncomputable def logPoly (m : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Ico 1 m, Polynomial.C (((-1 : ℚ) ^ (k - 1)) / (k : ℚ)) * Polynomial.X ^ k

/-- Truncated formal exponential polynomial `E_m(X) = ∑_{k=0}^{m-1} (1 / k!) X^k ∈ ℚ[X]`. -/
noncomputable def expPoly (m : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range m, Polynomial.C ((Nat.factorial k : ℚ)⁻¹) * Polynomial.X ^ k

private lemma derivative_logPoly (m : ℕ) (hm : 1 ≤ m) :
    (1 + Polynomial.X) * Polynomial.derivative (logPoly m) = 1 - (-Polynomial.X) ^ (m - 1) := by
  have hder : Polynomial.derivative (logPoly m) =
      ∑ k ∈ Finset.range (m - 1), Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ k := by
    simp only [logPoly, map_sum, Polynomial.derivative_C_mul_X_pow]
    have hshift : ∀ k ∈ Finset.Ico 1 m,
        Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ) * (k : ℚ)) * Polynomial.X ^ (k - 1) =
        Polynomial.C ((-1 : ℚ) ^ (k - 1)) * Polynomial.X ^ (k - 1) := by
      intro k hk
      have hk_pos : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hk).1; omega)
      rw [div_mul_cancel₀ _ hk_pos]
    rw [Finset.sum_congr rfl hshift]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; dsimp only; rw [Finset.mem_range]; have := Finset.mem_Ico.mp hk; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have h1 := (Finset.mem_Ico.mp hk₁).1; have h2 := (Finset.mem_Ico.mp hk₂).1; omega
    · intro j hj
      refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩, by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hder]
  have hsum : ∑ k ∈ Finset.range (m - 1), Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ k =
      ∑ k ∈ Finset.range (m - 1), (-Polynomial.X) ^ k := by
    apply Finset.sum_congr rfl; intro k _
    rw [neg_eq_neg_one_mul (Polynomial.X : Polynomial ℚ), mul_pow]
    simp only [map_pow, map_neg, map_one]
  rw [hsum]
  have hgeom := geom_sum_mul (-Polynomial.X : Polynomial ℚ) (m - 1)
  linear_combination -hgeom

private lemma derivative_expPoly (m : ℕ) (hm : 1 ≤ m) :
    Polynomial.derivative (expPoly m) =
      expPoly m - Polynomial.C ((Nat.factorial (m - 1) : ℚ)⁻¹) * Polynomial.X ^ (m - 1) := by
  have hder : Polynomial.derivative (expPoly m) = expPoly (m - 1) := by
    simp only [expPoly, map_sum, Polynomial.derivative_C_mul_X_pow]
    cases m with
    | zero => omega
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      apply Finset.sum_congr rfl; intro k _
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((k + 1 : ℕ) : ℚ)⁻¹,
        mul_assoc, inv_mul_cancel₀ hk1, mul_one]
  rw [hder]
  cases m with
  | zero => omega
  | succ n =>
    simp only [expPoly, Finset.sum_range_succ, Nat.add_sub_cancel]
    ring

/-- Formal power-series identity: `X^m ∣ (expPoly m).comp (logPoly m) - (1 + X)` in `ℚ[X]`. -/
lemma X_pow_dvd_expPoly_comp_logPoly (m : ℕ) (hm : 1 ≤ m) :
    Polynomial.X ^ m ∣ (expPoly m).comp (logPoly m) - (1 + Polynomial.X) := by
  let L := logPoly m
  let E := expPoly m
  let Q : Polynomial ℚ := E.comp L - (1 + Polynomial.X)
  have hL_eval0 : L.eval 0 = 0 := by
    simp only [L, logPoly, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    apply Finset.sum_eq_zero; intro k hk
    have hk1 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    rw [zero_pow hk1, mul_zero]
  have hX_dvd_L : Polynomial.X ∣ L := Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hL_eval0)
  have hQ0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, hL_eval0, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, add_zero]
    simp only [E, expPoly, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; rw [zero_pow hk0, mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr hm)).elim
  have hdiff_dvd : Polynomial.X ^ (m - 1) ∣ (1 + Polynomial.X) * Polynomial.derivative Q - Q := by
    have hQ' : Polynomial.derivative Q = (Polynomial.derivative E).comp L * Polynomial.derivative L - 1 := by
      simp [Q, Polynomial.derivative_sub, Polynomial.derivative_comp, Polynomial.derivative_add, mul_comm]
    have hcalc : (1 + Polynomial.X) * Polynomial.derivative Q - Q =
        ((Polynomial.derivative E).comp L) * ((1 + Polynomial.X) * Polynomial.derivative L) - E.comp L := by
      rw [hQ']; ring
    rw [hcalc, derivative_expPoly m hm, derivative_logPoly m hm]
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
    have h1 : Polynomial.X ^ (m - 1) ∣ L ^ (m - 1) := pow_dvd_pow_of_dvd hX_dvd_L (m - 1)
    have h2 : (Polynomial.X : Polynomial ℚ) ^ (m - 1) ∣ (-Polynomial.X) ^ (m - 1) := by
      rw [neg_eq_neg_one_mul (Polynomial.X : Polynomial ℚ), mul_pow]; exact dvd_mul_left _ _
    have hrew : (E.comp L - Polynomial.C ((Nat.factorial (m - 1) : ℚ)⁻¹) * L ^ (m - 1)) *
        (1 - (-Polynomial.X) ^ (m - 1)) - E.comp L =
        -(E.comp L * (-Polynomial.X) ^ (m - 1)) -
        Polynomial.C ((Nat.factorial (m - 1) : ℚ)⁻¹) * L ^ (m - 1) * (1 - (-Polynomial.X) ^ (m - 1)) := by ring
    rw [hrew]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right h2 _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _)
  have hQ_coeff : ∀ k < m, Q.coeff k = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hQ0
    | succ k ih =>
      intro hkm
      have hk_prev : Q.coeff k = 0 := ih (Nat.lt_of_succ_lt hkm)
      have hkm1 : k < m - 1 := by omega
      obtain ⟨R, hR⟩ := hdiff_dvd
      have hcoeff0 : ((1 + Polynomial.X) * Polynomial.derivative Q - Q).coeff k = 0 := by
        rw [hR, Polynomial.coeff_X_pow_mul']
        simp [not_le.mpr hkm1]
      rw [Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative] at hcoeff0
      have hmul0 : ((k : ℚ) + 1) * Q.coeff (k + 1) = 0 := by
        cases k with
        | zero =>
          rw [Polynomial.coeff_X_mul_zero, hk_prev] at hcoeff0
          linarith
        | succ k' =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hk_prev] at hcoeff0
          linarith
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hmul0).resolve_left hne
  rw [Polynomial.X_pow_dvd_iff]
  exact hQ_coeff

private lemma X_pow_dvd_logPoly_shift {Q : Type*} [CommRing Q] [Algebra ℚ Q]
    (m : ℕ) (hm : 1 ≤ m) (y : Q) (hy_pow : y ^ m = 0) :
    let L2 : Polynomial Q := (logPoly (2 * m)).map (algebraMap ℚ Q)
    let lin : Polynomial Q := Polynomial.C y + Polynomial.C (1 + y) * Polynomial.X
    Polynomial.X ^ m ∣ L2.comp lin - L2 - Polynomial.C (L2.eval y) := by
  intro L2 lin
  let H : Polynomial Q := L2.comp lin - L2 - Polynomial.C (L2.eval y)
  have hH0 : H.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [H, lin, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero]
    have hL2_0 : L2.eval 0 = 0 := by
      simp only [L2, logPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      apply Finset.sum_eq_zero; intro k hk
      rw [zero_pow (by have := (Finset.mem_Ico.mp hk).1; omega), mul_zero]
    rw [hL2_0]; ring
  have hlin_pow : Polynomial.X ^ m ∣ lin ^ (2 * m - 1) := by
    rw [add_pow]
    refine Finset.dvd_sum fun k hk => ?_
    have hk_le : k ≤ 2 * m - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkm : m ≤ k
    · have hy0 : (Polynomial.C y) ^ k = 0 := by
        rw [← map_pow, ← Nat.add_sub_of_le hkm, pow_add, hy_pow, zero_mul, map_zero]
      rw [hy0, zero_mul, zero_mul]; exact dvd_zero _
    · have hrem : m ≤ 2 * m - 1 - k := by omega
      have h1 : Polynomial.X ^ m ∣ (Polynomial.C (1 + y) * Polynomial.X) ^ (2 * m - 1 - k) := by
        rw [mul_pow]; exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X hrem) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
  have h1X_H' : Polynomial.X ^ m ∣ (1 + Polynomial.X) * Polynomial.derivative H := by
    have hder_L2 : (1 + Polynomial.X) * Polynomial.derivative L2 = 1 - (-Polynomial.X) ^ (2 * m - 1) := by
      have h := congr_arg (Polynomial.map (algebraMap ℚ Q)) (derivative_logPoly (2 * m) (by omega))
      simpa [L2, Polynomial.derivative_map] using h
    have hH' : Polynomial.derivative H =
        (Polynomial.derivative L2).comp lin * Polynomial.C (1 + y) - Polynomial.derivative L2 := by
      simp only [H, lin, Polynomial.derivative_sub, Polynomial.derivative_comp, Polynomial.derivative_add,
        Polynomial.derivative_C, Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one,
        zero_add, sub_zero]
      ring
    have h1lin : 1 + lin = Polynomial.C (1 + y) * (1 + Polynomial.X) := by
      simp only [lin, map_add, map_one]; ring
    have hcomp_der : (1 + lin) * (Polynomial.derivative L2).comp lin = 1 - (-lin) ^ (2 * m - 1) := by
      have h := congr_arg (fun p => p.comp lin) hder_L2
      simpa [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
        Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.neg_comp] using h
    have hcalc : (1 + Polynomial.X) * Polynomial.derivative H =
        (1 + lin) * (Polynomial.derivative L2).comp lin - (1 + Polynomial.X) * Polynomial.derivative L2 := by
      rw [hH', h1lin]; ring
    rw [hcalc, hcomp_der, hder_L2]
    have hrew : 1 - (-lin) ^ (2 * m - 1) - (1 - (-Polynomial.X) ^ (2 * m - 1)) =
        (-Polynomial.X) ^ (2 * m - 1) - (-lin) ^ (2 * m - 1) := by ring
    rw [hrew]
    refine dvd_sub ?_ ?_
    · rw [neg_eq_neg_one_mul (Polynomial.X : Polynomial Q), mul_pow]
      exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (by omega)) _
    · rw [neg_eq_neg_one_mul lin, mul_pow]
      exact dvd_mul_of_dvd_right hlin_pow _
  have hH_coeff : ∀ k < m, H.coeff k = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hH0
    | succ k ih =>
      intro hkm
      have hk_prev : H.coeff k = 0 := ih (Nat.lt_of_succ_lt hkm)
      obtain ⟨U, hU⟩ := h1X_H'
      have hcoeff0 : ((1 + Polynomial.X) * Polynomial.derivative H).coeff k = 0 := by
        rw [hU, Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr (Nat.lt_of_succ_lt hkm))]
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative] at hcoeff0
      have hmul0 : ((k + 1 : ℕ) : Q) * H.coeff (k + 1) = 0 := by
        cases k with
        | zero =>
          rw [Polynomial.coeff_X_mul_zero, add_zero] at hcoeff0
          simpa [mul_comm] using hcoeff0
        | succ k' =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hk_prev, zero_mul, add_zero] at hcoeff0
          simpa [mul_comm] using hcoeff0
      have hunit : IsUnit ((k + 1 : ℕ) : Q) := by
        have hq : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have : ((k + 1 : ℕ) : Q) = algebraMap ℚ Q ((k + 1 : ℕ) : ℚ) := by
          simp only [map_natCast]
        rw [this]
        exact (isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ Q)
      exact hunit.mul_right_eq_zero.mp hmul0
  exact Polynomial.X_pow_dvd_iff.mpr hH_coeff

/-- **Unipotent Log-Additivity** for commuting nilpotent endomorphisms in any `ℚ`-algebra `R`. -/
lemma evalQ_logPoly_mul_of_comm {R : Type*} [Ring R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) {a b : R} (hcomm : Commute a b)
    (ha : a ^ m = 0) (hb : b ^ m = 0) (hab : (a + b + a * b) ^ m = 0) :
    evalQ (a + b + a * b) (logPoly m) = evalQ a (logPoly m) + evalQ b (logPoly m) := by
  have htrunc : ∀ x : R, x ^ m = 0 → evalQ x (logPoly (2 * m)) = evalQ x (logPoly m) := by
    intro x hx
    simp only [evalQ, logPoly, map_sum, map_mul, map_pow]
    symm
    apply Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega))
    intro k hk hnot
    have hkm : m ≤ k := by
      have h1 := Finset.mem_Ico.mp hk
      rw [Finset.mem_Ico] at hnot; omega
    have hX : Polynomial.eval₂RingHom' (algebraMap ℚ R) x (fun q => Algebra.commute_algebraMap_left q x) Polynomial.X = x := by
      simp [Polynomial.eval₂RingHom']
    rw [hX, ← Nat.add_sub_of_le hkm, pow_add, hx, zero_mul, mul_zero]
  rw [← htrunc _ hab, ← htrunc _ ha, ← htrunc _ hb]
  let IY : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X ^ m}
  let y : Polynomial ℚ ⧸ IY := Ideal.Quotient.mk IY Polynomial.X
  let L2 : Polynomial (Polynomial ℚ ⧸ IY) := (logPoly (2 * m)).map (algebraMap ℚ (Polynomial ℚ ⧸ IY))
  let lin : Polynomial (Polynomial ℚ ⧸ IY) := Polynomial.C y + Polynomial.C (1 + y) * Polynomial.X
  let H : Polynomial (Polynomial ℚ ⧸ IY) := L2.comp lin - L2 - Polynomial.C (L2.eval y)
  have hy_pow : y ^ m = 0 := by
    change Ideal.Quotient.mk IY (Polynomial.X ^ m) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
  have hXm_dvd_H : Polynomial.X ^ m ∣ H := X_pow_dvd_logPoly_shift m hm y hy_pow
  let evB_poly : Polynomial ℚ →+* R :=
    Polynomial.eval₂RingHom' (algebraMap ℚ R) b (fun q => Algebra.commute_algebraMap_left q b)
  let evB : (Polynomial ℚ ⧸ IY) →+* R :=
    Ideal.Quotient.lift IY evB_poly (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp [evB_poly, map_mul, map_pow, Polynomial.eval₂RingHom', hb])
  have hevB_y : evB y = b := by simp [evB, evB_poly, y, Polynomial.eval₂RingHom']
  have hevB_alg : ∀ q : ℚ, evB (algebraMap ℚ (Polynomial ℚ ⧸ IY) q) = algebraMap ℚ R q := fun q => by
    change evB (Ideal.Quotient.mk IY (Polynomial.C q)) = algebraMap ℚ R q
    simp [evB, evB_poly, Polynomial.eval₂RingHom']
  have hevB_comm : ∀ r : Polynomial ℚ ⧸ IY, Commute (evB r) a := by
    intro r
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    show Commute (evB_poly p) a
    induction p using Polynomial.induction_on' with
    | h_add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
    | h_monomial k c =>
      have hm_eq : evB_poly (Polynomial.monomial k c) = algebraMap ℚ R c * b ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        simp [evB_poly, Polynomial.eval₂RingHom']
      rw [hm_eq]
      exact (Algebra.commute_algebraMap_left c a).mul_left (hcomm.symm.pow_left k)
  let evalA : Polynomial (Polynomial ℚ ⧸ IY) →+* R := Polynomial.eval₂RingHom' evB a hevB_comm
  have hevalA_C : ∀ r : Polynomial ℚ ⧸ IY, evalA (Polynomial.C r) = evB r := fun r => by
    simp [evalA, Polynomial.eval₂RingHom']
  have hevalA_X : evalA Polynomial.X = a := by simp [evalA, Polynomial.eval₂RingHom']
  have hevalA_H : evalA H = 0 := by
    obtain ⟨W, hW⟩ := hXm_dvd_H
    rw [hW, map_mul, map_pow, hevalA_X, ha, zero_mul]
  have hevalA_L2 : ∀ P : Polynomial (Polynomial ℚ ⧸ IY), evalA (L2.comp P) = evalQ (evalA P) (logPoly (2 * m)) := by
    intro P
    simp only [L2, logPoly, evalQ, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.sum_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, map_sum, map_mul, map_pow]
    apply Finset.sum_congr rfl; intro k _
    rw [hevalA_C, hevB_alg]
    simp [Polynomial.eval₂RingHom']
  have hevalA_lin : evalA lin = a + b + a * b := by
    simp only [lin, map_add, map_mul, hevalA_C, hevalA_X, map_one, hevB_y]
    rw [add_mul, one_mul, hcomm.eq]; abel
  have hevalA_L2_self : evalA L2 = evalQ a (logPoly (2 * m)) := by
    have := hevalA_L2 Polynomial.X
    simpa [hevalA_X] using this
  have hevalA_L2_y : evalA (Polynomial.C (L2.eval y)) = evalQ b (logPoly (2 * m)) := by
    rw [hevalA_C]
    simp only [L2, logPoly, evalQ, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow,
      hevB_alg, hevB_y]
    apply Finset.sum_congr rfl; intro k _
    simp [Polynomial.eval₂RingHom']
  simp only [H, map_sub, hevalA_L2, hevalA_lin, hevalA_L2_self, hevalA_L2_y] at hevalA_H
  have hsub : evalQ (a + b + a * b) (logPoly (2 * m)) - (evalQ a (logPoly (2 * m)) + evalQ b (logPoly (2 * m))) = 0 := by
    rw [sub_add_eq_sub_sub]; exact hevalA_H
  exact sub_eq_zero.mp hsub

/-- **Unipotent Exp-Log Inversion**: if `a^m = 0` (`m ≥ 1`) in any `ℚ`-algebra `R`,
then `evalQ (evalQ a (logPoly m)) (expPoly m) = 1 + a`! -/
lemma evalQ_expPoly_logPoly {R : Type*} [Ring R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) {a : R} (ha : a ^ m = 0) :
    evalQ (evalQ a (logPoly m)) (expPoly m) = 1 + a := by
  let ev : Polynomial ℚ →+* R :=
    Polynomial.eval₂RingHom' (algebraMap ℚ R) a (fun q => Algebra.commute_algebraMap_left q a)
  have hev_comp : ∀ P Q : Polynomial ℚ, ev (P.comp Q) = evalQ (ev Q) P := by
    intro P Q
    induction P using Polynomial.induction_on' with
    | h_add p₁ p₂ h₁ h₂ => rw [Polynomial.add_comp, map_add, h₁, h₂]; simp [evalQ]
    | h_monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow]
      simp [ev, evalQ, Polynomial.eval₂RingHom']
  obtain ⟨W, hW⟩ := X_pow_dvd_expPoly_comp_logPoly m hm
  have h1 := congr_arg ev hW
  rw [map_sub, hev_comp, map_add, map_one, map_mul, map_pow] at h1
  have hevX : ev Polynomial.X = a := by simp [ev, Polynomial.eval₂RingHom']
  rw [hevX, ha, zero_mul] at h1
  exact sub_eq_zero.mp h1

end UnipLogExp

end FX99Mod4b1

-- ==================== FX99_Mod4b2_Main.lean ====================

/-!
# FX99 Module 4b2: Bounded-Degree Orbit Theorem (Cantat–Regeta–Xie Theorem B) & Main Theorem

Proves:
1. `exists_irred_family_in_centralizer`: From an uncountable centralizer `H ≤ Aut_ℂ(A)`,
   extract an irreducible affine family `(R, p₀, Φ, Φ_inv, φ)` in `H` with `φ p₀ = 1`.
2. `bounded_Lbar_span`: Pass to `L = K^G`, `L̄ = AlgebraicClosure L`, prove `K ⊗[L] L̄` is a field
   with fixed field `L̄`, prove generic orbit stabilization + dense orbit via `prime_chain_stabilizes`,
   `invariant_subspace_eq_bot_of_fixedField`, and `dominant_open_image`, obtaining a finite-dimensional
   `G`-invariant `L̄`-subspace `U ⊆ A_{L̄}`.
3. `exists_finiteDim_invariant_of_uncountable_centralizer`: Combine simultaneous generalized
   eigenspaces over `L̄`, `rosenlicht_unit_tensor`, and `unipLog`/`unipExp` to obtain a
   finite-dimensional `G`-invariant `ℂ`-subspace `W ⊆ A` generating `A`.
4. `equiv_of_aut_equiv`: Exact target theorem `fate-x::99`.
-/

namespace FX99Mod4b2

open scoped TensorProduct
open FX99Mod1 FX99Mod2 FX99Mod3 FX99Mod4a FX99Mod4b1

/-! ## Section 1: Irreducible Affine Family in an Uncountable Centralizer -/

private lemma exists_filtration_bound_uncountable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (H : Subgroup (A ≃ₐ[ℂ] A))
    (hH_uncount : ¬ (H : Set (A ≃ₐ[ℂ] A)).Countable)
    {r : ℕ} (x : Fin r → A) (hπ_surj : Function.Surjective (MvPolynomial.aeval (R := ℂ) x)) :
    ∃ d : ℕ, ¬ ({g : A ≃ₐ[ℂ] A | g ∈ H ∧ ∀ j : Fin r,
      g (x j) ∈ Submodule.span ℂ (Set.range (fun e : Fin r → Fin (d + 1) => ∏ k : Fin r, x k ^ (e k).val)) ∧
      g⁻¹ (x j) ∈ Submodule.span ℂ (Set.range (fun e : Fin r → Fin (d + 1) => ∏ k : Fin r, x k ^ (e k).val))}).Countable := by
  classical
  let monX (d : ℕ) : (Fin r → Fin (d + 1)) → A := fun e => ∏ j : Fin r, x j ^ (e j).val
  let Ad (d : ℕ) : Submodule ℂ A := Submodule.span ℂ (Set.range (monX d))
  have hAd_cover : ∀ a : A, ∃ d : ℕ, a ∈ Ad d := by
    intro a
    obtain ⟨f, rfl⟩ := hπ_surj a
    let d : ℕ := f.support.sup (fun m => Finset.univ.sup (fun j => m j))
    refine ⟨d, ?_⟩
    rw [MvPolynomial.as_sum f, map_sum]
    refine Submodule.sum_mem (Ad d) fun m hm => ?_
    rw [MvPolynomial.aeval_monomial]
    have hmj : ∀ j : Fin r, m j < d + 1 := fun j => Nat.lt_succ_of_le
      (le_trans (Finset.le_sup (f := fun j => m j) (Finset.mem_univ j))
        (Finset.le_sup (f := fun m => Finset.univ.sup (fun j => m j)) hm))
    let e : Fin r → Fin (d + 1) := fun j => ⟨m j, hmj j⟩
    have hprod : m.prod (fun j k => x j ^ k) = monX d e := by
      simp only [monX, e, Finsupp.prod]
      apply Finset.prod_subset (Finset.subset_univ m.support)
      intro j _ hj; rw [Finsupp.not_mem_support_iff.mp hj, pow_zero]
    rw [hprod, ← Algebra.smul_def]
    exact Submodule.smul_mem (Ad d) _ (Submodule.subset_span ⟨e, rfl⟩)
  let Hd (d : ℕ) : Set (A ≃ₐ[ℂ] A) :=
    {g | g ∈ H ∧ ∀ j : Fin r, g (x j) ∈ Ad d ∧ g⁻¹ (x j) ∈ Ad d}
  have hAd_mono : ∀ {a b}, a ≤ b → Ad a ≤ Ad b := by
    intro a b hab
    rw [Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    refine Submodule.subset_span ⟨fun j => ⟨(e j).val, lt_of_lt_of_le (e j).2 (Nat.add_le_add_right hab 1)⟩, ?_⟩
    simp only [monX]
  have hH_union : (H : Set (A ≃ₐ[ℂ] A)) = ⋃ d : ℕ, Hd d := by
    ext g
    simp only [Set.mem_iUnion, Hd, Set.mem_setOf_eq]
    constructor
    · intro hg
      choose d₁ hd₁ using fun j => hAd_cover (g (x j))
      choose d₂ hd₂ using fun j => hAd_cover (g⁻¹ (x j))
      let d := Finset.univ.sup (fun j => max (d₁ j) (d₂ j))
      have h1 : ∀ j, d₁ j ≤ d := fun j =>
        le_trans (le_max_left (d₁ j) (d₂ j))
          (Finset.le_sup (f := fun k => max (d₁ k) (d₂ k)) (Finset.mem_univ j))
      have h2 : ∀ j, d₂ j ≤ d := fun j =>
        le_trans (le_max_right (d₁ j) (d₂ j))
          (Finset.le_sup (f := fun k => max (d₁ k) (d₂ k)) (Finset.mem_univ j))
      refine ⟨d, hg, fun j => ⟨hAd_mono (h1 j) (hd₁ j), hAd_mono (h2 j) (hd₂ j)⟩⟩
    · rintro ⟨_, hg, _⟩; exact hg
  by_contra hall
  push_neg at hall
  apply hH_uncount
  rw [hH_union]
  exact Set.countable_iUnion hall

private lemma build_Hd_ideal_mp {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (H : Subgroup (A ≃ₐ[ℂ] A)) (S_cent : Set (A ≃ₐ[ℂ] A))
    (hS_cent : (H : Set (A ≃ₐ[ℂ] A)) = {g | ∀ s ∈ S_cent, g * s = s * g})
    {r B : ℕ} (x : Fin r → A) (hπ_surj : Function.Surjective (MvPolynomial.aeval (R := ℂ) x))
    (Ad : Submodule ℂ A) (bAd : Basis (Fin B) ℂ Ad)
    (E : Fin B → MvPolynomial (Fin r) ℂ) (hE : ∀ b, MvPolynomial.aeval x (E b) = (bAd b).1)
    (Ls : (A ≃ₐ[ℂ] A) → Fin r → MvPolynomial (Fin r) ℂ) (hLs : ∀ s j, MvPolynomial.aeval x (Ls s j) = s (x j))
    (z : (Fin 2 × Fin r × Fin B) → ℂ)
    (hall :
      let eb : Fin B → A := fun b => (bAd b).1
      let PolyZ := MvPolynomial (Fin 2 × Fin r × Fin B) ℂ
      let Ψ_P : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A ⊗[ℂ] PolyZ :=
        MvPolynomial.aeval (fun j => ∑ b : Fin B, eb b ⊗ₜ[ℂ] MvPolynomial.X (0, j, b))
      let Ψ_Q : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A ⊗[ℂ] PolyZ :=
        MvPolynomial.aeval (fun j => ∑ b : Fin B, eb b ⊗ₜ[ℂ] MvPolynomial.X (1, j, b))
      let evZ : A ⊗[ℂ] PolyZ →ₐ[ℂ] A :=
        Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp (MvPolynomial.aeval z))
          (fun _ _ => Commute.all _ _)
      (∀ f ∈ RingHom.ker (MvPolynomial.aeval (R := ℂ) x).toRingHom, evZ (Ψ_P f) = 0) ∧
      (∀ f ∈ RingHom.ker (MvPolynomial.aeval (R := ℂ) x).toRingHom, evZ (Ψ_Q f) = 0) ∧
      (∀ j : Fin r, evZ ((∑ b : Fin B, Ψ_P (E b) * ((1 : A) ⊗ₜ[ℂ] MvPolynomial.X (1, j, b))) - x j ⊗ₜ[ℂ] (1 : PolyZ)) = 0) ∧
      (∀ j : Fin r, evZ ((∑ b : Fin B, Ψ_Q (E b) * ((1 : A) ⊗ₜ[ℂ] MvPolynomial.X (0, j, b))) - x j ⊗ₜ[ℂ] (1 : PolyZ)) = 0) ∧
      (∀ s ∈ S_cent, ∀ j : Fin r, evZ (Ψ_P (Ls s j) - Algebra.TensorProduct.map s.toAlgHom (AlgHom.id ℂ PolyZ) (Ψ_P (MvPolynomial.X j))) = 0)) :
    ∃ g : A ≃ₐ[ℂ] A, (g ∈ H ∧ ∀ j : Fin r, g (x j) ∈ Ad ∧ g⁻¹ (x j) ∈ Ad) ∧
      (∀ j : Fin r, g (x j) = ∑ b : Fin B, z (0, j, b) • (bAd b).1) ∧
      (∀ j : Fin r, g⁻¹ (x j) = ∑ b : Fin B, z (1, j, b) • (bAd b).1) := by
  classical
  let π : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A := MvPolynomial.aeval x
  let eb : Fin B → A := fun b => (bAd b).1
  let PolyZ := MvPolynomial (Fin 2 × Fin r × Fin B) ℂ
  let Ψ_P : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A ⊗[ℂ] PolyZ :=
    MvPolynomial.aeval (fun j => ∑ b : Fin B, eb b ⊗ₜ[ℂ] MvPolynomial.X (0, j, b))
  let Ψ_Q : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A ⊗[ℂ] PolyZ :=
    MvPolynomial.aeval (fun j => ∑ b : Fin B, eb b ⊗ₜ[ℂ] MvPolynomial.X (1, j, b))
  let evZ : A ⊗[ℂ] PolyZ →ₐ[ℂ] A :=
    Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp (MvPolynomial.aeval z))
      (fun _ _ => Commute.all _ _)
  rcases hall with ⟨hallP, hallQ, hallLR, hallRL, hallCent⟩
  have hevZ_ΨP : ∀ f : MvPolynomial (Fin r) ℂ,
      evZ (Ψ_P f) = MvPolynomial.aeval (fun j => ∑ b : Fin B, z (0, j, b) • eb b) f := fun f => by
    have hcomp : evZ.comp Ψ_P = MvPolynomial.aeval (fun j => ∑ b : Fin B, z (0, j, b) • eb b) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, Ψ_P, MvPolynomial.aeval_X, map_sum, evZ,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, Algebra.ofId_apply]
      apply Finset.sum_congr rfl; intro b _
      rw [show (MvPolynomial.aeval z) (MvPolynomial.X (0, j, b) : PolyZ) = z (0, j, b) from MvPolynomial.aeval_X z (0, j, b),
        Algebra.smul_def, mul_comm]
    exact AlgHom.congr_fun hcomp f
  have hevZ_ΨQ : ∀ f : MvPolynomial (Fin r) ℂ,
      evZ (Ψ_Q f) = MvPolynomial.aeval (fun j => ∑ b : Fin B, z (1, j, b) • eb b) f := fun f => by
    have hcomp : evZ.comp Ψ_Q = MvPolynomial.aeval (fun j => ∑ b : Fin B, z (1, j, b) • eb b) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, Ψ_Q, MvPolynomial.aeval_X, map_sum, evZ,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, Algebra.ofId_apply]
      apply Finset.sum_congr rfl; intro b _
      rw [show (MvPolynomial.aeval z) (MvPolynomial.X (1, j, b) : PolyZ) = z (1, j, b) from MvPolynomial.aeval_X z (1, j, b),
        Algebra.smul_def, mul_comm]
    exact AlgHom.congr_fun hcomp f
  let gFun : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A :=
    MvPolynomial.aeval (fun j => ∑ b : Fin B, z (0, j, b) • eb b)
  let gInvFun : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A :=
    MvPolynomial.aeval (fun j => ∑ b : Fin B, z (1, j, b) • eb b)
  have hkerP : ∀ f ∈ RingHom.ker π.toRingHom, gFun f = 0 := fun f hf => by
    rw [← hevZ_ΨP f]; exact hallP f hf
  have hkerQ : ∀ f ∈ RingHom.ker π.toRingHom, gInvFun f = 0 := fun f hf => by
    rw [← hevZ_ΨQ f]; exact hallQ f hf
  let eQ := Ideal.quotientKerAlgEquivOfSurjective hπ_surj
  let gHom : A →ₐ[ℂ] A := (Ideal.Quotient.liftₐ (RingHom.ker π.toRingHom) gFun hkerP).comp eQ.symm.toAlgHom
  let gInvHom : A →ₐ[ℂ] A := (Ideal.Quotient.liftₐ (RingHom.ker π.toRingHom) gInvFun hkerQ).comp eQ.symm.toAlgHom
  have hgHom_π : ∀ f, gHom (π f) = gFun f := fun f => by
    have h1 : eQ.symm (π f) = Ideal.Quotient.mk (RingHom.ker π.toRingHom) f := by
      apply eQ.injective; rw [eQ.apply_symm_apply]; rfl
    show Ideal.Quotient.liftₐ _ gFun hkerP (eQ.symm (π f)) = gFun f
    rw [h1]; rfl
  have hgInvHom_π : ∀ f, gInvHom (π f) = gInvFun f := fun f => by
    have h1 : eQ.symm (π f) = Ideal.Quotient.mk (RingHom.ker π.toRingHom) f := by
      apply eQ.injective; rw [eQ.apply_symm_apply]; rfl
    show Ideal.Quotient.liftₐ _ gInvFun hkerQ (eQ.symm (π f)) = gInvFun f
    rw [h1]; rfl
  have hleft : gHom.comp gInvHom = AlgHom.id ℂ A := by
    apply AlgHom.ext; intro a
    obtain ⟨f, rfl⟩ := hπ_surj a
    have hcomp : (gHom.comp gInvHom).comp π = π := by
      apply MvPolynomial.algHom_ext; intro j
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hgInvHom_π]
      simp only [gInvFun, π, MvPolynomial.aeval_X]
      rw [map_sum]
      have hrel := hallLR j
      rw [map_sub, map_sum] at hrel
      have hsub : (∑ b : Fin B, z (1, j, b) • gHom (eb b)) - x j = 0 := by
        convert hrel using 2
        · apply Finset.sum_congr rfl; intro b _
          rw [map_mul, hevZ_ΨP, ← hgHom_π, hE b]
          change z (1, j, b) • gHom (eb b) = gHom (eb b) * (1 * algebraMap ℂ A (MvPolynomial.aeval z (MvPolynomial.X (1, j, b) : PolyZ)))
          rw [MvPolynomial.aeval_X, one_mul, Algebra.smul_def, mul_comm]
        · simp [evZ]
      have hsum_eq : ∑ b : Fin B, gHom (z (1, j, b) • eb b) = ∑ b : Fin B, z (1, j, b) • gHom (eb b) := by
        apply Finset.sum_congr rfl; intro b _; rw [map_smul]
      rw [hsum_eq]; exact sub_eq_zero.mp hsub
    exact AlgHom.congr_fun hcomp f
  have hright : gInvHom.comp gHom = AlgHom.id ℂ A := by
    apply AlgHom.ext; intro a
    obtain ⟨f, rfl⟩ := hπ_surj a
    have hcomp : (gInvHom.comp gHom).comp π = π := by
      apply MvPolynomial.algHom_ext; intro j
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hgHom_π]
      simp only [gFun, π, MvPolynomial.aeval_X]
      rw [map_sum]
      have hrel := hallRL j
      rw [map_sub, map_sum] at hrel
      have hsub : (∑ b : Fin B, z (0, j, b) • gInvHom (eb b)) - x j = 0 := by
        convert hrel using 2
        · apply Finset.sum_congr rfl; intro b _
          rw [map_mul, hevZ_ΨQ, ← hgInvHom_π, hE b]
          change z (0, j, b) • gInvHom (eb b) = gInvHom (eb b) * (1 * algebraMap ℂ A (MvPolynomial.aeval z (MvPolynomial.X (0, j, b) : PolyZ)))
          rw [MvPolynomial.aeval_X, one_mul, Algebra.smul_def, mul_comm]
        · simp [evZ]
      have hsum_eq : ∑ b : Fin B, gInvHom (z (0, j, b) • eb b) = ∑ b : Fin B, z (0, j, b) • gInvHom (eb b) := by
        apply Finset.sum_congr rfl; intro b _; rw [map_smul]
      rw [hsum_eq]; exact sub_eq_zero.mp hsub
    exact AlgHom.congr_fun hcomp f
  let g : A ≃ₐ[ℂ] A := AlgEquiv.ofAlgHom gHom gInvHom hleft hright
  have hg_x : ∀ j : Fin r, g (x j) = ∑ b : Fin B, z (0, j, b) • eb b := fun j => by
    rw [show x j = π (MvPolynomial.X j) by simp [π]]
    change gHom (π (MvPolynomial.X j)) = _
    rw [hgHom_π]; simp [gFun]
  have hg_inv_x : ∀ j : Fin r, g⁻¹ (x j) = ∑ b : Fin B, z (1, j, b) • eb b := fun j => by
    rw [show x j = π (MvPolynomial.X j) by simp [π]]
    change gInvHom (π (MvPolynomial.X j)) = _
    rw [hgInvHom_π]; simp [gInvFun]
  have hgH : g ∈ H := by
    change g ∈ (H : Set (A ≃ₐ[ℂ] A))
    rw [hS_cent]
    intro s hs
    apply AlgEquiv.ext; intro a
    obtain ⟨f, rfl⟩ := hπ_surj a
    have hcomp : ((g * s).toAlgHom).comp π = ((s * g).toAlgHom).comp π := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, π, MvPolynomial.aeval_X]
      change g (s (x j)) = s (g (x j))
      have hrel := hallCent s hs j
      rw [map_sub, hevZ_ΨP, ← hgHom_π, hLs s j] at hrel
      have hmap : evZ (Algebra.TensorProduct.map s.toAlgHom (AlgHom.id ℂ PolyZ) (Ψ_P (MvPolynomial.X j))) =
          s (g (x j)) := by
        rw [show Ψ_P (MvPolynomial.X j) = ∑ b : Fin B, eb b ⊗ₜ[ℂ] MvPolynomial.X (0, j, b) by simp [Ψ_P],
          map_sum, map_sum, hg_x j, map_sum]
        apply Finset.sum_congr rfl; intro b _
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_eq_coe,
          AlgHom.coe_coe, evZ, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
          Algebra.ofId_apply, map_smul]
        rw [show (MvPolynomial.aeval z) (MvPolynomial.X (0, j, b) : PolyZ) = z (0, j, b) from MvPolynomial.aeval_X z (0, j, b),
          Algebra.smul_def, mul_comm]
      rw [hmap] at hrel
      exact sub_eq_zero.mp hrel
    exact AlgHom.congr_fun hcomp f
  refine ⟨g, ⟨hgH, fun j => ⟨?_, ?_⟩⟩, hg_x, hg_inv_x⟩
  · rw [hg_x j]; exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (bAd b).2
  · rw [hg_inv_x j]; exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (bAd b).2

private lemma build_Hd_ideal {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (H : Subgroup (A ≃ₐ[ℂ] A)) (S_cent : Set (A ≃ₐ[ℂ] A))
    (hS_cent : (H : Set (A ≃ₐ[ℂ] A)) = {g | ∀ s ∈ S_cent, g * s = s * g})
    {r B : ℕ} (x : Fin r → A) (hπ_surj : Function.Surjective (MvPolynomial.aeval (R := ℂ) x))
    (Ad : Submodule ℂ A) (bAd : Basis (Fin B) ℂ Ad)
    (_hd_uncount : ¬ ({g : A ≃ₐ[ℂ] A | g ∈ H ∧ ∀ j : Fin r, g (x j) ∈ Ad ∧ g⁻¹ (x j) ∈ Ad}).Countable) :
    let eb : Fin B → A := fun b => (bAd b).1
    let Z := Fin 2 × Fin r × Fin B
    let PolyZ := MvPolynomial Z ℂ
    let Ψ_P : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A ⊗[ℂ] PolyZ :=
      MvPolynomial.aeval (fun j => ∑ b : Fin B, eb b ⊗ₜ[ℂ] MvPolynomial.X (0, j, b))
    let Ψ_Q : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A ⊗[ℂ] PolyZ :=
      MvPolynomial.aeval (fun j => ∑ b : Fin B, eb b ⊗ₜ[ℂ] MvPolynomial.X (1, j, b))
    let bA := Basis.ofVectorSpace ℂ A
    let cA : A ⊗[ℂ] PolyZ →ₗ[ℂ] (Basis.ofVectorSpaceIndex ℂ A →₀ PolyZ) :=
      (tensorCoordMap bA).comp (TensorProduct.comm ℂ A PolyZ).toLinearMap
    ∃ J : Ideal PolyZ,
      (∀ z : Z → ℂ, z ∈ MvPolynomial.zeroLocus J ↔
        ∃ g : A ≃ₐ[ℂ] A, (g ∈ H ∧ ∀ j : Fin r, g (x j) ∈ Ad ∧ g⁻¹ (x j) ∈ Ad) ∧
          (∀ j : Fin r, g (x j) = ∑ b : Fin B, z (0, j, b) • eb b) ∧
          (∀ j : Fin r, g⁻¹ (x j) = ∑ b : Fin B, z (1, j, b) • eb b)) ∧
      (∀ f ∈ RingHom.ker (MvPolynomial.aeval (R := ℂ) x).toRingHom, ∀ α, cA (Ψ_P f) α ∈ J) ∧
      (∀ f ∈ RingHom.ker (MvPolynomial.aeval (R := ℂ) x).toRingHom, ∀ α, cA (Ψ_Q f) α ∈ J) := by
  classical
  let π : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A := MvPolynomial.aeval x
  let eb : Fin B → A := fun b => (bAd b).1
  choose E hE using fun b => hπ_surj (eb b)
  choose Ls hLs using fun (s : A ≃ₐ[ℂ] A) (j : Fin r) => hπ_surj (s (x j))
  let Z := Fin 2 × Fin r × Fin B
  let PolyZ := MvPolynomial Z ℂ
  let Ψ_P : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A ⊗[ℂ] PolyZ :=
    MvPolynomial.aeval (fun j => ∑ b : Fin B, eb b ⊗ₜ[ℂ] MvPolynomial.X (0, j, b))
  let Ψ_Q : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A ⊗[ℂ] PolyZ :=
    MvPolynomial.aeval (fun j => ∑ b : Fin B, eb b ⊗ₜ[ℂ] MvPolynomial.X (1, j, b))
  let evZ (z : Z → ℂ) : A ⊗[ℂ] PolyZ →ₐ[ℂ] A :=
    Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp (MvPolynomial.aeval z))
      (fun _ _ => Commute.all _ _)
  have hevZ_ΨP : ∀ (z : Z → ℂ) (f : MvPolynomial (Fin r) ℂ),
      evZ z (Ψ_P f) = MvPolynomial.aeval (fun j => ∑ b : Fin B, z (0, j, b) • eb b) f := by
    intro z f
    have hcomp : (evZ z).comp Ψ_P = MvPolynomial.aeval (fun j => ∑ b : Fin B, z (0, j, b) • eb b) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, Ψ_P, MvPolynomial.aeval_X, map_sum, evZ,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, Algebra.ofId_apply]
      apply Finset.sum_congr rfl; intro b _
      rw [show (MvPolynomial.aeval z) (MvPolynomial.X (0, j, b) : PolyZ) = z (0, j, b) from MvPolynomial.aeval_X z (0, j, b),
        Algebra.smul_def, mul_comm]
    exact AlgHom.congr_fun hcomp f
  have hevZ_ΨQ : ∀ (z : Z → ℂ) (f : MvPolynomial (Fin r) ℂ),
      evZ z (Ψ_Q f) = MvPolynomial.aeval (fun j => ∑ b : Fin B, z (1, j, b) • eb b) f := by
    intro z f
    have hcomp : (evZ z).comp Ψ_Q = MvPolynomial.aeval (fun j => ∑ b : Fin B, z (1, j, b) • eb b) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, Ψ_Q, MvPolynomial.aeval_X, map_sum, evZ,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, Algebra.ofId_apply]
      apply Finset.sum_congr rfl; intro b _
      rw [show (MvPolynomial.aeval z) (MvPolynomial.X (1, j, b) : PolyZ) = z (1, j, b) from MvPolynomial.aeval_X z (1, j, b),
        Algebra.smul_def, mul_comm]
    exact AlgHom.congr_fun hcomp f
  let bA := Basis.ofVectorSpace ℂ A
  let cA : A ⊗[ℂ] PolyZ →ₗ[ℂ] (Basis.ofVectorSpaceIndex ℂ A →₀ PolyZ) :=
    (tensorCoordMap bA).comp (TensorProduct.comm ℂ A PolyZ).toLinearMap
  have hcA_ev : ∀ (z : Z → ℂ) (t : A ⊗[ℂ] PolyZ),
      evZ z t = 0 ↔ ∀ α, MvPolynomial.eval z (cA t α) = 0 := by
    intro z t
    have hrepr : ∀ α, bA.repr (evZ z t) α = MvPolynomial.eval z (cA t α) := by
      intro α
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a q =>
        change bA.repr (a * algebraMap ℂ A (MvPolynomial.aeval z q)) α =
          MvPolynomial.eval z (tensorCoordMap bA (q ⊗ₜ[ℂ] a) α)
        rw [tensorCoordMap_tmul_apply, mul_comm, ← Algebra.smul_def, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq']
        simp only [Algebra.id.map_eq_id, RingHom.id_apply]; ring
      | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
    constructor
    · intro h0 α; rw [← hrepr α, h0, map_zero]; rfl
    · intro hall; apply bA.repr.injective; ext α; rw [hrepr α, hall α, map_zero]; rfl
  let kerRel : Set (A ⊗[ℂ] PolyZ) :=
    {t | (∃ f ∈ RingHom.ker π.toRingHom, t = Ψ_P f) ∨
         (∃ f ∈ RingHom.ker π.toRingHom, t = Ψ_Q f) ∨
         (∃ j : Fin r, t = (∑ b : Fin B, Ψ_P (E b) * ((1 : A) ⊗ₜ[ℂ] MvPolynomial.X (1, j, b))) - x j ⊗ₜ[ℂ] (1 : PolyZ)) ∨
         (∃ j : Fin r, t = (∑ b : Fin B, Ψ_Q (E b) * ((1 : A) ⊗ₜ[ℂ] MvPolynomial.X (0, j, b))) - x j ⊗ₜ[ℂ] (1 : PolyZ)) ∨
         (∃ s ∈ S_cent, ∃ j : Fin r, t = Ψ_P (Ls s j) - Algebra.TensorProduct.map s.toAlgHom (AlgHom.id ℂ PolyZ) (Ψ_P (MvPolynomial.X j)))}
  let Eqs : Set PolyZ := {q | ∃ t ∈ kerRel, ∃ α, q = cA t α}
  let J : Ideal PolyZ := Ideal.span Eqs
  have hzero_iff : ∀ z : Z → ℂ, z ∈ MvPolynomial.zeroLocus J ↔
      ∃ g : A ≃ₐ[ℂ] A, (g ∈ H ∧ ∀ j : Fin r, g (x j) ∈ Ad ∧ g⁻¹ (x j) ∈ Ad) ∧
        (∀ j : Fin r, g (x j) = ∑ b : Fin B, z (0, j, b) • eb b) ∧
        (∀ j : Fin r, g⁻¹ (x j) = ∑ b : Fin B, z (1, j, b) • eb b) := by
    intro z
    have hmemJ : z ∈ MvPolynomial.zeroLocus J ↔ ∀ t ∈ kerRel, evZ z t = 0 := by
      constructor
      · intro hz t ht
        rw [hcA_ev]
        intro α
        exact hz (cA t α) (Ideal.subset_span ⟨t, ht, α, rfl⟩)
      · intro ht q hq
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
        · rintro _ ⟨t, ht', α, rfl⟩; exact (hcA_ev z t).mp (ht t ht') α
        · simp
        · intro q₁ q₂ _ _ h₁ h₂; simp [map_add, h₁, h₂]
        · intro a q _ hq'; simp [smul_eq_mul, map_mul, hq']
    rw [hmemJ]
    constructor
    · intro hall
      exact build_Hd_ideal_mp H S_cent hS_cent x hπ_surj Ad bAd E hE Ls hLs z
        ⟨fun f hf => hall _ (Or.inl ⟨f, hf, rfl⟩),
         fun f hf => hall _ (Or.inr (Or.inl ⟨f, hf, rfl⟩)),
         fun j => hall _ (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))),
         fun j => hall _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))),
         fun s hs j => hall _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, j, rfl⟩))))⟩
    · rintro ⟨g, ⟨hgH, _⟩, hg_x, hg_inv_x⟩ t ht
      have hg_eq : MvPolynomial.aeval (fun j => ∑ b : Fin B, z (0, j, b) • eb b) = g.toAlgHom.comp π := by
        apply MvPolynomial.algHom_ext; intro j; simp [π, hg_x j]
      have hginv_eq : MvPolynomial.aeval (fun j => ∑ b : Fin B, z (1, j, b) • eb b) = g.symm.toAlgHom.comp π := by
        apply MvPolynomial.algHom_ext; intro j
        simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, π, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
        exact (hg_inv_x j).symm
      rcases ht with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨s, hs, j, rfl⟩
      · have hπ0 : π f = 0 := RingHom.mem_ker.mp hf
        rw [hevZ_ΨP, hg_eq, AlgHom.comp_apply, hπ0, map_zero]
      · have hπ0 : π f = 0 := RingHom.mem_ker.mp hf
        rw [hevZ_ΨQ, hginv_eq, AlgHom.comp_apply, hπ0, map_zero]
      · rw [map_sub, map_sum]
        have h1 : ∑ b : Fin B, evZ z (Ψ_P (E b) * (1 : A) ⊗ₜ[ℂ] MvPolynomial.X (1, j, b)) =
            g (g⁻¹ (x j)) := by
          rw [hg_inv_x j, map_sum]
          apply Finset.sum_congr rfl; intro b _
          rw [map_mul, hevZ_ΨP, hg_eq, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
            hE b, map_smul]
          simp only [evZ, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
            Algebra.ofId_apply, one_mul]
          rw [show (MvPolynomial.aeval z) (MvPolynomial.X (1, j, b) : PolyZ) = z (1, j, b) from MvPolynomial.aeval_X z (1, j, b),
            Algebra.smul_def, mul_comm]
        rw [h1]
        have hcancel : g (g⁻¹ (x j)) = x j := g.apply_symm_apply (x j)
        rw [hcancel]; simp [evZ]
      · rw [map_sub, map_sum]
        have h1 : ∑ b : Fin B, evZ z (Ψ_Q (E b) * (1 : A) ⊗ₜ[ℂ] MvPolynomial.X (0, j, b)) =
            g⁻¹ (g (x j)) := by
          rw [hg_x j, map_sum]
          apply Finset.sum_congr rfl; intro b _
          rw [map_mul, hevZ_ΨQ, hginv_eq, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
            hE b, map_smul]
          change g.symm (eb b) * (1 * algebraMap ℂ A (MvPolynomial.aeval z (MvPolynomial.X (0, j, b) : PolyZ))) =
            z (0, j, b) • g.symm (eb b)
          rw [MvPolynomial.aeval_X, one_mul, Algebra.smul_def, mul_comm]
        rw [h1]
        have hcancel : g⁻¹ (g (x j)) = x j := g.symm_apply_apply (x j)
        rw [hcancel]; simp [evZ]
      · rw [map_sub, hevZ_ΨP, hg_eq, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
          hLs s j]
        have hmap : evZ z (Algebra.TensorProduct.map s.toAlgHom (AlgHom.id ℂ PolyZ) (Ψ_P (MvPolynomial.X j))) =
            s (g (x j)) := by
          rw [show Ψ_P (MvPolynomial.X j) = ∑ b : Fin B, eb b ⊗ₜ[ℂ] MvPolynomial.X (0, j, b) by simp [Ψ_P],
            map_sum, map_sum, hg_x j, map_sum]
          apply Finset.sum_congr rfl; intro b _
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_eq_coe,
            AlgHom.coe_coe, evZ, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
            Algebra.ofId_apply, map_smul]
          rw [show (MvPolynomial.aeval z) (MvPolynomial.X (0, j, b) : PolyZ) = z (0, j, b) from MvPolynomial.aeval_X z (0, j, b),
            Algebra.smul_def, mul_comm]
        rw [hmap]
        have hgs : g * s = s * g := by
          have : g ∈ (H : Set (A ≃ₐ[ℂ] A)) := hgH
          rw [hS_cent] at this; exact this s hs
        have hgs_x : g (s (x j)) = s (g (x j)) := by
          simpa using congr_arg (fun f : A ≃ₐ[ℂ] A => f (x j)) hgs
        rw [hgs_x, sub_self]
  refine ⟨J, hzero_iff, ?_, ?_⟩
  · intro f hf α; exact Ideal.subset_span ⟨Ψ_P f, Or.inl ⟨f, hf, rfl⟩, α, rfl⟩
  · intro f hf α; exact Ideal.subset_span ⟨Ψ_Q f, Or.inr (Or.inl ⟨f, hf, rfl⟩), α, rfl⟩

private lemma zeroLocus_uncountable_of_zero_iff {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (H : Subgroup (A ≃ₐ[ℂ] A))
    {r B : ℕ} (x : Fin r → A) (hπ_surj : Function.Surjective (MvPolynomial.aeval (R := ℂ) x))
    (Ad : Submodule ℂ A) (bAd : Basis (Fin B) ℂ Ad)
    (hd_uncount : ¬ ({g : A ≃ₐ[ℂ] A | g ∈ H ∧ ∀ j : Fin r, g (x j) ∈ Ad ∧ g⁻¹ (x j) ∈ Ad}).Countable)
    (J : Ideal (MvPolynomial (Fin 2 × Fin r × Fin B) ℂ))
    (hzero_iff : ∀ z : (Fin 2 × Fin r × Fin B) → ℂ, z ∈ MvPolynomial.zeroLocus J ↔
      ∃ g : A ≃ₐ[ℂ] A, (g ∈ H ∧ ∀ j : Fin r, g (x j) ∈ Ad ∧ g⁻¹ (x j) ∈ Ad) ∧
        (∀ j : Fin r, g (x j) = ∑ b : Fin B, z (0, j, b) • (bAd b).1) ∧
        (∀ j : Fin r, g⁻¹ (x j) = ∑ b : Fin B, z (1, j, b) • (bAd b).1)) :
    ¬ (MvPolynomial.zeroLocus J).Countable := by
  classical
  let π : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A := MvPolynomial.aeval x
  let Hd : Set (A ≃ₐ[ℂ] A) := {g | g ∈ H ∧ ∀ j : Fin r, g (x j) ∈ Ad ∧ g⁻¹ (x j) ∈ Ad}
  let eb : Fin B → A := fun b => (bAd b).1
  let Z := Fin 2 × Fin r × Fin B
  intro hcnt
  apply hd_uncount
  let toZ : Hd → Z → ℂ := fun g idx =>
    match idx with
    | (0, j, b) => bAd.repr ⟨g.1 (x j), (g.2.2 j).1⟩ b
    | (1, j, b) => bAd.repr ⟨g.1⁻¹ (x j), (g.2.2 j).2⟩ b
  have htoZ_mem : ∀ g : Hd, toZ g ∈ MvPolynomial.zeroLocus J := by
    intro g
    rw [hzero_iff]
    refine ⟨g.1, g.2, ?_, ?_⟩
    · intro j
      have h := congr_arg Subtype.val (bAd.sum_repr ⟨g.1 (x j), (g.2.2 j).1⟩)
      simpa [toZ, eb] using h.symm
    · intro j
      have h := congr_arg Subtype.val (bAd.sum_repr ⟨g.1⁻¹ (x j), (g.2.2 j).2⟩)
      simpa [toZ, eb] using h.symm
  have htoZ_inj : Function.Injective toZ := by
    intro g₁ g₂ heq
    apply Subtype.ext; apply AlgEquiv.ext; intro a
    obtain ⟨f, rfl⟩ := hπ_surj a
    have hcomp : g₁.1.toAlgHom.comp π = g₂.1.toAlgHom.comp π := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, π, MvPolynomial.aeval_X, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
      have h1 := congr_arg Subtype.val (bAd.sum_repr ⟨g₁.1 (x j), (g₁.2.2 j).1⟩)
      have h2 := congr_arg Subtype.val (bAd.sum_repr ⟨g₂.1 (x j), (g₂.2.2 j).1⟩)
      change (⟨g₁.1 (x j), (g₁.2.2 j).1⟩ : Ad).1 = (⟨g₂.1 (x j), (g₂.2.2 j).1⟩ : Ad).1
      rw [← h1, ← h2]
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul]
      apply Finset.sum_congr rfl; intro b _
      have hcb : toZ g₁ (0, j, b) = toZ g₂ (0, j, b) := congr_fun heq (0, j, b)
      exact congr_arg (· • (bAd b : A)) hcb
    exact AlgHom.congr_fun hcomp f
  haveI : Countable (MvPolynomial.zeroLocus J) := Set.countable_coe_iff.mpr hcnt
  have hmap_inj : Function.Injective (fun g : Hd => (⟨toZ g, htoZ_mem g⟩ : MvPolynomial.zeroLocus J)) :=
    fun g₁ g₂ h => htoZ_inj (congr_arg Subtype.val h)
  haveI : Countable Hd := Function.Injective.countable hmap_inj
  exact Set.countable_coe_iff.mp inferInstance

/-- Descend one coordinate half (`side : Fin 2`) of `Ψ` through `π` to `Φ₀ : A →ₐ[ℂ] A ⊗[ℂ] R`. -/
private lemma descend_poly_family_map {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    {r B : ℕ} (x : Fin r → A) (hπ_surj : Function.Surjective (MvPolynomial.aeval x : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A))
    (Ad : Submodule ℂ A) (bAd : Basis (Fin B) ℂ Ad)
    (P : Ideal (MvPolynomial (Fin 2 × Fin r × Fin B) ℂ)) (side : Fin 2)
    (hP_ker : ∀ f ∈ RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A).toRingHom,
      ∀ α : Basis.ofVectorSpaceIndex ℂ A,
        ((tensorCoordMap (Basis.ofVectorSpace ℂ A)).comp
          (TensorProduct.comm ℂ A (MvPolynomial (Fin 2 × Fin r × Fin B) ℂ)).toLinearMap)
          (MvPolynomial.aeval (fun j => ∑ b : Fin B, (bAd b : A) ⊗ₜ[ℂ] MvPolynomial.X (side, j, b)) f) α ∈ P)
    (ψ : ((MvPolynomial (Fin 2 × Fin r × Fin B) ℂ ⧸ P) →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A))
    (hψ_x : ∀ p (j : Fin r), ψ p (x j) = ∑ b : Fin B, p (Ideal.Quotient.mk P (MvPolynomial.X (side, j, b))) • (bAd b : A)) :
    ∃ Φ₀ : A →ₐ[ℂ] A ⊗[ℂ] (MvPolynomial (Fin 2 × Fin r × Fin B) ℂ ⧸ P),
      ∀ (p : (MvPolynomial (Fin 2 × Fin r × Fin B) ℂ ⧸ P) →ₐ[ℂ] ℂ) (a : A),
        Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _) (Φ₀ a) = ψ p a := by
  classical
  let π : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A := MvPolynomial.aeval x
  let eb : Fin B → A := fun b => (bAd b).1
  let Z := Fin 2 × Fin r × Fin B
  let PolyZ := MvPolynomial Z ℂ
  let R := PolyZ ⧸ P
  let toPoint (p : R →ₐ[ℂ] ℂ) : Z → ℂ := fun idx => p (Ideal.Quotient.mk P (MvPolynomial.X idx))
  have hp_comp : ∀ p : R →ₐ[ℂ] ℂ, p.comp (Ideal.Quotient.mkₐ ℂ P) = MvPolynomial.aeval (toPoint p) := by
    intro p; apply MvPolynomial.algHom_ext; intro idx
    change p (Ideal.Quotient.mk P (MvPolynomial.X idx)) = MvPolynomial.aeval (toPoint p) (MvPolynomial.X idx)
    rw [MvPolynomial.aeval_X]
  let Ψ : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A ⊗[ℂ] PolyZ :=
    MvPolynomial.aeval (fun j => ∑ b : Fin B, eb b ⊗ₜ[ℂ] MvPolynomial.X (side, j, b))
  let evZ (z : Z → ℂ) : A ⊗[ℂ] PolyZ →ₐ[ℂ] A :=
    Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp (MvPolynomial.aeval z))
      (fun _ _ => Commute.all _ _)
  have hevZ_Ψ : ∀ (z : Z → ℂ) (f : MvPolynomial (Fin r) ℂ),
      evZ z (Ψ f) = MvPolynomial.aeval (fun j => ∑ b : Fin B, z (side, j, b) • eb b) f := by
    intro z f
    have hcomp : (evZ z).comp Ψ = MvPolynomial.aeval (fun j => ∑ b : Fin B, z (side, j, b) • eb b) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, Ψ, MvPolynomial.aeval_X, map_sum, evZ,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, Algebra.ofId_apply]
      apply Finset.sum_congr rfl; intro b _
      rw [show (MvPolynomial.aeval z) (MvPolynomial.X (side, j, b) : PolyZ) = z (side, j, b) from MvPolynomial.aeval_X z (side, j, b),
        Algebra.smul_def, mul_comm]
    exact AlgHom.congr_fun hcomp f
  let bA := Basis.ofVectorSpace ℂ A
  let cA : A ⊗[ℂ] PolyZ →ₗ[ℂ] (Basis.ofVectorSpaceIndex ℂ A →₀ PolyZ) :=
    (tensorCoordMap bA).comp (TensorProduct.comm ℂ A PolyZ).toLinearMap
  let projR : A ⊗[ℂ] PolyZ →ₐ[ℂ] A ⊗[ℂ] R :=
    Algebra.TensorProduct.map (AlgHom.id ℂ A) (Ideal.Quotient.mkₐ ℂ P)
  let cAR : A ⊗[ℂ] R →ₗ[ℂ] (Basis.ofVectorSpaceIndex ℂ A →₀ R) :=
    (tensorCoordMap bA).comp (TensorProduct.comm ℂ A R).toLinearMap
  have hcAR_proj : ∀ (t : A ⊗[ℂ] PolyZ) (α), cAR (projR t) α = Ideal.Quotient.mk P (cA t α) := by
    intro t α
    have hlin : ((Finsupp.lapply α).comp (cAR.comp projR.toLinearMap)) =
        (Ideal.Quotient.mkₐ ℂ P).toLinearMap.comp ((Finsupp.lapply α).comp cA) := by
      apply TensorProduct.ext'; intro a q
      change tensorCoordMap bA ((Ideal.Quotient.mkₐ ℂ P q) ⊗ₜ[ℂ] a) α =
        Ideal.Quotient.mkₐ ℂ P (tensorCoordMap bA (q ⊗ₜ[ℂ] a) α)
      rw [tensorCoordMap_tmul_apply, tensorCoordMap_tmul_apply, map_smul]
    exact LinearMap.congr_fun hlin t
  have hker_proj : ∀ f ∈ RingHom.ker π.toRingHom, projR (Ψ f) = 0 := by
    intro f hf
    apply (TensorProduct.comm ℂ A R).injective
    apply tensorCoordMap_injective bA
    ext α
    change cAR (projR (Ψ f)) α = 0
    rw [hcAR_proj]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hP_ker f hf α)
  let eQ := Ideal.quotientKerAlgEquivOfSurjective hπ_surj
  let Φ₀ : A →ₐ[ℂ] A ⊗[ℂ] R :=
    (Ideal.Quotient.liftₐ (RingHom.ker π.toRingHom) (projR.comp Ψ) hker_proj).comp eQ.symm.toAlgHom
  have hΦ₀_π : ∀ f, Φ₀ (π f) = projR (Ψ f) := fun f => by
    have h1 : eQ.symm (π f) = Ideal.Quotient.mk (RingHom.ker π.toRingHom) f := by
      apply eQ.injective; rw [eQ.apply_symm_apply]; rfl
    show Ideal.Quotient.liftₐ _ (projR.comp Ψ) hker_proj (eQ.symm (π f)) = _
    rw [h1]; rfl
  have hev_proj : ∀ (p : R →ₐ[ℂ] ℂ) (t : A ⊗[ℂ] PolyZ),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (projR t) = evZ (toPoint p) t := by
    intro p t
    have hcomp : (Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _)).comp projR = evZ (toPoint p) := by
      apply Algebra.TensorProduct.ext'; intro a q
      simp only [AlgHom.comp_apply, projR, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Ideal.Quotient.mkₐ_eq_mk, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, evZ]
      congr 2; exact AlgHom.congr_fun (hp_comp p) q
    exact AlgHom.congr_fun hcomp t
  refine ⟨Φ₀, fun p a => ?_⟩
  obtain ⟨f, rfl⟩ := hπ_surj a
  have hcomp : MvPolynomial.aeval (fun j => ∑ b : Fin B, toPoint p (side, j, b) • eb b) = (ψ p).toAlgHom.comp π := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, MvPolynomial.aeval_X,
      π, hψ_x p j, toPoint, eb]; rfl
  calc Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _) (Φ₀ (π f))
      = Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _) (projR (Ψ f)) := congr_arg _ (hΦ₀_π f)
    _ = evZ (toPoint p) (Ψ f) := hev_proj p (Ψ f)
    _ = MvPolynomial.aeval (fun j => ∑ b : Fin B, toPoint p (side, j, b) • eb b) f := hevZ_Ψ (toPoint p) f
    _ = ψ p (π f) := AlgHom.congr_fun hcomp f

/-- Second half of `exists_irred_family_from_prime`: descend `Ψ_P, Ψ_Q` to `Φ, Φ_inv : A →ₐ[ℂ] A ⊗[ℂ] R`. -/
private lemma build_family_maps_from_prime {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (H : Subgroup (A ≃ₐ[ℂ] A))
    {r B : ℕ} (x : Fin r → A) (hπ_surj : Function.Surjective (MvPolynomial.aeval x : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A))
    (Ad : Submodule ℂ A) (bAd : Basis (Fin B) ℂ Ad)
    (P : Ideal (MvPolynomial (Fin 2 × Fin r × Fin B) ℂ)) [P.IsPrime]
    [Algebra.FiniteType ℂ (MvPolynomial (Fin 2 × Fin r × Fin B) ℂ ⧸ P)]
    [Infinite ((MvPolynomial (Fin 2 × Fin r × Fin B) ℂ ⧸ P) →ₐ[ℂ] ℂ)]
    (hP_kerP : ∀ f ∈ RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A).toRingHom,
      ∀ α : Basis.ofVectorSpaceIndex ℂ A,
        ((tensorCoordMap (Basis.ofVectorSpace ℂ A)).comp
          (TensorProduct.comm ℂ A (MvPolynomial (Fin 2 × Fin r × Fin B) ℂ)).toLinearMap)
          (MvPolynomial.aeval (fun j => ∑ b : Fin B, (bAd b : A) ⊗ₜ[ℂ] MvPolynomial.X (0, j, b)) f) α ∈ P)
    (hP_kerQ : ∀ f ∈ RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A).toRingHom,
      ∀ α : Basis.ofVectorSpaceIndex ℂ A,
        ((tensorCoordMap (Basis.ofVectorSpace ℂ A)).comp
          (TensorProduct.comm ℂ A (MvPolynomial (Fin 2 × Fin r × Fin B) ℂ)).toLinearMap)
          (MvPolynomial.aeval (fun j => ∑ b : Fin B, (bAd b : A) ⊗ₜ[ℂ] MvPolynomial.X (1, j, b)) f) α ∈ P)
    (ψ : ((MvPolynomial (Fin 2 × Fin r × Fin B) ℂ ⧸ P) →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A))
    (hψ_H : ∀ p, ψ p ∈ H)
    (hψ_x : ∀ p (j : Fin r), ψ p (x j) = ∑ b : Fin B, p (Ideal.Quotient.mk P (MvPolynomial.X (0, j, b))) • (bAd b : A))
    (hψ_inv_x : ∀ p (j : Fin r), (ψ p)⁻¹ (x j) = ∑ b : Fin B, p (Ideal.Quotient.mk P (MvPolynomial.X (1, j, b))) • (bAd b : A))
    (hψ_inj : Function.Injective ψ) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (_ : Algebra.FiniteType ℂ R)
      (p₀ : R →ₐ[ℂ] ℂ) (Φ Φ_inv : A →ₐ[ℂ] A ⊗[ℂ] R) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A)),
      (∀ p, φ p ∈ H) ∧
      φ p₀ = 1 ∧
      Function.Injective φ ∧
      Infinite (R →ₐ[ℂ] ℂ) ∧
      (∀ (p : R →ₐ[ℂ] ℂ) (a : A),
        Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _) (Φ a) = φ p a) ∧
      (∀ (p : R →ₐ[ℂ] ℂ) (a : A),
        Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _) (Φ_inv a) = (φ p)⁻¹ a) := by
  classical
  let R := MvPolynomial (Fin 2 × Fin r × Fin B) ℂ ⧸ P
  obtain ⟨Φ₀, hΦ₀_spec⟩ := descend_poly_family_map x hπ_surj Ad bAd P 0 hP_kerP ψ hψ_x
  obtain ⟨Φ₀_inv, hΦ₀_inv_spec⟩ := descend_poly_family_map x hπ_surj Ad bAd P 1 hP_kerQ (fun p => (ψ p)⁻¹) hψ_inv_x
  obtain ⟨p₀⟩ := ‹Infinite (R →ₐ[ℂ] ℂ)›.nonempty
  let g₀ := ψ p₀
  let φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A) := fun p => g₀⁻¹ * ψ p
  let Φ : A →ₐ[ℂ] A ⊗[ℂ] R :=
    (Algebra.TensorProduct.map g₀.symm.toAlgHom (AlgHom.id ℂ R)).comp Φ₀
  let Φ_inv : A →ₐ[ℂ] A ⊗[ℂ] R :=
    Φ₀_inv.comp g₀.toAlgHom
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, p₀, Φ, Φ_inv, φ,
    ?_, ?_, ?_, inferInstance, ?_, ?_⟩
  · intro p; exact H.mul_mem (H.inv_mem (hψ_H p₀)) (hψ_H p)
  · exact inv_mul_cancel g₀
  · intro p₁ p₂ h
    exact hψ_inj (mul_left_cancel h)
  · intro p a
    have hmap : ∀ t : A ⊗[ℂ] R,
        Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _) (Algebra.TensorProduct.map g₀.symm.toAlgHom (AlgHom.id ℂ R) t) =
        g₀.symm (Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _) t) := by
      intro t
      have hcomp : (Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _)).comp (Algebra.TensorProduct.map g₀.symm.toAlgHom (AlgHom.id ℂ R)) =
          g₀.symm.toAlgHom.comp (Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
            (fun _ _ => Commute.all _ _)) := by
        apply Algebra.TensorProduct.ext'; intro a' r'
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
          AlgHom.id_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, Algebra.ofId_apply, map_mul,
          g₀.symm.commutes]
      exact AlgHom.congr_fun hcomp t
    change Algebra.TensorProduct.lift _ _ _ (Algebra.TensorProduct.map g₀.symm.toAlgHom (AlgHom.id ℂ R) (Φ₀ a)) = _
    rw [hmap, hΦ₀_spec]; rfl
  · intro p a
    change Algebra.TensorProduct.lift _ _ _ (Φ₀_inv (g₀ a)) = _
    rw [hΦ₀_inv_spec]; simp [φ, mul_inv_rev]

/-- Helper for `exists_irred_family_in_centralizer`: given a prime `P` with uncountable zero locus
and `J ≤ P`, build the quotient domain `R = PolyZ ⧸ P` and algebraic family `(p₀, Φ, Φ_inv, φ)`. -/
private lemma exists_irred_family_from_prime {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (H : Subgroup (A ≃ₐ[ℂ] A))
    {r B : ℕ} (x : Fin r → A) (hπ_surj : Function.Surjective (MvPolynomial.aeval x : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A))
    (Ad : Submodule ℂ A) (bAd : Basis (Fin B) ℂ Ad)
    (P : Ideal (MvPolynomial (Fin 2 × Fin r × Fin B) ℂ)) [P.IsPrime]
    (hP_uncount : ¬ (MvPolynomial.zeroLocus P).Countable)
    (hzero_P : ∀ z ∈ MvPolynomial.zeroLocus P,
      ∃ g : A ≃ₐ[ℂ] A, (g ∈ H ∧ ∀ j : Fin r, g (x j) ∈ Ad ∧ g⁻¹ (x j) ∈ Ad) ∧
        (∀ j : Fin r, g (x j) = ∑ b : Fin B, z (0, j, b) • (bAd b : A)) ∧
        (∀ j : Fin r, g⁻¹ (x j) = ∑ b : Fin B, z (1, j, b) • (bAd b : A)))
    (hP_kerP : ∀ f ∈ RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A).toRingHom,
      ∀ α : Basis.ofVectorSpaceIndex ℂ A,
        ((tensorCoordMap (Basis.ofVectorSpace ℂ A)).comp
          (TensorProduct.comm ℂ A (MvPolynomial (Fin 2 × Fin r × Fin B) ℂ)).toLinearMap)
          (MvPolynomial.aeval (fun j => ∑ b : Fin B, (bAd b : A) ⊗ₜ[ℂ] MvPolynomial.X (0, j, b)) f) α ∈ P)
    (hP_kerQ : ∀ f ∈ RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A).toRingHom,
      ∀ α : Basis.ofVectorSpaceIndex ℂ A,
        ((tensorCoordMap (Basis.ofVectorSpace ℂ A)).comp
          (TensorProduct.comm ℂ A (MvPolynomial (Fin 2 × Fin r × Fin B) ℂ)).toLinearMap)
          (MvPolynomial.aeval (fun j => ∑ b : Fin B, (bAd b : A) ⊗ₜ[ℂ] MvPolynomial.X (1, j, b)) f) α ∈ P) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (_ : Algebra.FiniteType ℂ R)
      (p₀ : R →ₐ[ℂ] ℂ) (Φ Φ_inv : A →ₐ[ℂ] A ⊗[ℂ] R) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A)),
      (∀ p, φ p ∈ H) ∧
      φ p₀ = 1 ∧
      Function.Injective φ ∧
      Infinite (R →ₐ[ℂ] ℂ) ∧
      (∀ (p : R →ₐ[ℂ] ℂ) (a : A),
        Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _) (Φ a) = φ p a) ∧
      (∀ (p : R →ₐ[ℂ] ℂ) (a : A),
        Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _) (Φ_inv a) = (φ p)⁻¹ a) := by
  classical
  let eb : Fin B → A := fun b => (bAd b).1
  let Z := Fin 2 × Fin r × Fin B
  let PolyZ := MvPolynomial Z ℂ
  let Hd : Set (A ≃ₐ[ℂ] A) := {g | g ∈ H ∧ ∀ j : Fin r, g (x j) ∈ Ad ∧ g⁻¹ (x j) ∈ Ad}
  let R := PolyZ ⧸ P
  haveI : IsDomain R := Ideal.Quotient.isDomain P
  haveI : Algebra.FiniteType ℂ PolyZ :=
    ⟨⟨Finset.univ.image (fun idx : Z => (MvPolynomial.X idx : PolyZ)), by
      rw [eq_top_iff]; rintro q -
      induction q using MvPolynomial.induction_on with
      | h_C c => exact Subalgebra.algebraMap_mem _ c
      | h_add p₁ p₂ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
      | h_X p idx hp =>
        exact Subalgebra.mul_mem _ hp
          (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ idx))))⟩⟩
  haveI : Algebra.FiniteType ℂ R :=
    Algebra.FiniteType.of_surjective inferInstance (Ideal.Quotient.mkₐ ℂ P) Ideal.Quotient.mk_surjective
  let toPoint (p : R →ₐ[ℂ] ℂ) : Z → ℂ := fun idx => p (Ideal.Quotient.mk P (MvPolynomial.X idx))
  have hp_comp : ∀ p : R →ₐ[ℂ] ℂ, p.comp (Ideal.Quotient.mkₐ ℂ P) = MvPolynomial.aeval (toPoint p) := by
    intro p; apply MvPolynomial.algHom_ext; intro idx
    change p (Ideal.Quotient.mk P (MvPolynomial.X idx)) = MvPolynomial.aeval (toPoint p) (MvPolynomial.X idx)
    rw [MvPolynomial.aeval_X]
  have htoPoint_mem : ∀ p : R →ₐ[ℂ] ℂ, toPoint p ∈ MvPolynomial.zeroLocus P := by
    intro p q hq
    have h1 : p (Ideal.Quotient.mk P q) = MvPolynomial.eval (toPoint p) q := by
      have h2 : MvPolynomial.aeval (toPoint p) q = MvPolynomial.eval (toPoint p) q := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq']; simp
      exact (AlgHom.congr_fun (hp_comp p) q).trans h2
    rw [← h1, (Ideal.Quotient.eq_zero_iff_mem).mpr hq, map_zero]
  have htoPoint_bij : Function.Bijective (fun p : R →ₐ[ℂ] ℂ => (⟨toPoint p, htoPoint_mem p⟩ : MvPolynomial.zeroLocus P)) := by
    refine ⟨?_, ?_⟩
    · intro p₁ p₂ heq
      apply AlgHom.ext; intro r'
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r'
      have h1 : p₁.comp (Ideal.Quotient.mkₐ ℂ P) = p₂.comp (Ideal.Quotient.mkₐ ℂ P) := by
        apply MvPolynomial.algHom_ext; intro idx
        exact congr_fun (congr_arg Subtype.val heq) idx
      exact AlgHom.congr_fun h1 q
    · rintro ⟨z, hz⟩
      have hkill : ∀ q ∈ P, MvPolynomial.aeval z q = 0 := fun q hq => by
        have := hz q hq
        simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using this
      refine ⟨Ideal.Quotient.liftₐ P (MvPolynomial.aeval z) hkill, Subtype.ext ?_⟩
      ext idx
      change MvPolynomial.aeval z (MvPolynomial.X idx) = z idx
      exact MvPolynomial.aeval_X z idx
  have hR_uncount : ¬ (Set.univ : Set (R →ₐ[ℂ] ℂ)).Countable := by
    intro hcnt
    apply hP_uncount
    have heq : MvPolynomial.zeroLocus P = Set.range toPoint := by
      ext z; constructor
      · intro hz
        obtain ⟨p, hp⟩ := htoPoint_bij.2 ⟨z, hz⟩
        exact ⟨p, congr_arg Subtype.val hp⟩
      · rintro ⟨p, rfl⟩; exact htoPoint_mem p
    rw [heq]
    haveI : Countable (R →ₐ[ℂ] ℂ) := Set.countable_univ_iff.mp hcnt
    exact Set.countable_range toPoint
  haveI hR_inf : Infinite (R →ₐ[ℂ] ℂ) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hR_uncount (Set.to_countable _)
  have hψ_ex : ∀ p : R →ₐ[ℂ] ℂ, ∃ g : A ≃ₐ[ℂ] A, g ∈ Hd ∧
      (∀ j : Fin r, g (x j) = ∑ b : Fin B, toPoint p (0, j, b) • eb b) ∧
      (∀ j : Fin r, g⁻¹ (x j) = ∑ b : Fin B, toPoint p (1, j, b) • eb b) :=
    fun p => hzero_P (toPoint p) (htoPoint_mem p)
  choose ψ hψ_Hd hψ_x hψ_inv_x using hψ_ex
  have hψ_inj : Function.Injective ψ := by
    have hsum_repr : ∀ (f : Fin B → ℂ) (b : Fin B),
        bAd.repr ⟨∑ b' : Fin B, f b' • eb b', Submodule.sum_mem _ fun b' _ => Submodule.smul_mem _ _ (bAd b').2⟩ b = f b := by
      intro f b
      have hv : (⟨∑ b' : Fin B, f b' • eb b', Submodule.sum_mem _ fun b' _ => Submodule.smul_mem _ _ (bAd b').2⟩ : Ad) =
          ∑ b' : Fin B, f b' • bAd b' := by
        apply Subtype.ext; simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul]; rfl
      rw [hv, map_sum]
      simp only [map_smul, Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ b)).elim
    intro p₁ p₂ heq
    apply htoPoint_bij.1; apply Subtype.ext; ext idx
    rcases idx with ⟨k, j, b⟩
    fin_cases k
    · have h1 := hψ_x p₁ j; have h2 := hψ_x p₂ j; rw [heq] at h1
      have heq' : (⟨∑ b' : Fin B, toPoint p₁ (0, j, b') • eb b', Submodule.sum_mem _ fun b' _ => Submodule.smul_mem _ _ (bAd b').2⟩ : Ad) =
          ⟨∑ b' : Fin B, toPoint p₂ (0, j, b') • eb b', Submodule.sum_mem _ fun b' _ => Submodule.smul_mem _ _ (bAd b').2⟩ :=
        Subtype.ext (h1.symm.trans h2)
      have hcoord : bAd.repr ⟨∑ b' : Fin B, toPoint p₁ (0, j, b') • eb b', Submodule.sum_mem _ fun b' _ => Submodule.smul_mem _ _ (bAd b').2⟩ b =
          bAd.repr ⟨∑ b' : Fin B, toPoint p₂ (0, j, b') • eb b', Submodule.sum_mem _ fun b' _ => Submodule.smul_mem _ _ (bAd b').2⟩ b :=
        congr_arg (fun v => bAd.repr v b) heq'
      rw [hsum_repr (fun b' => toPoint p₁ (0, j, b')) b, hsum_repr (fun b' => toPoint p₂ (0, j, b')) b] at hcoord
      exact hcoord
    · have h1 := hψ_inv_x p₁ j; have h2 := hψ_inv_x p₂ j; rw [heq] at h1
      have heq' : (⟨∑ b' : Fin B, toPoint p₁ (1, j, b') • eb b', Submodule.sum_mem _ fun b' _ => Submodule.smul_mem _ _ (bAd b').2⟩ : Ad) =
          ⟨∑ b' : Fin B, toPoint p₂ (1, j, b') • eb b', Submodule.sum_mem _ fun b' _ => Submodule.smul_mem _ _ (bAd b').2⟩ :=
        Subtype.ext (h1.symm.trans h2)
      have hcoord : bAd.repr ⟨∑ b' : Fin B, toPoint p₁ (1, j, b') • eb b', Submodule.sum_mem _ fun b' _ => Submodule.smul_mem _ _ (bAd b').2⟩ b =
          bAd.repr ⟨∑ b' : Fin B, toPoint p₂ (1, j, b') • eb b', Submodule.sum_mem _ fun b' _ => Submodule.smul_mem _ _ (bAd b').2⟩ b :=
        congr_arg (fun v => bAd.repr v b) heq'
      rw [hsum_repr (fun b' => toPoint p₁ (1, j, b')) b, hsum_repr (fun b' => toPoint p₂ (1, j, b')) b] at hcoord
      exact hcoord
  exact build_family_maps_from_prime H x hπ_surj Ad bAd P hP_kerP hP_kerQ ψ
    (fun p => (hψ_Hd p).1) hψ_x hψ_inv_x hψ_inj

/-- Extract a finitely generated `ℂ`-domain `R` with base point `p₀ : R →ₐ[ℂ] ℂ`,
algebraic family maps `Φ, Φ_inv : A →ₐ[ℂ] A ⊗[ℂ] R`, and an injective specialization
`φ : (R →ₐ[ℂ] ℂ) → H` with `φ p₀ = 1` and `(R →ₐ[ℂ] ℂ)` infinite. -/
theorem exists_irred_family_in_centralizer {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A]
    (H : Subgroup (A ≃ₐ[ℂ] A))
    (hH_cent : ∃ S : Set (A ≃ₐ[ℂ] A), (H : Set (A ≃ₐ[ℂ] A)) = {g | ∀ s ∈ S, g * s = s * g})
    (hH_uncount : ¬ (H : Set (A ≃ₐ[ℂ] A)).Countable) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (_ : Algebra.FiniteType ℂ R)
      (p₀ : R →ₐ[ℂ] ℂ) (Φ Φ_inv : A →ₐ[ℂ] A ⊗[ℂ] R) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A)),
      (∀ p, φ p ∈ H) ∧
      φ p₀ = 1 ∧
      Function.Injective φ ∧
      Infinite (R →ₐ[ℂ] ℂ) ∧
      (∀ (p : R →ₐ[ℂ] ℂ) (a : A),
        Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _) (Φ a) = φ p a) ∧
      (∀ (p : R →ₐ[ℂ] ℂ) (a : A),
        Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _) (Φ_inv a) = (φ p)⁻¹ a) := by
  classical
  obtain ⟨S_cent, hS_cent⟩ := hH_cent
  obtain ⟨sGen, hsGen⟩ := ‹Algebra.FiniteType ℂ A›.out
  let r := sGen.card
  let eGen : Fin r ≃ sGen := (Fintype.equivFinOfCardEq (Fintype.card_coe sGen)).symm
  let x : Fin r → A := fun j => (eGen j : A)
  let π : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A := MvPolynomial.aeval x
  have hπ_surj : Function.Surjective π := by
    intro a
    have ha : a ∈ Algebra.adjoin ℂ (sGen : Set A) := by rw [hsGen]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro y hy; exact ⟨MvPolynomial.X (eGen.symm ⟨y, hy⟩), by simp [π, x]⟩
    · intro c; exact ⟨MvPolynomial.C c, by simp [π]⟩
    · intro a₁ a₂ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩; exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]⟩
    · intro a₁ a₂ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩; exact ⟨p₁ * p₂, by rw [map_mul, hp₁, hp₂]⟩
  obtain ⟨d, hd_uncount⟩ := exists_filtration_bound_uncountable H hH_uncount x hπ_surj
  let Ad : Submodule ℂ A :=
    Submodule.span ℂ (Set.range (fun e : Fin r → Fin (d + 1) => ∏ k : Fin r, x k ^ (e k).val))
  haveI : FiniteDimensional ℂ Ad := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let B := Module.finrank ℂ Ad
  let bAd : Basis (Fin B) ℂ Ad := Module.finBasis ℂ Ad
  let Z := Fin 2 × Fin r × Fin B
  let PolyZ := MvPolynomial Z ℂ
  obtain ⟨J, hzero_iff, hJ_kerP, hJ_kerQ⟩ :=
    build_Hd_ideal H S_cent hS_cent x hπ_surj Ad bAd hd_uncount
  have hzeroJ_uncount : ¬ (MvPolynomial.zeroLocus J).Countable :=
    zeroLocus_uncountable_of_zero_iff H x hπ_surj Ad bAd hd_uncount J hzero_iff
  have hmin_fin : J.minimalPrimes.Finite := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact (minimalPrimes.finite_of_isNoetherianRing (R := PolyZ ⧸ J)).image _
  have hcov : MvPolynomial.zeroLocus J = ⋃ P ∈ J.minimalPrimes, MvPolynomial.zeroLocus P := by
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · intro hz
      let Mz : Ideal PolyZ := RingHom.ker (MvPolynomial.aeval z).toRingHom
      have hMz_prime : Mz.IsPrime := by
        rw [Ideal.isPrime_iff]
        refine ⟨?_, fun {a b} hab => by
          simp only [Mz, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul] at hab ⊢
          exact mul_eq_zero.mp hab⟩
        intro htop
        have h1 : (1 : PolyZ) ∈ Mz := htop.symm ▸ Submodule.mem_top
        have : (1 : ℂ) = 0 := by simp [Mz, RingHom.mem_ker] at h1
        exact one_ne_zero this
      have hJle : J ≤ Mz := fun q hq => by
        show MvPolynomial.aeval z q = 0
        have := hz q hq
        simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using this
      obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le hJle
      refine ⟨P, hPmin, fun q hq => ?_⟩
      have := hPle hq
      simpa [Mz, RingHom.mem_ker, MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using this
    · rintro ⟨P, hPmin, hzP⟩ q hq
      exact hzP q (hPmin.1.2 hq)
  have hex_P : ∃ P ∈ J.minimalPrimes, ¬ (MvPolynomial.zeroLocus P).Countable := by
    by_contra hall; push_neg at hall
    apply hzeroJ_uncount; rw [hcov]
    exact hmin_fin.countable.biUnion hall
  obtain ⟨P, hPmin, hP_uncount⟩ := hex_P
  haveI hP_prime : P.IsPrime := hPmin.1.1
  have hJ_le_P : J ≤ P := hPmin.1.2
  exact exists_irred_family_from_prime H x hπ_surj Ad bAd P hP_uncount
    (fun z hz => (hzero_iff z).mp (fun q hq => hz q (hJ_le_P hq)))
    (fun f hf α => hJ_le_P (hJ_kerP f hf α))
    (fun f hf α => hJ_le_P (hJ_kerQ f hf α))

/-! ## Section 2: Fixed Field, Algebraic Closure Extension, and Generic Orbit Stabilization -/

/-- Lift an algebra automorphism of `A` to `FractionRing A`. -/
noncomputable def liftToFrac {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (g : A ≃ₐ[ℂ] A) : FractionRing A ≃ₐ[ℂ] FractionRing A := by
  let ι : A →ₐ[ℂ] FractionRing A := IsScalarTower.toAlgHom ℂ A (FractionRing A)
  have hι : Function.Injective ι := IsFractionRing.injective A (FractionRing A)
  let fwd : FractionRing A →ₐ[ℂ] FractionRing A :=
    IsFractionRing.liftAlgHom (g := ι.comp g.toAlgHom) (hι.comp g.injective)
  let bwd : FractionRing A →ₐ[ℂ] FractionRing A :=
    IsFractionRing.liftAlgHom (g := ι.comp g.symm.toAlgHom) (hι.comp g.symm.injective)
  have hfb : fwd.comp bwd = AlgHom.id ℂ (FractionRing A) := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd]
    change IsFractionRing.lift (g := (ι.comp g.toAlgHom).toRingHom) (hι.comp g.injective)
      (IsFractionRing.lift (g := (ι.comp g.symm.toAlgHom).toRingHom) (hι.comp g.symm.injective)
        (algebraMap A (FractionRing A) a)) = algebraMap A (FractionRing A) a
    rw [IsFractionRing.lift_algebraMap]
    change IsFractionRing.lift (g := (ι.comp g.toAlgHom).toRingHom) (hι.comp g.injective)
      (algebraMap A (FractionRing A) (g.symm a)) = algebraMap A (FractionRing A) a
    rw [IsFractionRing.lift_algebraMap]
    simp [ι]
  have hbf : bwd.comp fwd = AlgHom.id ℂ (FractionRing A) := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd]
    change IsFractionRing.lift (g := (ι.comp g.symm.toAlgHom).toRingHom) (hι.comp g.symm.injective)
      (IsFractionRing.lift (g := (ι.comp g.toAlgHom).toRingHom) (hι.comp g.injective)
        (algebraMap A (FractionRing A) a)) = algebraMap A (FractionRing A) a
    rw [IsFractionRing.lift_algebraMap]
    change IsFractionRing.lift (g := (ι.comp g.symm.toAlgHom).toRingHom) (hι.comp g.symm.injective)
      (algebraMap A (FractionRing A) (g a)) = algebraMap A (FractionRing A) a
    rw [IsFractionRing.lift_algebraMap]
    simp [ι]
  exact AlgEquiv.ofAlgHom fwd bwd hfb hbf

lemma liftToFrac_algebraMap {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (g : A ≃ₐ[ℂ] A) (a : A) :
    liftToFrac g (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (g a) := by
  let ι : A →ₐ[ℂ] FractionRing A := IsScalarTower.toAlgHom ℂ A (FractionRing A)
  have hι : Function.Injective ι := IsFractionRing.injective A (FractionRing A)
  change IsFractionRing.lift (g := (ι.comp g.toAlgHom).toRingHom) (hι.comp g.injective)
    (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (g a)
  rw [IsFractionRing.lift_algebraMap]; rfl

lemma liftToFrac_mul {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (g₁ g₂ : A ≃ₐ[ℂ] A) : liftToFrac (g₁ * g₂) = liftToFrac g₁ * liftToFrac g₂ := by
  apply AlgEquiv.ext
  have h : (liftToFrac (g₁ * g₂)).toAlgHom = (liftToFrac g₁ * liftToFrac g₂).toAlgHom := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    change liftToFrac (g₁ * g₂) (algebraMap A _ a) = liftToFrac g₁ (liftToFrac g₂ (algebraMap A _ a))
    rw [liftToFrac_algebraMap, liftToFrac_algebraMap, liftToFrac_algebraMap]; rfl
  intro z; exact AlgHom.congr_fun h z

lemma liftToFrac_one {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] :
    liftToFrac (1 : A ≃ₐ[ℂ] A) = 1 := by
  apply AlgEquiv.ext
  have h : (liftToFrac (1 : A ≃ₐ[ℂ] A)).toAlgHom = AlgHom.id ℂ (FractionRing A) := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    change liftToFrac (1 : A ≃ₐ[ℂ] A) (algebraMap A _ a) = algebraMap A _ a
    rw [liftToFrac_algebraMap]; rfl
  intro z; exact AlgHom.congr_fun h z

/-- Fixed field `(FractionRing A)^G` as an `IntermediateField ℂ (FractionRing A)`. -/
private noncomputable def fixedFieldSubgroup {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (G : Subgroup (A ≃ₐ[ℂ] A)) : IntermediateField ℂ (FractionRing A) where
  carrier := {z : FractionRing A | ∀ g ∈ G, liftToFrac g z = z}
  mul_mem' := fun ha hb g hg => by rw [map_mul, ha g hg, hb g hg]
  one_mem' := fun g _ => map_one _
  add_mem' := fun ha hb g hg => by rw [map_add, ha g hg, hb g hg]
  zero_mem' := fun g _ => map_zero _
  algebraMap_mem' := fun c g _ => (liftToFrac g).commutes c
  inv_mem' := fun _ ha g hg => by rw [map_inv₀, ha g hg]

/-- `L = K^G` is algebraically closed inside `K = FractionRing A` when `G` is generated by a connected
irreducible family `(R, p₀, Φ, φ)`. -/
lemma fixedField_isAlgClosed_in_frac {A R : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (p₀ : R →ₐ[ℂ] ℂ) (Φ : A →ₐ[ℂ] A ⊗[ℂ] R) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A))
    (hφ₀ : φ p₀ = 1)
    (hΦ_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ a) = φ p a)
    (G : Subgroup (A ≃ₐ[ℂ] A)) (hG_eq : G = Subgroup.closure (Set.range φ)) :
    ∀ z : FractionRing A, IsAlgebraic (fixedFieldSubgroup G) z → z ∈ fixedFieldSubgroup G := by
  classical
  let K := FractionRing A
  let L := fixedFieldSubgroup G
  intro z hz_alg
  obtain ⟨P, hP_ne, hP_eval⟩ := hz_alg
  let PK : Polynomial K := P.map (algebraMap L K)
  have hPK_ne : PK ≠ 0 := by
    intro h0
    apply hP_ne
    apply Polynomial.ext; intro k
    have h0' : PK.coeff k = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map] at h0'
    rw [Polynomial.coeff_zero]
    exact (algebraMap L K).injective (by simpa using h0')
  -- For every `g ∈ G`, `liftToFrac g z` is a root of `PK`!
  have hroot : ∀ g ∈ G, liftToFrac g z ∈ PK.roots.toFinset := by
    intro g hg
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPK_ne, Polynomial.IsRoot]
    have hfix_P : PK.map (liftToFrac g).toRingHom = PK := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      exact (P.coeff k).2 g hg
    have h1 := congr_arg (liftToFrac g) hP_eval
    rw [map_zero, Polynomial.aeval_def] at h1
    have h2 : Polynomial.eval (liftToFrac g z) PK = liftToFrac g (Polynomial.eval₂ (algebraMap L K) z P) := by
      rw [← hfix_P, Polynomial.eval_map]
      change Polynomial.eval₂ (liftToFrac g).toRingHom (liftToFrac g z) (P.map (algebraMap L K)) = _
      rw [Polynomial.eval₂_map]
      exact (Polynomial.hom_eval₂ P (algebraMap L K) (liftToFrac g).toRingHom z).symm
    rw [h2]; exact h1
  -- Write `z = a / b` and each root `c ∈ PK.roots.toFinset` as `num c / den c` with `den c ≠ 0`!
  obtain ⟨a, b, hb, hz_eq⟩ := IsFractionRing.div_surjective (A := A) z
  have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hc_ex : ∀ c : PK.roots.toFinset, ∃ n d : A, d ≠ 0 ∧ (c : K) = algebraMap A K n / algebraMap A K d := by
    intro c
    obtain ⟨n, d, hd, hcd⟩ := IsFractionRing.div_surjective (A := A) c.1
    exact ⟨n, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, hcd.symm⟩
  choose num den hden_ne hc_eq using hc_ex
  -- Form the product `∏ c, (Φ a * (den c ⊗ 1) - Φ b * (num c ⊗ 1))` in `A ⊗[ℂ] R`!
  let fac : PK.roots.toFinset → A ⊗[ℂ] R := fun c =>
    Φ a * (den c ⊗ₜ[ℂ] (1 : R)) - Φ b * (num c ⊗ₜ[ℂ] (1 : R))
  let prod_fac : A ⊗[ℂ] R := ∏ c : PK.roots.toFinset, fac c
  -- At every `p : R →ₐ[ℂ] ℂ`, `(id ⊗ p)(prod_fac) = 0`!
  have hprod_ev0 : ∀ p : R →ₐ[ℂ] ℂ,
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) prod_fac = 0 := by
    intro p
    rw [map_prod]
    have hgp : φ p ∈ G := by rw [hG_eq]; exact Subgroup.subset_closure ⟨p, rfl⟩
    let c₀ : PK.roots.toFinset := ⟨liftToFrac (φ p) z, hroot (φ p) hgp⟩
    apply Finset.prod_eq_zero (Finset.mem_univ c₀)
    simp only [fac, map_sub, map_mul, hΦ_spec, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
      map_one, mul_one]
    apply IsFractionRing.injective A K
    rw [map_sub, map_mul, map_mul, map_zero]
    have hz_frac : liftToFrac (φ p) z = algebraMap A K (φ p a) / algebraMap A K (φ p b) := by
      rw [← hz_eq, map_div₀, liftToFrac_algebraMap, liftToFrac_algebraMap]
    have hc₀_frac : (c₀ : K) = algebraMap A K (num c₀) / algebraMap A K (den c₀) := hc_eq c₀
    have heq_div : algebraMap A K (φ p a) / algebraMap A K (φ p b) =
        algebraMap A K (num c₀) / algebraMap A K (den c₀) := hz_frac.symm.trans hc₀_frac
    have hpb_ne : algebraMap A K (φ p b) ≠ 0 := by
      intro h0
      have hb0 : φ p b = 0 := IsFractionRing.injective A K (by simpa using h0)
      exact hb_ne ((φ p).injective (by simpa using hb0))
    have hden_ne' : algebraMap A K (den c₀) ≠ 0 := by
      intro h0; exact hden_ne c₀ (IsFractionRing.injective A K (by simpa using h0))
    rw [div_eq_div_iff hpb_ne hden_ne'] at heq_div
    exact sub_eq_zero.mpr (by linear_combination heq_div)
  -- Since `Spec_ℂ(R)` is dense in `R` (`nullstellensatz_domain`), `prod_fac = 0` in `A ⊗[ℂ] R`!
  have hprod_0 : prod_fac = 0 := by
    let bA := Basis.ofVectorSpace ℂ A
    apply (TensorProduct.comm ℂ A R).injective
    apply tensorCoordMap_injective bA
    ext α
    by_contra hne
    obtain ⟨p, hp⟩ := nullstellensatz_domain (F := ℂ) (b := tensorCoordMap bA ((TensorProduct.comm ℂ A R) prod_fac) α) hne
    have hrepr : bA.repr (Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) prod_fac) α =
        p (tensorCoordMap bA ((TensorProduct.comm ℂ A R) prod_fac) α) := by
      clear hprod_ev0 hne hp
      induction prod_fac using TensorProduct.induction_on with
      | zero => simp
      | tmul a' r' =>
        change bA.repr (a' * algebraMap ℂ A (p r')) α = p (tensorCoordMap bA (r' ⊗ₜ[ℂ] a') α)
        rw [tensorCoordMap_tmul_apply, mul_comm, ← Algebra.smul_def, map_smul, map_smul,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
    rw [hprod_ev0 p, map_zero] at hrepr
    exact hp hrepr.symm
  -- Since `A ⊗[ℂ] R` is a domain (`tensor_isDomain_of_algClosed`), some single factor `fac c₀ = 0`!
  haveI : IsDomain (A ⊗[ℂ] R) := tensor_isDomain_of_algClosed
  obtain ⟨c₀, _, hfac0⟩ := Finset.prod_eq_zero_iff.mp hprod_0
  -- Evaluating `fac c₀ = 0` at `p₀` gives `c₀ = z`, and at any `p` gives `liftToFrac (φ p) z = c₀ = z`!
  have hfac_eval : ∀ p : R →ₐ[ℂ] ℂ, liftToFrac (φ p) z = (c₀ : K) := by
    intro p
    have h0 := congr_arg (Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
      (fun _ _ => Commute.all _ _)) hfac0
    simp only [fac, map_sub, map_mul, map_zero, hΦ_spec, Algebra.TensorProduct.lift_tmul,
      AlgHom.id_apply, map_one, mul_one] at h0
    have heq := congr_arg (algebraMap A K) (sub_eq_zero.mp h0)
    simp only [map_mul] at heq
    have hpb_ne : algebraMap A K (φ p b) ≠ 0 := by
      intro h1; exact hb_ne ((φ p).injective (IsFractionRing.injective A K (by simpa using h1)))
    have hden_ne' : algebraMap A K (den c₀) ≠ 0 := by
      intro h1; exact hden_ne c₀ (IsFractionRing.injective A K (by simpa using h1))
    rw [← hz_eq, map_div₀, liftToFrac_algebraMap, liftToFrac_algebraMap, hc_eq c₀,
      div_eq_div_iff hpb_ne hden_ne']
    exact heq.trans (mul_comm _ _)
  have hc₀_eq_z : (c₀ : K) = z := by
    have h := hfac_eval p₀
    rw [hφ₀, liftToFrac_one, AlgEquiv.one_apply] at h
    exact h.symm
  have hfix_φ : ∀ p : R →ₐ[ℂ] ℂ, liftToFrac (φ p) z = z := fun p =>
    (hfac_eval p).trans hc₀_eq_z
  -- Since `G = Subgroup.closure (Set.range φ)`, every `g ∈ G` fixes `z`!
  intro g hg
  rw [hG_eq] at hg
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨p, rfl⟩; exact hfix_φ p
  · rw [liftToFrac_one, AlgEquiv.one_apply]
  · intro g₁ g₂ _ _ h₁ h₂
    rw [liftToFrac_mul]; change liftToFrac g₁ (liftToFrac g₂ z) = z; rw [h₂, h₁]
  · intro g₁ _ h₁
    have hmul : liftToFrac g₁ (liftToFrac g₁⁻¹ z) = z := by
      rw [← AlgEquiv.mul_apply, ← liftToFrac_mul, mul_inv_cancel, liftToFrac_one, AlgEquiv.one_apply]
    exact (liftToFrac g₁).injective (hmul.trans h₁.symm)

/-- Helper: if `E = L(γ)` is a simple algebraic field extension and `(minpoly L γ).map (algebraMap L K)`
is irreducible over `K`, then any nonzero element in the image of `K ⊗[L] E → K ⊗[L] Lbar` is invertible. -/
private lemma exists_tensor_primitive_equiv {L K E : Type}
    [Field L] [Field K] [Field E] [Algebra L K] [Algebra L E]
    (γ : E) (hE_surj : Function.Surjective (Polynomial.aeval (R := L) γ)) :
    Nonempty ((K ⊗[L] E) ≃ₐ[K] (Polynomial K ⧸ Ideal.span {(minpoly L γ).map (algebraMap L K)})) := by
  classical
  let P := minpoly L γ
  let ePE : (Polynomial L ⧸ Ideal.span {P}) ≃ₐ[L] E := by
    have hker : RingHom.ker (Polynomial.aeval (R := L) γ).toRingHom = Ideal.span {P} := by
      ext Q
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Ideal.mem_span_singleton]
      exact ⟨minpoly.dvd L γ, fun ⟨R, hR⟩ => by rw [hR, map_mul, minpoly.aeval, zero_mul]⟩
    exact (Ideal.quotientEquivAlgOfEq L hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hE_surj)
  let PK := P.map (algebraMap L K)
  have hpow_tmul : ∀ k : ℕ, ((1 : K) ⊗ₜ[L] γ) ^ k = (1 : K) ⊗ₜ[L] (γ ^ k) := fun k => by
    induction k with
    | zero => simp [Algebra.TensorProduct.one_def]
    | succ k ihk => rw [pow_succ, pow_succ, ihk, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have haeval_map : ∀ Q : Polynomial L,
      Polynomial.aeval ((1 : K) ⊗ₜ[L] γ) (Q.map (algebraMap L K)) = (1 : K) ⊗ₜ[L] Polynomial.aeval γ Q := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | h_add p₁ p₂ h₁ h₂ => simp [Polynomial.map_add, map_add, h₁, h₂, TensorProduct.tmul_add]
    | h_monomial k a =>
      simp only [Polynomial.map_monomial, Polynomial.aeval_monomial]
      change (algebraMap L K a ⊗ₜ[L] (1 : E)) * ((1 : K) ⊗ₜ[L] γ) ^ k = (1 : K) ⊗ₜ[L] (algebraMap L E a * γ ^ k)
      rw [hpow_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  let toQ : K ⊗[L] E →ₐ[K] Polynomial K ⧸ Ideal.span {PK} :=
    Algebra.TensorProduct.lift (Algebra.ofId K _)
      ((Ideal.Quotient.liftₐ (Ideal.span {P})
        ((Ideal.Quotient.mkₐ L (Ideal.span {PK})).comp (Polynomial.mapAlgHom (Algebra.ofId L K)))
        (fun Q hQ => by
          rw [Ideal.mem_span_singleton] at hQ
          obtain ⟨R, rfl⟩ := hQ
          change Ideal.Quotient.mk (Ideal.span {PK}) ((P * R).map (algebraMap L K)) = 0
          rw [Polynomial.map_mul]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton PK))))).comp
        ePE.symm.toAlgHom)
      (fun _ _ => Commute.all _ _)
  let fromQ : Polynomial K ⧸ Ideal.span {PK} →ₐ[K] K ⊗[L] E :=
    Ideal.Quotient.liftₐ (Ideal.span {PK})
      (Polynomial.aeval ((1 : K) ⊗ₜ[L] γ))
      (fun Q hQ => by
        rw [Ideal.mem_span_singleton] at hQ
        obtain ⟨R, rfl⟩ := hQ
        rw [map_mul, haeval_map P, minpoly.aeval, TensorProduct.tmul_zero, zero_mul])
  have htoFrom : toQ.comp fromQ = AlgHom.id K _ := by
    apply AlgHom.ext; intro y
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction Q using Polynomial.induction_on' with
    | h_add p₁ p₂ h₁ h₂ =>
      change toQ (fromQ (Ideal.Quotient.mk _ (p₁ + p₂))) = _
      rw [map_add, map_add, map_add]; exact congr_arg₂ (· + ·) h₁ h₂
    | h_monomial k c =>
      change toQ (fromQ (Ideal.Quotient.mk _ (Polynomial.monomial k c))) = _
      have hX : toQ ((1 : K) ⊗ₜ[L] γ) = Ideal.Quotient.mk (Ideal.span {PK}) Polynomial.X := by
        have hγ_sym : ePE.symm γ = Ideal.Quotient.mk (Ideal.span {P}) Polynomial.X := by
          apply ePE.injective; rw [ePE.apply_symm_apply]
          change γ = Polynomial.aeval (R := L) γ Polynomial.X; simp
        simp [toQ, hγ_sym]
      have hc_toQ : toQ (c ⊗ₜ[L] (1 : E)) = Ideal.Quotient.mk (Ideal.span {PK}) (Polynomial.C c) := by
        simp [toQ]; rfl
      have hmk : fromQ (Ideal.Quotient.mk (Ideal.span {PK}) (Polynomial.monomial k c)) =
          (c ⊗ₜ[L] (1 : E)) * ((1 : K) ⊗ₜ[L] γ) ^ k := by
        change Polynomial.aeval ((1 : K) ⊗ₜ[L] γ) (Polynomial.monomial k c) = _
        rw [Polynomial.aeval_monomial]; rfl
      rw [hmk, map_mul, map_pow, hX, hc_toQ]
      change (Ideal.Quotient.mk (Ideal.span {PK}) (Polynomial.C c)) *
        (Ideal.Quotient.mk (Ideal.span {PK}) Polynomial.X) ^ k =
        Ideal.Quotient.mk (Ideal.span {PK}) (Polynomial.monomial k c)
      rw [← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
  have hfromTo : fromQ.comp toQ = AlgHom.id K _ := by
    apply AlgHom.ext; intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c y =>
      obtain ⟨Q, rfl⟩ := ePE.surjective y
      obtain ⟨P₀, rfl⟩ := Ideal.Quotient.mk_surjective Q
      have heq_y : ePE (Ideal.Quotient.mk (Ideal.span {P}) P₀) = Polynomial.aeval γ P₀ := rfl
      rw [show c ⊗ₜ[L] ePE (Ideal.Quotient.mk (Ideal.span {P}) P₀) =
          (c ⊗ₜ[L] (1 : E)) * ((1 : K) ⊗ₜ[L] (Polynomial.aeval γ P₀)) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, heq_y]]
      rw [map_mul, map_mul]
      have hleft : fromQ (toQ (c ⊗ₜ[L] (1 : E))) = c ⊗ₜ[L] (1 : E) := by
        change (fromQ.comp toQ) (algebraMap K (K ⊗[L] E) c) = algebraMap K (K ⊗[L] E) c
        exact (fromQ.comp toQ).commutes c
      have hright : fromQ (toQ ((1 : K) ⊗ₜ[L] Polynomial.aeval γ P₀)) =
          (1 : K) ⊗ₜ[L] Polynomial.aeval γ P₀ := by
        have hsym : ePE.symm (Polynomial.aeval γ P₀) = Ideal.Quotient.mk (Ideal.span {P}) P₀ := by
          apply ePE.injective; rw [ePE.apply_symm_apply]; rfl
        have hto : toQ ((1 : K) ⊗ₜ[L] Polynomial.aeval γ P₀) =
            Ideal.Quotient.mk (Ideal.span {PK}) (P₀.map (algebraMap L K)) := by
          simp [toQ, hsym]; rfl
        rw [hto]
        exact haeval_map P₀
      change fromQ (toQ (c ⊗ₜ[L] (1 : E))) * fromQ (toQ ((1 : K) ⊗ₜ[L] Polynomial.aeval γ P₀)) =
        (c ⊗ₜ[L] (1 : E)) * ((1 : K) ⊗ₜ[L] Polynomial.aeval γ P₀)
      rw [hleft, hright]
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  exact ⟨AlgEquiv.ofAlgHom toQ fromQ htoFrom hfromTo⟩

private lemma exists_inv_in_tensor_of_primitive {L K E Lbar : Type}
    [Field L] [Field K] [Field E] [Field Lbar]
    [Algebra L K] [Algebra L E] [Algebra L Lbar]
    (inc : E →ₐ[L] Lbar) (γ : E)
    (hE_surj : Function.Surjective (Polynomial.aeval (R := L) γ))
    (hPK_irr : Irreducible ((minpoly L γ).map (algebraMap L K)))
    (x : K ⊗[L] Lbar) (hx : x ≠ 0)
    (xE : K ⊗[L] E) (hxE : Algebra.TensorProduct.map (AlgHom.id K K) inc xE = x) :
    ∃ y : K ⊗[L] Lbar, x * y = 1 := by
  classical
  let PK := (minpoly L γ).map (algebraMap L K)
  letI : (Ideal.span {PK}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hPK_irr
  letI : Field (Polynomial K ⧸ Ideal.span {PK}) := Ideal.Quotient.field (Ideal.span {PK})
  obtain ⟨e⟩ := exists_tensor_primitive_equiv (K := K) γ hE_surj
  let incE : K ⊗[L] E →ₐ[K] K ⊗[L] Lbar := Algebra.TensorProduct.map (AlgHom.id K K) inc
  have hxE_ne : xE ≠ 0 := fun h0 => hx (by rw [← hxE, h0, map_zero])
  have he_ne : e xE ≠ 0 := fun h0 => hxE_ne (e.injective (h0.trans (map_zero e).symm))
  let yE : K ⊗[L] E := e.symm (e xE)⁻¹
  have hmul : xE * yE = 1 := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, mul_inv_cancel₀ he_ne, map_one]
  refine ⟨incE yE, ?_⟩
  rw [← hxE]
  change incE xE * incE yE = 1
  rw [← map_mul, hmul, map_one]

/-- If `L / ℂ` and `K / L` are field extensions with `L` algebraically closed in `K`,
then `K ⊗[L] AlgebraicClosure L` is a field (`IsField`). -/
lemma isField_tensor_algClosure {L K : Type} [Field L] [Field K] [Algebra ℂ L] [Algebra L K]
    (hL_closed : ∀ z : K, IsAlgebraic L z → z ∈ Set.range (algebraMap L K)) :
    IsField (K ⊗[L] AlgebraicClosure L) := by
  classical
  let Lbar := AlgebraicClosure L
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  haveI : Algebra.IsAlgebraic L Lbar := AlgebraicClosure.isAlgebraic L
  -- Helper: any irreducible monic polynomial `P ∈ L[X]` remains irreducible over `K`!
  have hirr_K : ∀ P : Polynomial L, Irreducible P → Irreducible (P.map (algebraMap L K)) := by
    intro P hP
    have hP_ne0 : P ≠ 0 := hP.ne_zero
    have hPK_deg : (P.map (algebraMap L K)).natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap L K).injective P
    have hPK_not_unit : ¬ IsUnit (P.map (algebraMap L K)) := by
      intro hu
      have hdeg0 : (P.map (algebraMap L K)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hPK_deg] at hdeg0
      have hPu : IsUnit P := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        have hc0 : P.coeff 0 ≠ 0 := fun h0 => hP_ne0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero])
        exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C
      exact hP.not_unit hPu
    refine ⟨hPK_not_unit, fun Q₁ Q₂ hfac => ?_⟩
    by_contra hboth
    push_neg at hboth
    rcases hboth with ⟨hQ₁_nu, hQ₂_nu⟩
    have hQ₁_ne : Q₁ ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hfac
      exact hP_ne0 (Polynomial.map_injective (algebraMap L K) (algebraMap L K).injective (by rw [Polynomial.map_zero]; exact hfac))
    have hQ₂_ne : Q₂ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hfac
      exact hP_ne0 (Polynomial.map_injective (algebraMap L K) (algebraMap L K).injective (by rw [Polynomial.map_zero]; exact hfac))
    -- Rescale `Q₁` to be monic: `Q₁' := C (Q₁.leadingCoeff)⁻¹ * Q₁`, still divides `P_K`!
    let c₁ := Q₁.leadingCoeff
    have hc₁_ne : c₁ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₁_ne
    let Q₁' : Polynomial K := Polynomial.C c₁⁻¹ * Q₁
    have hQ₁'_monic : Q₁'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul (inv_ne_zero hc₁_ne),
        Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff]
      exact inv_mul_cancel₀ hc₁_ne
    have hQ₁'_deg_pos : 0 < Q₁'.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hc₁_ne)]
      by_contra h0
      have hd0 : Q₁.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hQ₁_nu hQ₁_ne
      have : Q₁.coeff 0 ≠ 0 := fun h => hQ₁_ne (by rw [h, map_zero])
      exact hQ₁_nu ((isUnit_iff_ne_zero.mpr this).map Polynomial.C)
    have hQ₁'_deg_lt : Q₁'.natDegree < P.natDegree := by
      have hQ₂_deg_pos : 0 < Q₂.natDegree := by
        by_contra h0
        have hd0 : Q₂.natDegree = 0 := Nat.eq_zero_of_not_pos h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hQ₂_nu hQ₂_ne
        have : Q₂.coeff 0 ≠ 0 := fun h => hQ₂_ne (by rw [h, map_zero])
        exact hQ₂_nu ((isUnit_iff_ne_zero.mpr this).map Polynomial.C)
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hc₁_ne), ← hPK_deg, hfac,
        Polynomial.natDegree_mul hQ₁_ne hQ₂_ne]
      omega
    -- Every coefficient of `Q₁'` is algebraic over `L` (since `Q₁'` splits over `AlgebraicClosure K`
    -- into `(X - α_i)` where each `α_i` is a root of `P`, hence algebraic over `L`!)!
    let Kbar := AlgebraicClosure K
    have hQ₁'_split : Polynomial.Splits (algebraMap K Kbar) Q₁' := IsAlgClosed.splits_codomain Q₁'
    have hQ₁'_prod : Q₁'.map (algebraMap K Kbar) =
        ((Q₁'.map (algebraMap K Kbar)).roots.map (fun α => Polynomial.X - Polynomial.C α)).prod := by
      have h := Polynomial.eq_prod_roots_of_monic_of_splits_id (hQ₁'_monic.map (algebraMap K Kbar))
        (by simpa [Polynomial.splits_id_iff_splits] using hQ₁'_split)
      simpa using h
    -- Every root `α` of `Q₁'` in `Kbar` is a root of `P`, hence integral over `L`!
    have hroot_int : ∀ α ∈ (Q₁'.map (algebraMap K Kbar)).roots, IsIntegral L α := by
      intro α hα
      have hα_root : (Q₁'.map (algebraMap K Kbar)).IsRoot α := (Polynomial.mem_roots (hQ₁'_monic.map _).ne_zero).mp hα
      have hP_eval0 : Polynomial.aeval α P = 0 := by
        have h1 : (P.map (algebraMap L K)).map (algebraMap K Kbar) =
            (Polynomial.C c₁ * Q₁').map (algebraMap K Kbar) * Q₂.map (algebraMap K Kbar) := by
          rw [hfac, Polynomial.map_mul]; congr 1
          simp only [Q₁', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₁_ne, map_one, one_mul]
        have h2 := congr_arg (Polynomial.eval α) h1
        simp only [Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval₂_mul,
          Polynomial.eval₂_C] at h2
        have hQ1_0 : Polynomial.eval₂ (algebraMap K Kbar) α Q₁' = 0 := by
          simpa [Polynomial.eval_map] using hα_root
        rw [hQ1_0, mul_zero, zero_mul] at h2
        simpa [Polynomial.aeval_def, Polynomial.eval₂_map, IsScalarTower.algebraMap_eq L K Kbar] using h2
      exact isAlgebraic_iff_isIntegral.mp ⟨P, hP_ne0, hP_eval0⟩
    -- Hence every coefficient of `Q₁'.map (algebraMap K Kbar)` is integral over `L`, so every coeff of `Q₁'` lies in `L`!
    have hcoeff_int : ∀ (S : Multiset Kbar), (∀ α ∈ S, IsIntegral L α) →
        ∀ k, IsIntegral L ((S.map (fun α => Polynomial.X - Polynomial.C α)).prod.coeff k) := by
      intro S
      induction S using Multiset.induction_on with
      | empty =>
        intro _ k
        simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
        split_ifs
        · exact isIntegral_one
        · exact isIntegral_zero
      | cons a S' ih =>
        intro hall k
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coeff_mul]
        refine IsIntegral.sum _ fun ij _ => ?_
        refine IsIntegral.mul ?_ (ih (fun α hα => hall α (Multiset.mem_cons_of_mem hα)) ij.2)
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        refine IsIntegral.sub ?_ ?_
        · split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
        · split_ifs
          · exact hall a (Multiset.mem_cons_self a S')
          · exact isIntegral_zero
    have hcoeff_in_L : ∀ k, Q₁'.coeff k ∈ Set.range (algebraMap L K) := by
      intro k
      apply hL_closed
      rw [isAlgebraic_iff_isIntegral]
      have hint_Kbar : IsIntegral L (algebraMap K Kbar (Q₁'.coeff k)) := by
        rw [← Polynomial.coeff_map, hQ₁'_prod]
        exact hcoeff_int _ hroot_int k
      obtain ⟨R, hR_monic, hR_eval⟩ := hint_Kbar
      refine ⟨R, hR_monic, (algebraMap K Kbar).injective ?_⟩
      rw [map_zero, ← hR_eval, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq L K Kbar]
    choose qL hqL using hcoeff_in_L
    let QL : Polynomial L := ∑ k ∈ Q₁'.support, Polynomial.monomial k (qL k)
    have hQL_map : QL.map (algebraMap L K) = Q₁' := by
      ext k
      simp only [QL, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finset_sum_coeff,
        Polynomial.coeff_monomial, Finset.sum_ite_eq']
      by_cases hk : k ∈ Q₁'.support
      · simp [hk, hqL k]
      · simp [hk, Polynomial.not_mem_support_iff.mp hk]
    -- Similarly `Q₂' := C c₁ * Q₂` has `QL.map * Q₂' = P.map`, so `QL ∣ P` in `L[X]`!
    let Q₂' : Polynomial K := Polynomial.C c₁ * Q₂
    have hfac' : P.map (algebraMap L K) = QL.map (algebraMap L K) * Q₂' := by
      rw [hQL_map, hfac]
      simp only [Q₁', Q₂']
      calc Q₁ * Q₂ = (Polynomial.C c₁⁻¹ * Polynomial.C c₁) * (Q₁ * Q₂) := by
            rw [← map_mul, inv_mul_cancel₀ hc₁_ne, map_one, one_mul]
        _ = Polynomial.C c₁⁻¹ * Q₁ * (Polynomial.C c₁ * Q₂) := by ring
    -- Divide `P` by `QL` in `L[X]`: remainder maps to `0` in `K[X]`, hence remainder is `0`!
    have hQL_monic : QL.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff]
      have hdeg : QL.natDegree = Q₁'.natDegree := by
        rw [← hQL_map, Polynomial.natDegree_map_eq_of_injective (algebraMap L K).injective]
      apply (algebraMap L K).injective
      rw [map_one, ← Polynomial.coeff_map, hQL_map, hdeg]
      exact hQ₁'_monic
    have hrem0 : P %ₘ QL = 0 := by
      apply Polynomial.map_injective (algebraMap L K) (algebraMap L K).injective
      rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hQL_monic, hfac',
        Polynomial.modByMonic_eq_zero_iff_dvd (hQL_monic.map (algebraMap L K))]
      exact dvd_mul_right _ _
    have hdvd : QL ∣ P := (Polynomial.modByMonic_eq_zero_iff_dvd hQL_monic).mp hrem0
    obtain ⟨RL, hPRL⟩ := hdvd
    rcases hP.isUnit_or_isUnit hPRL with hQLu | hRLu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hQLu
      have hdeg : QL.natDegree = Q₁'.natDegree := by
        rw [← hQL_map, Polynomial.natDegree_map_eq_of_injective (algebraMap L K).injective]
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hRLu
      have hQL_ne : QL ≠ 0 := hQL_monic.ne_zero
      have hRL_ne : RL ≠ 0 := fun h => hP_ne0 (by rw [hPRL, h, mul_zero])
      have hdegP : P.natDegree = QL.natDegree := by
        rw [hPRL, Polynomial.natDegree_mul hQL_ne hRL_ne, h0, add_zero]
      have hdeg : QL.natDegree = Q₁'.natDegree := by
        rw [← hQL_map, Polynomial.natDegree_map_eq_of_injective (algebraMap L K).injective]
      omega
  -- Now prove `IsField (K ⊗[L] Lbar)`!
  refine
    { exists_pair_ne := ⟨1, 0, fun h10 => ?_⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {x} hx => ?_ }
  · let bLbar := Basis.ofVectorSpace L Lbar
    have hsupp : (bLbar.repr (1 : Lbar)).support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
      intro h0; exact one_ne_zero (bLbar.repr.injective (by simp [h0])))
    obtain ⟨i, hi⟩ := hsupp
    have h0 := congr_arg (fun z => tensorCoordMap bLbar z i) h10
    change tensorCoordMap bLbar ((1 : K) ⊗ₜ[L] (1 : Lbar)) i = 0 at h0
    rw [tensorCoordMap_tmul_apply] at h0
    have hc : bLbar.repr (1 : Lbar) i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have h1K : (1 : K) = 0 := by
      have := congr_arg ((bLbar.repr (1 : Lbar) i)⁻¹ • ·) h0
      simp [smul_smul, inv_mul_cancel₀ hc] at this
    exact one_ne_zero h1K
  · -- Express `x` using a finite set `S : Finset Lbar` of right-factor elements, form finite extension `E = L(S) ⊆ Lbar`!
    let bK := Basis.ofVectorSpace L K
    let fx := tensorCoordMap bK ((TensorProduct.comm L K Lbar) x)
    let S : Finset Lbar := fx.support.image fx
    let E : IntermediateField L Lbar := IntermediateField.adjoin L (S : Set Lbar)
    have hE_fin : FiniteDimensional L E :=
      IntermediateField.finiteDimensional_adjoin (fun α _ => (Algebra.IsAlgebraic.isAlgebraic α).isIntegral)
    -- By Primitive Element Theorem (`char L = 0`), `E = L(γ)` for some `γ : E`!
    obtain ⟨γ, hγ⟩ := Field.exists_primitive_element L E
    let P := minpoly L γ
    have hP_irr : Irreducible P := minpoly.irreducible (Algebra.IsIntegral.isIntegral γ)
    have hPK_irr : Irreducible (P.map (algebraMap L K)) := hirr_K P hP_irr
    have hE_surj : Function.Surjective (Polynomial.aeval (R := L) γ) := by
      intro y
      have hy : y ∈ IntermediateField.adjoin L ({γ} : Set E) := by rw [hγ]; trivial
      rw [← IntermediateField.mem_toSubalgebra,
        IntermediateField.adjoin_simple_toSubalgebra_of_integral (Algebra.IsIntegral.isIntegral γ),
        Algebra.adjoin_singleton_eq_range_aeval] at hy
      exact hy
    have hfx_E : ∀ i ∈ fx.support, fx i ∈ E := fun i hi =>
      IntermediateField.subset_adjoin L (S : Set Lbar) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
    let xE : K ⊗[L] E := ∑ i ∈ fx.support.attach, bK i.1 ⊗ₜ[L] (⟨fx i.1, hfx_E i.1 i.2⟩ : E)
    have hincE_x : Algebra.TensorProduct.map (AlgHom.id K K) E.val xE = x := by
      have hcomm_inv : ∀ z : K ⊗[L] Lbar, TensorProduct.comm L Lbar K (TensorProduct.comm L K Lbar z) = z := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul k c => simp
        | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      have hrec := congr_arg (TensorProduct.comm L Lbar K)
        (tensorCoordMap_reconstruct bK ((TensorProduct.comm L K Lbar) x))
      rw [hcomm_inv x] at hrec
      rw [← hrec]
      simp only [xE, fx, Finsupp.sum, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        IntermediateField.coe_val, TensorProduct.comm_tmul]
      exact Finset.sum_attach fx.support (fun i => bK i ⊗ₜ[L] (tensorCoordMap bK (TensorProduct.comm L K Lbar x) i))
    exact exists_inv_in_tensor_of_primitive E.val γ hE_surj hPK_irr x hx xE hincE_x

/-- Simultaneous generalized eigenspace decomposition for a commuting family of operators
on a finite-dimensional vector space over an algebraically closed field. -/
lemma simul_genEigenspace_decomp {F V G : Type*} [Field F] [IsAlgClosed F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : G → Module.End F V)
    (hcomm : ∀ g₁ g₂ : G, ρ g₁ * ρ g₂ = ρ g₂ * ρ g₁) :
    ∃ (S : Finset (Submodule F V)),
      (⨆ U ∈ S, U) = ⊤ ∧
      (∀ U ∈ S, U ≠ ⊥) ∧
      (∀ U ∈ S, ∀ g : G, ∀ u ∈ U, ρ g u ∈ U) ∧
      (∀ U ∈ S, ∀ g : G, ∃ μ : F, ∀ u ∈ U, ((ρ g - μ • 1) ^ (Module.finrank F U)) u = 0) := by
  classical
  -- Strong induction on `n = Module.finrank F V`.
  suffices ∀ (n : ℕ) (W : Submodule F V), Module.finrank F W ≤ n →
      (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) →
      ∃ (S : Finset (Submodule F V)),
        (⨆ U ∈ S, U) = W ∧
        (∀ U ∈ S, U ≠ ⊥) ∧
        (∀ U ∈ S, ∀ g : G, ∀ u ∈ U, ρ g u ∈ U) ∧
        (∀ U ∈ S, ∀ g : G, ∃ μ : F, ∀ u ∈ U, ((ρ g - μ • 1) ^ (Module.finrank F U)) u = 0) by
    obtain ⟨S, hsup, hne, hinv, hnil⟩ := this (Module.finrank F V) ⊤ (by simp) (fun _ _ _ => trivial)
    exact ⟨S, hsup, hne, hinv, hnil⟩
  intro n
  induction n with
  | zero =>
    intro W hW _
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hW)
    exact ⟨∅, by simp [hbot], fun _ h => (Finset.not_mem_empty _ h).elim,
      fun _ h => (Finset.not_mem_empty _ h).elim, fun _ h => (Finset.not_mem_empty _ h).elim⟩
  | succ n ih =>
    intro W hW_le hW_inv
    by_cases hW_bot : W = ⊥
    · exact ⟨∅, by simp [hW_bot], fun _ h => (Finset.not_mem_empty _ h).elim,
        fun _ h => (Finset.not_mem_empty _ h).elim, fun _ h => (Finset.not_mem_empty _ h).elim⟩
    -- Define the restricted endomorphism `res g : Module.End F W` for each `g : G`.
    let res (g : G) : Module.End F W :=
      { toFun := fun w => ⟨ρ g w.1, hW_inv g w.1 w.2⟩
        map_add' := fun w₁ w₂ => Subtype.ext (map_add (ρ g) w₁.1 w₂.1)
        map_smul' := fun c w => Subtype.ext (map_smul (ρ g) c w.1) }
    have hres_comm : ∀ g₁ g₂, res g₁ * res g₂ = res g₂ * res g₁ := fun g₁ g₂ => by
      ext w; exact congr_arg (fun f : Module.End F V => f w.1) (hcomm g₁ g₂)
    -- Check if there exists `g₀ : G` and `μ₀ : F` such that `⊥ < maxGenEigenspace (res g₀) μ₀ < ⊤`!
    by_cases hsplit : ∃ (g₀ : G) (μ₀ : F),
        (res g₀).maxGenEigenspace μ₀ ≠ ⊥ ∧ (res g₀).maxGenEigenspace μ₀ ≠ ⊤
    · obtain ⟨g₀, μ₀, hne_bot, hne_top⟩ := hsplit
      -- Over algebraically closed `F`, `⨆ μ, maxGenEigenspace (res g₀) μ = ⊤`!
      have hsup_top : ⨆ μ : F, (res g₀).maxGenEigenspace μ = ⊤ :=
        (res g₀).iSup_maxGenEigenspace_eq_top
      -- Collect the finitely many nonzero generalized eigenspaces of `res g₀`!
      have hindep := (res g₀).independent_maxGenEigenspace
      let eigs : Set F := {μ : F | (res g₀).maxGenEigenspace μ ≠ ⊥}
      have heigs_fin : eigs.Finite := by
        by_contra hinf
        choose v hv_mem hv_ne using fun μ : eigs => Submodule.exists_mem_ne_zero_of_ne_bot μ.2
        have hLI : LinearIndependent F v := by
          rw [linearIndependent_iff']
          intro s c hc i hi
          have h0 : ∑ j ∈ s, c j • v j = 0 := hc
          have hmem_i : c i • v i ∈ (res g₀).maxGenEigenspace i.1 :=
            Submodule.smul_mem _ _ (hv_mem i)
          have hmem_rest : -(c i • v i) ∈ ⨆ (j ∈ s.erase i), (res g₀).maxGenEigenspace j.1 := by
            have heq : -(c i • v i) = ∑ j ∈ s.erase i, c j • v j := by
              rw [← Finset.add_sum_erase s (fun j => c j • v j) hi] at h0
              exact eq_neg_of_add_eq_zero_right h0 |>.symm
            rw [heq]
            refine Submodule.sum_mem _ fun j hj => ?_
            exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (Submodule.smul_mem _ _ (hv_mem j)))
          have hle_sup : (⨆ (j ∈ s.erase i), (res g₀).maxGenEigenspace j.1) ≤
              ⨆ (μ ≠ i.1), (res g₀).maxGenEigenspace μ := by
            refine iSup₂_le fun j hj => ?_
            have hne : j.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
            exact le_iSup₂ (f := fun μ _ => (res g₀).maxGenEigenspace μ) j.1 hne
          have hdisj := hindep i.1
          have hci_0 : c i • v i = 0 := by
            have hmem2 : c i • v i ∈ ⨆ (μ ≠ i.1), (res g₀).maxGenEigenspace μ := by
              have := Submodule.neg_mem _ (hle_sup hmem_rest); simpa using this
            exact (Submodule.disjoint_def.mp hdisj) (c i • v i) hmem_i hmem2
          exact (smul_eq_zero.mp hci_0).resolve_right (hv_ne i)
        obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank F W + 1)
        let emb : s → eigs := fun x => ⟨x.1, hs_sub x.2⟩
        have hemb_inj : Function.Injective emb := fun x y h =>
          Subtype.ext (congr_arg (Subtype.val : eigs → F) h)
        have hcard_le : Fintype.card s ≤ Module.finrank F W :=
          (hLI.comp emb hemb_inj).fintype_card_le_finrank
        rw [Fintype.card_coe, hs_card] at hcard_le
        omega
      let S_eigs : Finset F := heigs_fin.toFinset
      -- Each `E_μ := Submodule.map W.subtype (maxGenEigenspace (res g₀) μ)` is `G`-invariant and has `finrank < finrank W ≤ n + 1`!
      have hE_props : ∀ μ ∈ S_eigs,
          let Eμ := Submodule.map W.subtype ((res g₀).maxGenEigenspace μ)
          Module.finrank F Eμ ≤ n ∧ ∀ g : G, ∀ w ∈ Eμ, ρ g w ∈ Eμ := by
        intro μ hμ
        have hμ_ne : (res g₀).maxGenEigenspace μ ≠ ⊥ := by simpa [S_eigs, eigs] using hμ
        have hμ_ne_top : (res g₀).maxGenEigenspace μ ≠ ⊤ := by
          intro htop
          by_cases hμ₀ : μ = μ₀
          · exact hne_top (hμ₀ ▸ htop)
          · have hdisj := hindep μ
            have hle : (res g₀).maxGenEigenspace μ₀ ≤ ⨆ (ν ≠ μ), (res g₀).maxGenEigenspace ν :=
              le_iSup₂ (f := fun ν _ => (res g₀).maxGenEigenspace ν) μ₀ (fun h => hμ₀ h.symm)
            obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
            have hw_top : w ∈ (res g₀).maxGenEigenspace μ := htop.symm ▸ trivial
            exact hw0 ((Submodule.disjoint_def.mp hdisj) w hw_top (hle hw))
        have hlt : Module.finrank F ((res g₀).maxGenEigenspace μ) < Module.finrank F W :=
          Submodule.finrank_lt (lt_top_iff_ne_top.mpr hμ_ne_top)
        have hrank_eq : Module.finrank F (Submodule.map W.subtype ((res g₀).maxGenEigenspace μ)) =
            Module.finrank F ((res g₀).maxGenEigenspace μ) :=
          Submodule.finrank_map_subtype_eq W ((res g₀).maxGenEigenspace μ)
        refine ⟨by omega, ?_⟩
        intro g w hw
        rcases hw with ⟨u, hu, rfl⟩
        refine ⟨res g u, ?_, rfl⟩
        change u ∈ (res g₀).maxGenEigenspace μ at hu
        change res g u ∈ (res g₀).maxGenEigenspace μ
        rw [Module.End.mem_maxGenEigenspace] at hu ⊢
        obtain ⟨k, hk⟩ := hu
        refine ⟨k, ?_⟩
        have hcomm_sub : Commute ((res g₀ - μ • 1) ^ k) (res g) := by
          apply Commute.pow_left
          show (res g₀ - μ • 1) * res g = res g * (res g₀ - μ • 1)
          rw [sub_mul, mul_sub, hres_comm g₀ g]
          simp [smul_mul_assoc, mul_smul_comm]
        change (((res g₀ - μ • 1) ^ k) * res g) u = 0
        rw [hcomm_sub.eq]
        change res g (((res g₀ - μ • 1) ^ k) u) = 0
        rw [hk, map_zero]
      -- Apply IH to each `μ ∈ S_eigs` and take the `Finset.biUnion`!
      choose S_sub hS_sup hS_ne hS_inv hS_nil using fun (μ : S_eigs) =>
        ih (Submodule.map W.subtype ((res g₀).maxGenEigenspace μ.1))
          (hE_props μ.1 μ.2).1 (hE_props μ.1 μ.2).2
      refine ⟨Finset.univ.biUnion S_sub, ?_, ?_, ?_, ?_⟩
      · rw [Finset.iSup_biUnion]
        simp only [Finset.mem_univ, iSup_true]
        have hstep : (⨆ μ : S_eigs, ⨆ U ∈ S_sub μ, U) =
            ⨆ μ : S_eigs, Submodule.map W.subtype ((res g₀).maxGenEigenspace μ.1) :=
          iSup_congr fun μ => hS_sup μ
        rw [hstep, ← Submodule.map_iSup]
        have hsup_S : (⨆ μ : S_eigs, (res g₀).maxGenEigenspace μ.1) = ⊤ := by
          rw [← hsup_top]
          refine le_antisymm (iSup_le fun μ => le_iSup _ μ.1) (iSup_le fun μ => ?_)
          by_cases hμ : (res g₀).maxGenEigenspace μ = ⊥
          · rw [hμ]; exact bot_le
          · exact le_iSup (fun ν : S_eigs => (res g₀).maxGenEigenspace ν.1)
              ⟨μ, by simpa [S_eigs, eigs] using hμ⟩
        rw [hsup_S, Submodule.map_top, Submodule.range_subtype]
      · intro U hU
        obtain ⟨μ, _, hUμ⟩ := Finset.mem_biUnion.mp hU
        exact hS_ne μ U hUμ
      · intro U hU
        obtain ⟨μ, _, hUμ⟩ := Finset.mem_biUnion.mp hU
        exact hS_inv μ U hUμ
      · intro U hU
        obtain ⟨μ, _, hUμ⟩ := Finset.mem_biUnion.mp hU
        exact hS_nil μ U hUμ
    · -- No splitting: every `g : G` has a UNIQUE eigenvalue `μ` on `W` with `maxGenEigenspace (res g) μ = ⊤`!
      push_neg at hsplit
      refine ⟨{W}, by simp, by simp [hW_bot], fun U hU => by rw [Finset.mem_singleton.mp hU]; exact hW_inv, ?_⟩
      intro U hU g
      rw [Finset.mem_singleton.mp hU]
      have hsup_top : ⨆ μ : F, (res g).maxGenEigenspace μ = ⊤ :=
        (res g).iSup_maxGenEigenspace_eq_top
      have hex_μ : ∃ μ : F, (res g).maxGenEigenspace μ ≠ ⊥ := by
        by_contra hall; push_neg at hall
        have hbot_eq : (⊤ : Submodule F W) = ⊥ := by
          rw [← hsup_top]; exact iSup_eq_bot.mpr hall
        obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_bot
        have hmem_bot : (⟨w, hwW⟩ : W) ∈ (⊥ : Submodule F W) := hbot_eq ▸ trivial
        exact hw0 (congr_arg Subtype.val ((Submodule.mem_bot F).mp hmem_bot))
      obtain ⟨μ, hμ_ne⟩ := hex_μ
      have hμ_top : (res g).maxGenEigenspace μ = ⊤ := hsplit g μ hμ_ne
      -- On finite-dimensional `W`, `maxGenEigenspace (res g) μ = genEigenspace (res g) μ (finrank F W)`!
      refine ⟨μ, fun u hu => ?_⟩
      have hmem : (⟨u, hu⟩ : W) ∈ (res g).genEigenspace μ (Module.finrank F W) := by
        rw [← Module.End.maxGenEigenspace_eq_genEigenspace_finrank, hμ_top]; trivial
      rw [Module.End.mem_genEigenspace] at hmem
      obtain ⟨l, hl_le, hl_ker⟩ := hmem
      have hle_nat : l ≤ Module.finrank F W := by exact_mod_cast hl_le
      have hnil_finrank : ((res g - μ • 1) ^ Module.finrank F W) ⟨u, hu⟩ = 0 := by
        rw [← Nat.sub_add_cancel hle_nat, pow_add, LinearMap.mul_apply,
          LinearMap.mem_ker.mp hl_ker, map_zero]
      have hpow_val : ∀ (k : ℕ) (w : W), (((res g - μ • 1) ^ k) w : V) = ((ρ g - μ • 1) ^ k) w.1 := by
        intro k
        induction k with
        | zero => intro w; rfl
        | succ k ihk =>
          intro w
          rw [pow_succ', pow_succ', LinearMap.mul_apply, LinearMap.mul_apply, ← ihk]
          rfl
      have := congr_arg Subtype.val hnil_finrank
      rwa [hpow_val (Module.finrank F W) ⟨u, hu⟩] at this

/-! ## Section 3: Bounded `L̄`-Span (Cantat–Regeta–Xie Core Orbit Argument) -/

/-- Bundled recursive tensor-power rings `Rpow Lbar RLbar k` (`Rpow 0 = Lbar`,
`Rpow (k + 1) = Rpow k ⊗[Lbar] (RLbar ⊗[Lbar] RLbar)`). -/
structure RpowPack (Lbar : Type) [CommRing Lbar] where
  carrier : Type
  commRing : CommRing carrier
  algebra : Algebra Lbar carrier

noncomputable def RpowPack.build (Lbar RLbar : Type) [CommRing Lbar] [CommRing RLbar]
    [Algebra Lbar RLbar] : ℕ → RpowPack Lbar
  | 0 => ⟨Lbar, inferInstance, Algebra.id Lbar⟩
  | k + 1 =>
    let prev := RpowPack.build Lbar RLbar k
    letI : CommRing prev.carrier := prev.commRing
    letI : Algebra Lbar prev.carrier := prev.algebra
    ⟨prev.carrier ⊗[Lbar] (RLbar ⊗[Lbar] RLbar), inferInstance, inferInstance⟩

abbrev Rpow (Lbar RLbar : Type) [CommRing Lbar] [CommRing RLbar] [Algebra Lbar RLbar] (k : ℕ) :
    Type :=
  (RpowPack.build Lbar RLbar k).carrier

noncomputable instance instCommRingRpow (Lbar RLbar : Type) [CommRing Lbar] [CommRing RLbar]
    [Algebra Lbar RLbar] (k : ℕ) : CommRing (Rpow Lbar RLbar k) :=
  (RpowPack.build Lbar RLbar k).commRing

noncomputable instance instAlgebraRpow (Lbar RLbar : Type) [CommRing Lbar] [CommRing RLbar]
    [Algebra Lbar RLbar] (k : ℕ) : Algebra Lbar (Rpow Lbar RLbar k) :=
  (RpowPack.build Lbar RLbar k).algebra

lemma isDomain_Rpow {Lbar RLbar : Type} [Field Lbar] [IsAlgClosed Lbar]
    [CommRing RLbar] [IsDomain RLbar] [Algebra Lbar RLbar] :
    ∀ k, IsDomain (Rpow Lbar RLbar k)
  | 0 => inferInstanceAs (IsDomain Lbar)
  | k + 1 => by
    haveI : IsDomain (Rpow Lbar RLbar k) := isDomain_Rpow k
    haveI : IsDomain (RLbar ⊗[Lbar] RLbar) := tensor_isDomain_of_algClosed
    exact tensor_isDomain_of_algClosed

private lemma finiteType_tensorProduct {F A B : Type} [CommRing F]
    [CommRing A] [Algebra F A] [Algebra.FiniteType F A]
    [CommRing B] [Algebra F B] [Algebra.FiniteType F B] :
    Algebra.FiniteType F (A ⊗[F] B) := by
  classical
  obtain ⟨sA, hsA⟩ := ‹Algebra.FiniteType F A›.out
  obtain ⟨sB, hsB⟩ := ‹Algebra.FiniteType F B›.out
  refine ⟨⟨sA.image (· ⊗ₜ[F] (1 : B)) ∪ sB.image ((1 : A) ⊗ₜ[F] ·), ?_⟩⟩
  rw [eq_top_iff]; intro t _
  induction t using TensorProduct.induction_on with
  | zero => exact Subalgebra.zero_mem _
  | tmul a b =>
    have ha : a ⊗ₜ[F] (1 : B) ∈ Algebra.adjoin F (↑(sA.image (· ⊗ₜ[F] (1 : B)) ∪ sB.image ((1 : A) ⊗ₜ[F] ·))) := by
      have ha' : a ∈ Algebra.adjoin F (sA : Set A) := by rw [hsA]; trivial
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha'
      · intro x hx
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
      · intro c; convert Subalgebra.algebraMap_mem _ c
      · intro x y _ _ hx hy; rw [TensorProduct.add_tmul]; exact Subalgebra.add_mem _ hx hy
      · intro x y _ _ hx hy
        rw [show (x * y) ⊗ₜ[F] (1 : B) = (x ⊗ₜ[F] (1 : B)) * (y ⊗ₜ[F] (1 : B)) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]]
        exact Subalgebra.mul_mem _ hx hy
    have hb : (1 : A) ⊗ₜ[F] b ∈ Algebra.adjoin F (↑(sA.image (· ⊗ₜ[F] (1 : B)) ∪ sB.image ((1 : A) ⊗ₜ[F] ·))) := by
      have hb' : b ∈ Algebra.adjoin F (sB : Set B) := by rw [hsB]; trivial
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb'
      · intro y hy
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))
      · intro c
        have hc : (1 : A) ⊗ₜ[F] (algebraMap F B c) = algebraMap F (A ⊗[F] B) c := by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
            ← Algebra.algebraMap_eq_smul_one]
        rw [hc]
        exact Subalgebra.algebraMap_mem _ c
      · intro x y _ _ hx hy; rw [TensorProduct.tmul_add]; exact Subalgebra.add_mem _ hx hy
      · intro x y _ _ hx hy
        rw [show (1 : A) ⊗ₜ[F] (x * y) = ((1 : A) ⊗ₜ[F] x) * ((1 : A) ⊗ₜ[F] y) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]]
        exact Subalgebra.mul_mem _ hx hy
    rw [show a ⊗ₜ[F] b = (a ⊗ₜ[F] (1 : B)) * ((1 : A) ⊗ₜ[F] b) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
    exact Subalgebra.mul_mem _ ha hb
  | add t₁ t₂ h₁ h₂ => exact Subalgebra.add_mem _ (h₁ trivial) (h₂ trivial)

lemma finiteType_Rpow {Lbar RLbar : Type} [Field Lbar]
    [CommRing RLbar] [Algebra Lbar RLbar] [Algebra.FiniteType Lbar RLbar] :
    ∀ k, Algebra.FiniteType Lbar (Rpow Lbar RLbar k)
  | 0 => Algebra.FiniteType.self Lbar
  | k + 1 => by
    haveI : Algebra.FiniteType Lbar (Rpow Lbar RLbar k) := finiteType_Rpow k
    haveI : Algebra.FiniteType Lbar (RLbar ⊗[Lbar] RLbar) := finiteType_tensorProduct
    exact finiteType_tensorProduct

private noncomputable def evRLbarDef {R Lbar : Type} [CommRing R] [Algebra ℂ R]
    [Field Lbar] [Algebra ℂ Lbar] (p : R →ₐ[ℂ] ℂ) : Lbar ⊗[ℂ] R →ₐ[Lbar] Lbar :=
  { toRingHom := (Algebra.TensorProduct.lift (AlgHom.id ℂ Lbar) ((Algebra.ofId ℂ Lbar).comp p)
      (fun _ _ => Commute.all _ _)).toRingHom
    commutes' := fun c => by simp }

private noncomputable def specALbarDef {Lbar ALbar RLbar : Type}
    [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar] [CommRing RLbar] [Algebra Lbar RLbar]
    (q : RLbar →ₐ[Lbar] Lbar) : ALbar ⊗[Lbar] RLbar →ₐ[Lbar] ALbar :=
  Algebra.TensorProduct.lift (AlgHom.id Lbar ALbar) ((Algebra.ofId Lbar ALbar).comp q)
    (fun _ _ => Commute.all _ _)

private lemma exists_common_eigenvector_of_comm_nilpotent
    {Lbar B G : Type} [Field Lbar] [AddCommGroup B] [Module Lbar B] [FiniteDimensional Lbar B]
    (hB_nontriv : Nontrivial B)
    (resB : G → Module.End Lbar B)
    (hresB_comm : ∀ g₁ g₂ : G, resB g₁ * resB g₂ = resB g₂ * resB g₁)
    (χ : G → Lbar)
    (hχ_nil : ∀ g : G, ∀ u : B, ((resB g - χ g • 1) ^ Module.finrank Lbar B) u = 0) :
    ∃ v : B, v ≠ 0 ∧ ∀ g : G, resB g v = χ g • v := by
  classical
  let m := Module.finrank Lbar B
  let P_sub : ℕ → Prop := fun k =>
    ∃ V : Submodule Lbar B, V ≠ ⊥ ∧ Module.finrank Lbar V = k ∧ ∀ g : G, ∀ v ∈ V, resB g v ∈ V
  haveI : DecidablePred P_sub := Classical.decPred P_sub
  have hexP : ∃ k, P_sub k := ⟨m, ⊤, top_ne_bot, by simp [m], fun _ _ _ => trivial⟩
  let k₀ := Nat.find hexP
  obtain ⟨V, hV_ne, hV_rank, hV_inv⟩ := Nat.find_spec hexP
  obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
  refine ⟨v, hv0, fun g => ?_⟩
  let K_g : Submodule Lbar B := V ⊓ LinearMap.ker (resB g - χ g • 1)
  have hKg_inv : ∀ h : G, ∀ w ∈ K_g, resB h w ∈ K_g := by
    rintro h w ⟨hwV, hwK⟩
    refine ⟨hV_inv h w hwV, ?_⟩
    change w ∈ LinearMap.ker (resB g - χ g • 1) at hwK
    change resB h w ∈ LinearMap.ker (resB g - χ g • 1)
    rw [LinearMap.mem_ker] at hwK ⊢
    have hc : (resB g - χ g • 1) * resB h = resB h * (resB g - χ g • 1) := by
      rw [sub_mul, mul_sub, hresB_comm g h]; simp [smul_mul_assoc, mul_smul_comm]
    change ((resB g - χ g • 1) * resB h) w = 0
    rw [hc]; change resB h ((resB g - χ g • 1) w) = 0; rw [hwK, map_zero]
  have hKg_ne : K_g ≠ ⊥ := by
    have hnil_v : ((resB g - χ g • 1) ^ m) v = 0 := hχ_nil g v
    let Q_j : ℕ → Prop := fun j => ((resB g - χ g • 1) ^ j) v = 0
    haveI : DecidablePred Q_j := Classical.decPred Q_j
    have hex_j : ∃ j, Q_j j := ⟨m, hnil_v⟩
    let j₀ := Nat.find hex_j
    have hj₀_pos : 0 < j₀ := by
      by_contra h0
      have hj0 : j₀ = 0 := Nat.eq_zero_of_not_pos h0
      have hspec : Q_j j₀ := Nat.find_spec hex_j
      dsimp only [Q_j] at hspec
      rw [hj0, pow_zero, LinearMap.one_apply] at hspec
      exact hv0 hspec
    let w := ((resB g - χ g • 1) ^ (j₀ - 1)) v
    have hw_ne : w ≠ 0 := Nat.find_min hex_j (Nat.sub_lt hj₀_pos Nat.one_pos)
    have hw_V : w ∈ V := by
      have hpow_V : ∀ k : ℕ, ((resB g - χ g • 1) ^ k) v ∈ V := by
        intro k; induction k with
        | zero => simpa using hvV
        | succ k ihk =>
          rw [pow_succ', LinearMap.mul_apply]
          exact Submodule.sub_mem V (hV_inv g _ ihk) (Submodule.smul_mem V _ ihk)
      exact hpow_V (j₀ - 1)
    have hw_K : w ∈ LinearMap.ker (resB g - χ g • 1) := by
      rw [LinearMap.mem_ker]
      change ((resB g - χ g • 1) * (resB g - χ g • 1) ^ (j₀ - 1)) v = 0
      rw [← pow_succ', Nat.sub_add_cancel hj₀_pos]
      exact Nat.find_spec hex_j
    intro hbot
    have hmem : w ∈ (⊥ : Submodule Lbar B) := hbot ▸ ⟨hw_V, hw_K⟩
    exact hw_ne ((Submodule.mem_bot Lbar).mp hmem)
  have hKg_eq : K_g = V := by
    by_contra hlt_ne
    have hlt : K_g < V := lt_of_le_of_ne inf_le_left hlt_ne
    have hrank_lt : Module.finrank Lbar K_g < Nat.find hexP := by
      rw [← hV_rank]; exact Submodule.finrank_lt_finrank_of_lt hlt
    exact Nat.find_min hexP hrank_lt ⟨K_g, hKg_ne, rfl, hKg_inv⟩
  have hvK : v ∈ LinearMap.ker (resB g - χ g • 1) := (hKg_eq.symm ▸ hvV : v ∈ K_g).2
  rw [LinearMap.mem_ker] at hvK
  exact sub_eq_zero.mp hvK

private lemma chi_in_complex_of_block_action
    {A R Lbar ALbar B : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field Lbar] [IsAlgClosed Lbar] [Algebra ℂ Lbar]
    [CommRing ALbar] [Algebra Lbar ALbar] [Algebra ℂ ALbar] [IsScalarTower ℂ Lbar ALbar]
    [AddCommGroup B] [Module Lbar B] [FiniteDimensional Lbar B]
    (p₀ : R →ₐ[ℂ] ℂ) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A)) (hφ₀ : φ p₀ = 1)
    (actA : Subgroup.closure (Set.range φ) → ALbar ≃ₐ[Lbar] ALbar)
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] (Lbar ⊗[ℂ] R))
    (hΦ_Lbar_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
      specALbarDef (evRLbarDef p) (Φ_Lbar y) = actA ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ y)
    (hΦ_inv_Lbar_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
      specALbarDef (evRLbarDef p) (Φ_inv_Lbar y) =
        actA ⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ y)
    (hRLbar_dense : ∀ {V : Type} [AddCommGroup V] [Module Lbar V] (z : V ⊗[Lbar] (Lbar ⊗[ℂ] R)),
      (∀ p : R →ₐ[ℂ] ℂ,
        TensorProduct.lift ((LinearMap.lsmul Lbar V).comp (evRLbarDef p).toLinearMap).flip z = 0) →
      z = 0)
    (incB : B →ₗ[Lbar] ALbar) (hincB_inj : Function.Injective incB)
    (resB : Subgroup.closure (Set.range φ) → Module.End Lbar B)
    (hresB_inc : ∀ g (b : B), incB (resB g b) = actA g (incB b))
    (χ : Subgroup.closure (Set.range φ) → Lbar)
    (v_α : B) (hv_ne : v_α ≠ 0)
    (hv_eig : ∀ g, resB g v_α = χ g • v_α)
    (hχ_mul : ∀ g₁ g₂, χ (g₁ * g₂) = χ g₁ * χ g₂)
    (hχ_one : χ 1 = 1) :
    ∀ g : Subgroup.closure (Set.range φ), χ g ∈ Set.range (algebraMap ℂ Lbar) := by
  classical
  let G := Subgroup.closure (Set.range φ)
  let RLbar := Lbar ⊗[ℂ] R
  have hv_AL_ne : incB v_α ≠ 0 := fun h0 => hv_ne (hincB_inj (h0.trans (map_zero incB).symm))
  let bAL_vec := Basis.ofVectorSpace Lbar ALbar
  have hsupp : (bAL_vec.repr (incB v_α)).support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro h0; exact hv_AL_ne (bAL_vec.repr.injective (by simp [h0])))
  obtain ⟨idx0, hidx0⟩ := hsupp
  have hcv0 : bAL_vec.repr (incB v_α) idx0 ≠ 0 := Finsupp.mem_support_iff.mp hidx0
  let ℓ : ALbar →ₗ[Lbar] Lbar := (bAL_vec.repr (incB v_α) idx0)⁻¹ • (bAL_vec.coord idx0)
  have hℓ_v : ℓ (incB v_α) = 1 := by
    change (bAL_vec.repr (incB v_α) idx0)⁻¹ * bAL_vec.repr (incB v_α) idx0 = 1
    exact inv_mul_cancel₀ hcv0
  let mapℓ : ALbar ⊗[Lbar] RLbar →ₗ[Lbar] RLbar :=
    (TensorProduct.lid Lbar RLbar).toLinearMap.comp (TensorProduct.map ℓ (LinearMap.id : RLbar →ₗ[Lbar] RLbar))
  let u_val : RLbar := mapℓ (Φ_Lbar (incB v_α))
  let u_inv : RLbar := mapℓ (Φ_inv_Lbar (incB v_α))
  have hev_mapℓ : ∀ (p : R →ₐ[ℂ] ℂ) (z : ALbar ⊗[Lbar] RLbar),
      evRLbarDef p (mapℓ z) = ℓ (specALbarDef (evRLbarDef p) z) := by
    intro p z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul y s =>
      simp only [mapℓ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul, specALbarDef,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
        Algebra.ofId_apply, mul_comm y, ← Algebra.smul_def]
      rw [smul_eq_mul, smul_eq_mul, mul_comm]
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  have hu_spec : ∀ p : R →ₐ[ℂ] ℂ, evRLbarDef p u_val = χ ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ := by
    intro p
    rw [hev_mapℓ, hΦ_Lbar_spec]
    have h1 : actA ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ (incB v_α) =
        χ ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ • incB v_α := by
      rw [← hresB_inc, hv_eig ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩, map_smul]
    rw [h1, map_smul, hℓ_v, smul_eq_mul, mul_one]
  have hu_inv_spec : ∀ p : R →ₐ[ℂ] ℂ,
      evRLbarDef p u_inv = χ ⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ := by
    intro p
    rw [hev_mapℓ, hΦ_inv_Lbar_spec]
    have h1 : actA ⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ (incB v_α) =
        χ ⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ • incB v_α := by
      rw [← hresB_inc, hv_eig ⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩, map_smul]
    rw [h1, map_smul, hℓ_v, smul_eq_mul, mul_one]
  have huv1 : u_val * u_inv = 1 := by
    have hdiff0 : (1 : Lbar) ⊗ₜ[Lbar] (u_val * u_inv - 1) = 0 := by
      apply hRLbar_dense; intro p
      simp only [TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.lsmul_apply, smul_eq_mul, mul_one,
        map_sub, map_mul, map_one, hu_spec p, hu_inv_spec p, ← hχ_mul]
      have h1 : (⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ : G) *
          ⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ = 1 :=
        Subtype.ext (mul_inv_cancel (φ p))
      rw [h1, hχ_one, sub_self]
    have h1 := congr_arg (TensorProduct.lid Lbar RLbar) hdiff0
    rw [TensorProduct.lid_tmul, one_smul, (TensorProduct.lid Lbar RLbar).map_zero] at h1
    exact sub_eq_zero.mp h1
  let uUnit : (Lbar ⊗[ℂ] R)ˣ := ⟨u_val, u_inv, huv1, mul_comm u_val u_inv ▸ huv1⟩
  have hu₀ : Algebra.TensorProduct.lift (AlgHom.id ℂ Lbar) ((Algebra.ofId ℂ Lbar).comp p₀)
      (fun _ _ => Commute.all _ _) uUnit.1 = 1 := by
    change evRLbarDef p₀ u_val = 1
    rw [hu_spec p₀]
    have h1 : (⟨φ p₀, Subgroup.subset_closure ⟨p₀, rfl⟩⟩ : G) = 1 := Subtype.ext hφ₀
    rw [h1, hχ_one]
  obtain ⟨r_χ, hr_χ⟩ := rosenlicht_unit_tensor p₀ uUnit hu₀
  have hχ_gen : ∀ p : R →ₐ[ℂ] ℂ, χ ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ ∈ Set.range (algebraMap ℂ Lbar) := by
    intro p
    refine ⟨p r_χ, ?_⟩
    rw [← hu_spec p]
    change algebraMap ℂ Lbar (p r_χ) = evRLbarDef p uUnit.1
    rw [hr_χ]; simp [evRLbarDef, Algebra.ofId_apply]
  intro g
  rcases g with ⟨g, hg⟩
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨p, rfl⟩; exact hχ_gen p
  · exact ⟨1, by rw [map_one]; exact hχ_one.symm⟩
  · intro g₁ g₂ hg₁ hg₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    refine ⟨c₁ * c₂, ?_⟩
    rw [map_mul, hc₁, hc₂]
    exact (hχ_mul ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩).symm
  · intro g₁ hg₁ ⟨c₁, hc₁⟩
    refine ⟨c₁⁻¹, ?_⟩
    rw [map_inv₀, hc₁]
    have hmul := hχ_mul ⟨g₁, hg₁⟩ ⟨g₁⁻¹, G.inv_mem hg₁⟩
    have h1 : (⟨g₁, hg₁⟩ : G) * ⟨g₁⁻¹, G.inv_mem hg₁⟩ = 1 := Subtype.ext (mul_inv_cancel g₁)
    rw [h1, hχ_one] at hmul
    exact (eq_inv_of_mul_eq_one_right hmul.symm).symm

private lemma evalQ_finDim_bound
    {Lbar B : Type} [Field Lbar] [Algebra ℂ Lbar] [AddCommGroup B] [Module Lbar B]
    [Algebra ℂ (Module.End Lbar B)] [Algebra ℚ (Module.End Lbar B)]
    (M : Submodule ℂ (Module.End Lbar B))
    (hQ_eq_C : ∀ q : ℚ, algebraMap ℚ (Module.End Lbar B) q = algebraMap ℂ (Module.End Lbar B) (q : ℂ))
    (hM_fin : FiniteDimensional ℂ M) (P : Polynomial ℚ) :
    ∃ (M' : Submodule ℂ (Module.End Lbar B)), FiniteDimensional ℂ M' ∧
      ∀ T ∈ M, evalQ T P ∈ M' := by
  classical
  haveI : FiniteDimensional ℂ M := hM_fin
  let bM := Module.finBasis ℂ M
  let dM := Module.finrank ℂ M
  let prodSet (k : ℕ) : Set (Module.End Lbar B) :=
    Set.range (fun f : Fin k → Fin dM => (List.ofFn (fun t => (bM (f t) : Module.End Lbar B))).prod)
  let M' : Submodule ℂ (Module.End Lbar B) :=
    ⨆ k ∈ Finset.range (P.natDegree + 1), Submodule.span ℂ (prodSet k)
  have hM'_fin : FiniteDimensional ℂ M' := by
    have hfin : ∀ k ∈ Finset.range (P.natDegree + 1), FiniteDimensional ℂ (Submodule.span ℂ (prodSet k)) :=
      fun k _ => FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, FiniteDimensional ℂ (Submodule.span ℂ (prodSet k))) →
        FiniteDimensional ℂ (⨆ k ∈ s, Submodule.span ℂ (prodSet k) : Submodule ℂ (Module.End Lbar B)) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · intro _
        have hbot : (⨆ k ∈ (∅ : Finset ℕ), Submodule.span ℂ (prodSet k) : Submodule ℂ (Module.End Lbar B)) = ⊥ := by simp
        rw [hbot]; infer_instance
      · intro a s' _ ih h
        rw [Finset.iSup_insert]
        haveI := h a (Finset.mem_insert_self a s')
        haveI := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
        infer_instance
    exact hgen _ hfin
  refine ⟨M', hM'_fin, fun T hT => ?_⟩
  have hTk : ∀ k, T ^ k ∈ Submodule.span ℂ (prodSet k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      refine Submodule.subset_span ⟨Fin.elim0, ?_⟩; simp
    | succ k ihk =>
      have hmul_span : ∀ (i : Fin dM) (u : Module.End Lbar B), u ∈ Submodule.span ℂ (prodSet k) →
          (bM i : Module.End Lbar B) * u ∈ Submodule.span ℂ (prodSet (k + 1)) := by
        intro i u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨f, rfl⟩
          refine Submodule.subset_span ⟨Fin.cons i f, ?_⟩
          simp [List.ofFn_succ]
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
      have hT_exp : T = ∑ i : Fin dM, bM.repr ⟨T, hT⟩ i • (bM i : Module.End Lbar B) := by
        have h := congr_arg Subtype.val (bM.sum_repr ⟨T, hT⟩)
        simpa using h.symm
      have hstep : T ^ (k + 1) = (∑ i : Fin dM, bM.repr ⟨T, hT⟩ i • (bM i : Module.End Lbar B)) * T ^ k := by
        rw [pow_succ', ← hT_exp]
      rw [hstep, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (hmul_span i (T ^ k) ihk)
  rw [show evalQ T P = ∑ k ∈ Finset.range (P.natDegree + 1), algebraMap ℚ (Module.End Lbar B) (P.coeff k) * T ^ k by
    rw [evalQ, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_eq_sum_range]]
  refine Submodule.sum_mem M' fun k hk => ?_
  have hsmul : algebraMap ℚ (Module.End Lbar B) (P.coeff k) * T ^ k =
      ((P.coeff k : ℂ)) • T ^ k := by
    rw [Algebra.smul_def, hQ_eq_C]
  rw [hsmul]
  exact Submodule.smul_mem M' _ (Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk (hTk k)))

private lemma finC_gen_subspace
    {A R Lbar ALbar B : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field Lbar] [Algebra ℂ Lbar]
    [CommRing ALbar] [Algebra Lbar ALbar] [Algebra ℂ ALbar] [IsScalarTower ℂ Lbar ALbar]
    [AddCommGroup B] [Module Lbar B] [FiniteDimensional Lbar B]
    [Algebra ℂ (Module.End Lbar B)] [IsScalarTower ℂ Lbar (Module.End Lbar B)]
    (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A))
    (actA : Subgroup.closure (Set.range φ) → ALbar ≃ₐ[Lbar] ALbar)
    (Φ_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] (Lbar ⊗[ℂ] R))
    (hΦ_Lbar_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
      specALbarDef (evRLbarDef p) (Φ_Lbar y) = actA ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ y)
    (incB : B →ₗ[Lbar] ALbar) (hincB_inj : Function.Injective incB)
    (resB : Subgroup.closure (Set.range φ) → Module.End Lbar B)
    (hresB_inc : ∀ g (b : B), incB (resB g b) = actA g (incB b))
    (χ : Subgroup.closure (Set.range φ) → Lbar)
    (hχ_in_C : ∀ g, χ g ∈ Set.range (algebraMap ℂ Lbar)) :
    ∃ S_N : Submodule ℂ (Module.End Lbar B), FiniteDimensional ℂ S_N ∧
      ∀ p : R →ₐ[ℂ] ℂ,
        ((χ ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩)⁻¹ •
          resB ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ - 1) ∈ S_N := by
  classical
  let G := Subgroup.closure (Set.range φ)
  let RLbar := Lbar ⊗[ℂ] R
  let m := Module.finrank Lbar B
  let bB : Basis (Fin m) Lbar B := Module.finBasis Lbar B
  have hex_ℓ : ∀ i : Fin m, ∃ ℓ : ALbar →ₗ[Lbar] Lbar, ∀ u : B, ℓ (incB u) = bB.repr u i := by
    intro i
    let subB : Submodule Lbar ALbar := LinearMap.range incB
    let f_sub : subB →ₗ[Lbar] Lbar :=
      (bB.coord i).comp (LinearEquiv.ofInjective incB hincB_inj).symm.toLinearMap
    obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend f_sub
    refine ⟨ℓ, fun u => ?_⟩
    have h1 : ℓ (incB u) = f_sub ⟨incB u, ⟨u, rfl⟩⟩ := by
      simpa using LinearMap.congr_fun hℓ ⟨incB u, ⟨u, rfl⟩⟩
    have h2 : (LinearEquiv.ofInjective incB hincB_inj).symm ⟨incB u, ⟨u, rfl⟩⟩ = u :=
      (LinearEquiv.ofInjective incB hincB_inj).symm_apply_apply u
    rw [h1]
    change bB.repr ((LinearEquiv.ofInjective incB hincB_inj).symm ⟨incB u, ⟨u, rfl⟩⟩) i = bB.repr u i
    rw [h2]
  choose ℓB hℓB using hex_ℓ
  let mapℓB (i : Fin m) : ALbar ⊗[Lbar] RLbar →ₗ[Lbar] RLbar :=
    (TensorProduct.lid Lbar RLbar).toLinearMap.comp (TensorProduct.map (ℓB i) (LinearMap.id : RLbar →ₗ[Lbar] RLbar))
  let matR (i j : Fin m) : Lbar ⊗[ℂ] R := mapℓB i (Φ_Lbar (incB (bB j)))
  let bR_C := Basis.ofVectorSpace ℂ R
  let Eij (i j : Fin m) : Module.End Lbar B :=
    (LinearMap.toSpanSingleton Lbar B (bB i)).comp (bB.coord j)
  let gensRes : Finset (Module.End Lbar B) :=
    (Finset.univ : Finset (Fin m × Fin m)).biUnion fun ij =>
      (tensorCoordMap bR_C (matR ij.1 ij.2)).support.image fun k =>
        (tensorCoordMap bR_C (matR ij.1 ij.2) k) • Eij ij.1 ij.2
  let gensAll : Finset (Module.End Lbar B) := insert (1 : Module.End Lbar B) gensRes
  let S_N : Submodule ℂ (Module.End Lbar B) :=
    Submodule.span ℂ (gensAll : Set (Module.End Lbar B))
  refine ⟨S_N, FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet gensAll), fun p => ?_⟩
  let gp : G := ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩
  have hres_mem : resB gp ∈ S_N := by
    have hexpand : resB gp = ∑ ij : Fin m × Fin m, (evRLbarDef p (matR ij.1 ij.2)) • Eij ij.1 ij.2 := by
      apply bB.ext; intro j
      apply bB.repr.injective; ext i
      have h1 : bB.repr (resB gp (bB j)) i = evRLbarDef p (matR i j) := by
        have hℓ : bB.repr (resB gp (bB j)) i = ℓB i (actA gp (incB (bB j))) := by
          rw [← hresB_inc]; exact (hℓB i (resB gp (bB j))).symm
        rw [hℓ, ← hΦ_Lbar_spec p (incB (bB j))]
        clear hℓ
        have hcomm : ∀ z : ALbar ⊗[Lbar] RLbar,
            ℓB i (specALbarDef (evRLbarDef p) z) = evRLbarDef p (mapℓB i z) := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => rw [map_zero, map_zero, map_zero, map_zero]
          | tmul y s =>
            simp only [mapℓB, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
              LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul, specALbarDef,
              Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
              Algebra.ofId_apply, mul_comm y, ← Algebra.smul_def]
            rw [smul_eq_mul, smul_eq_mul, mul_comm]
          | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
        exact hcomm (Φ_Lbar (incB (bB j)))
      rw [h1]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (i, j)]
      · simp [Eij]
      · rintro ⟨i', j'⟩ _ hne
        have h0 : bB.repr (Eij i' j' (bB j)) i = 0 := by
          by_cases hj : j' = j
          · subst hj
            have hi : i' ≠ i := fun h => hne (by rw [h])
            simp [Eij, Basis.repr_self, Finsupp.single_eq_of_ne hi]
          · simp [Eij, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hj)]
        rw [h0, mul_zero]
      · intro h; exact (h (Finset.mem_univ (i, j))).elim
    rw [hexpand]
    refine Submodule.sum_mem S_N fun ij _ => ?_
    have hrec := tensorCoordMap_reconstruct bR_C (matR ij.1 ij.2)
    rw [← hrec, Finsupp.sum, map_sum, Finset.sum_smul]
    refine Submodule.sum_mem S_N fun k hk => ?_
    have hev_k : evRLbarDef p (tensorCoordMap bR_C (matR ij.1 ij.2) k ⊗ₜ[ℂ] bR_C k) =
        algebraMap ℂ Lbar (p (bR_C k)) * tensorCoordMap bR_C (matR ij.1 ij.2) k := by
      change tensorCoordMap bR_C (matR ij.1 ij.2) k * algebraMap ℂ Lbar (p (bR_C k)) = _
      rw [mul_comm]
    rw [hev_k, mul_smul, algebraMap_smul (R := ℂ) Lbar (p (bR_C k))]
    refine Submodule.smul_mem S_N (p (bR_C k)) (Submodule.subset_span (Finset.mem_coe.mpr ?_))
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨ij, Finset.mem_univ ij, Finset.mem_image_of_mem _ hk⟩)
  obtain ⟨c, hc⟩ := hχ_in_C gp
  have hcinv : (χ gp)⁻¹ = algebraMap ℂ Lbar c⁻¹ := by rw [map_inv₀, hc]
  have hsmul_eq : (χ gp)⁻¹ • resB gp = c⁻¹ • resB gp := by
    rw [hcinv, algebraMap_smul (R := ℂ) Lbar c⁻¹]
  show (χ gp)⁻¹ • resB gp - 1 ∈ S_N
  rw [hsmul_eq]
  exact Submodule.sub_mem S_N (Submodule.smul_mem S_N c⁻¹ hres_mem)
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))

private lemma finC_of_block_exp_log
    {A R Lbar ALbar B : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field Lbar] [Algebra ℂ Lbar]
    [CommRing ALbar] [Algebra Lbar ALbar] [Algebra ℂ ALbar] [IsScalarTower ℂ Lbar ALbar]
    [AddCommGroup B] [Module Lbar B] [FiniteDimensional Lbar B]
    [Algebra ℚ (Module.End Lbar B)] [Algebra ℂ (Module.End Lbar B)] [IsScalarTower ℂ Lbar (Module.End Lbar B)]
    (hQ_eq_C : ∀ q : ℚ, algebraMap ℚ (Module.End Lbar B) q = algebraMap ℂ (Module.End Lbar B) (q : ℂ))
    (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A))
    (actA : Subgroup.closure (Set.range φ) → ALbar ≃ₐ[Lbar] ALbar)
    (Φ_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] (Lbar ⊗[ℂ] R))
    (hΦ_Lbar_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
      specALbarDef (evRLbarDef p) (Φ_Lbar y) = actA ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ y)
    (incB : B →ₗ[Lbar] ALbar) (hincB_inj : Function.Injective incB)
    (resB : Subgroup.closure (Set.range φ) → Module.End Lbar B)
    (hresB_inc : ∀ g (b : B), incB (resB g b) = actA g (incB b))
    (hresB_mul : ∀ g₁ g₂, resB (g₁ * g₂) = resB g₁ * resB g₂)
    (hresB_comm : ∀ g₁ g₂, resB g₁ * resB g₂ = resB g₂ * resB g₁)
    (hm_pos : 1 ≤ Module.finrank Lbar B)
    (χ : Subgroup.closure (Set.range φ) → Lbar)
    (hχ_mul : ∀ g₁ g₂, χ (g₁ * g₂) = χ g₁ * χ g₂)
    (hχ_ne0 : ∀ g, χ g ≠ 0)
    (hχ_in_C : ∀ g, χ g ∈ Set.range (algebraMap ℂ Lbar))
    (hχ_nil : ∀ g (u : B), ((resB g - χ g • 1) ^ Module.finrank Lbar B) u = 0) :
    ∃ (s : Finset (Module.End Lbar B)),
      ∀ g : Subgroup.closure (Set.range φ), ∃ c : Module.End Lbar B → ℂ,
        resB g = ∑ T ∈ s, (algebraMap ℂ Lbar (c T)) • T := by
  classical
  let G := Subgroup.closure (Set.range φ)
  let m := Module.finrank Lbar B
  let N (g : G) : Module.End Lbar B := (χ g)⁻¹ • resB g - 1
  have hN_pow : ∀ g : G, N g ^ m = 0 := by
    intro g
    have hrew : N g = (χ g)⁻¹ • (resB g - χ g • 1) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (hχ_ne0 g), one_smul]
    rw [hrew, smul_pow]
    ext u
    change ((χ g)⁻¹ ^ m • ((resB g - χ g • 1) ^ m)) u = 0
    rw [LinearMap.smul_apply, hχ_nil g u, smul_zero]
  have hN_mul : ∀ g₁ g₂ : G, N (g₁ * g₂) = N g₁ + N g₂ + N g₁ * N g₂ := by
    intro g₁ g₂
    simp only [N, hχ_mul, mul_inv, hresB_mul]
    rw [sub_mul, mul_sub, mul_sub]
    simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
    conv_rhs => rw [mul_comm (χ g₂)⁻¹ (χ g₁)⁻¹]
    abel
  have hN_comm : ∀ g₁ g₂ : G, Commute (N g₁) (N g₂) := fun g₁ g₂ => by
    show N g₁ * N g₂ = N g₂ * N g₁
    simp only [N, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    rw [hresB_comm g₁ g₂]
    conv_lhs => rw [mul_comm (χ g₂)⁻¹ (χ g₁)⁻¹]
    abel
  let L_op (g : G) : Module.End Lbar B := evalQ (N g) (logPoly m)
  have hL_mul : ∀ g₁ g₂ : G, L_op (g₁ * g₂) = L_op g₁ + L_op g₂ := fun g₁ g₂ => by
    dsimp only [L_op]
    rw [hN_mul g₁ g₂]
    exact evalQ_logPoly_mul_of_comm hm_pos (hN_comm g₁ g₂) (hN_pow g₁) (hN_pow g₂)
      (by rw [← hN_mul g₁ g₂]; exact hN_pow (g₁ * g₂))
  have hL_one : L_op 1 = 0 := by
    have h1 := hL_mul 1 1; rw [mul_one] at h1; exact self_eq_add_left.mp h1
  have hL_inv : ∀ g : G, L_op g⁻¹ = -L_op g := fun g => by
    have h1 := hL_mul g g⁻¹; rw [mul_inv_cancel, hL_one] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have hExp_L : ∀ g : G, evalQ (L_op g) (expPoly m) = (χ g)⁻¹ • resB g := fun g => by
    rw [evalQ_expPoly_logPoly hm_pos (hN_pow g)]
    exact add_sub_cancel 1 ((χ g)⁻¹ • resB g)
  obtain ⟨S_N, hSN_fin, hN_gen_mem⟩ :=
    finC_gen_subspace φ actA Φ_Lbar hΦ_Lbar_spec incB hincB_inj resB hresB_inc χ hχ_in_C
  obtain ⟨E_α, hE_fin, hE_mem⟩ := evalQ_finDim_bound S_N hQ_eq_C hSN_fin (logPoly m)
  have hL_all_mem : ∀ g : G, L_op g ∈ E_α := by
    intro g; rcases g with ⟨g, hg⟩
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨p, rfl⟩; exact hE_mem _ (hN_gen_mem p)
    · rw [show (⟨1, G.one_mem⟩ : G) = 1 from rfl, hL_one]; exact Submodule.zero_mem E_α
    · intro g₁ g₂ hg₁ hg₂ ih₁ ih₂
      have heq : (⟨g₁ * g₂, G.mul_mem hg₁ hg₂⟩ : G) = ⟨g₁, hg₁⟩ * ⟨g₂, hg₂⟩ := rfl
      rw [heq, hL_mul]; exact Submodule.add_mem E_α ih₁ ih₂
    · intro g₁ hg₁ ih₁
      have heq : (⟨g₁⁻¹, G.inv_mem hg₁⟩ : G) = (⟨g₁, hg₁⟩ : G)⁻¹ := rfl
      rw [heq, hL_inv]; exact Submodule.neg_mem E_α ih₁
  obtain ⟨F_α, hF_fin, hF_mem⟩ := evalQ_finDim_bound E_α hQ_eq_C hE_fin (expPoly m)
  have hres_F : ∀ g : G, resB g ∈ F_α := fun g => by
    obtain ⟨c, hc⟩ := hχ_in_C g
    have hexp_mem : (χ g)⁻¹ • resB g ∈ F_α := by
      rw [← hExp_L g]; exact hF_mem (L_op g) (hL_all_mem g)
    have hres_eq : resB g = c • ((χ g)⁻¹ • resB g) := by
      rw [← algebraMap_smul (R := ℂ) Lbar c, hc, smul_smul, mul_inv_cancel₀ (hχ_ne0 g), one_smul]
    rw [hres_eq]
    exact Submodule.smul_mem F_α c hexp_mem
  haveI : FiniteDimensional ℂ F_α := hF_fin
  let bF := Module.finBasis ℂ F_α
  let f_bF : Fin (Module.finrank ℂ F_α) → Module.End Lbar B := fun i => (bF i : Module.End Lbar B)
  have hf_inj : Function.Injective f_bF := fun i j h => bF.injective (Subtype.ext h)
  let s : Finset (Module.End Lbar B) := Finset.univ.image f_bF
  refine ⟨s, fun g => ?_⟩
  let c : Module.End Lbar B → ℂ := fun T =>
    if h : ∃ i, f_bF i = T then bF.repr ⟨resB g, hres_F g⟩ h.choose else 0
  refine ⟨c, ?_⟩
  rw [Finset.sum_image (fun i _ j _ h => hf_inj h)]
  have hrep : resB g = ∑ i : Fin (Module.finrank ℂ F_α), (bF.repr ⟨resB g, hres_F g⟩ i) • f_bF i := by
    have h := congr_arg Subtype.val (bF.sum_repr ⟨resB g, hres_F g⟩)
    simpa [f_bF] using h.symm
  rw [hrep]
  apply Finset.sum_congr rfl; intro i _
  have hex : ∃ j, f_bF j = f_bF i := ⟨i, rfl⟩
  simp only [c, hex, ↓reduceDIte, hf_inj hex.choose_spec, algebraMap_smul (R := ℂ) Lbar]

private lemma finC_of_block_action
    {A R Lbar ALbar B : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field Lbar] [IsAlgClosed Lbar] [Algebra ℂ Lbar]
    [CommRing ALbar] [Algebra Lbar ALbar] [Algebra ℂ ALbar] [IsScalarTower ℂ Lbar ALbar]
    [AddCommGroup B] [Module Lbar B] [FiniteDimensional Lbar B]
    (p₀ : R →ₐ[ℂ] ℂ) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A)) (hφ₀ : φ p₀ = 1)
    (hG_comm : ∀ g₁ ∈ Subgroup.closure (Set.range φ), ∀ g₂ ∈ Subgroup.closure (Set.range φ), g₁ * g₂ = g₂ * g₁)
    (actA : Subgroup.closure (Set.range φ) → ALbar ≃ₐ[Lbar] ALbar)
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] (Lbar ⊗[ℂ] R))
    (hΦ_Lbar_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
      specALbarDef (evRLbarDef p) (Φ_Lbar y) = actA ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ y)
    (hΦ_inv_Lbar_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
      specALbarDef (evRLbarDef p) (Φ_inv_Lbar y) =
        actA ⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ y)
    (hRLbar_dense : ∀ {V : Type} [AddCommGroup V] [Module Lbar V] (z : V ⊗[Lbar] (Lbar ⊗[ℂ] R)),
      (∀ p : R →ₐ[ℂ] ℂ,
        TensorProduct.lift ((LinearMap.lsmul Lbar V).comp (evRLbarDef p).toLinearMap).flip z = 0) →
      z = 0)
    (hB_nontriv : Nontrivial B)
    (incB : B →ₗ[Lbar] ALbar) (hincB_inj : Function.Injective incB)
    (resB : Subgroup.closure (Set.range φ) → Module.End Lbar B)
    (hresB_inc : ∀ g (b : B), incB (resB g b) = actA g (incB b))
    (hresB_mul : ∀ g₁ g₂, resB (g₁ * g₂) = resB g₁ * resB g₂)
    (hresB_one : resB 1 = 1)
    (hB_nil : ∀ g, ∃ c : Lbar, ∀ u : B, ((resB g - c • 1) ^ Module.finrank Lbar B) u = 0) :
    ∃ (s : Finset (Module.End Lbar B)),
      ∀ g : Subgroup.closure (Set.range φ), ∃ c : Module.End Lbar B → ℂ,
        resB g = ∑ T ∈ s, (algebraMap ℂ Lbar (c T)) • T := by
  classical
  let G := Subgroup.closure (Set.range φ)
  have hresB_comm : ∀ g₁ g₂ : G, resB g₁ * resB g₂ = resB g₂ * resB g₁ := fun g₁ g₂ => by
    rw [← hresB_mul, ← hresB_mul, show g₁ * g₂ = g₂ * g₁ from Subtype.ext (hG_comm g₁.1 g₁.2 g₂.1 g₂.2)]
  have hm_pos : 1 ≤ Module.finrank Lbar B := Module.finrank_pos
  choose χ hχ_nil using hB_nil
  obtain ⟨v_α, hv_ne, hv_eig⟩ :=
    exists_common_eigenvector_of_comm_nilpotent hB_nontriv resB hresB_comm χ hχ_nil
  have hχ_mul : ∀ g₁ g₂ : G, χ (g₁ * g₂) = χ g₁ * χ g₂ := fun g₁ g₂ => by
    have h1 := hv_eig (g₁ * g₂)
    rw [hresB_mul, LinearMap.mul_apply, hv_eig g₂, map_smul, hv_eig g₁, smul_smul, mul_comm] at h1
    have h0 : (χ (g₁ * g₂) - χ g₁ * χ g₂) • v_α = 0 := by rw [sub_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv_ne)
  have hχ_one : χ 1 = 1 := by
    have h1 := hv_eig 1
    rw [hresB_one, LinearMap.one_apply] at h1
    have h0 : (χ 1 - 1) • v_α = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv_ne)
  have hχ_ne0 : ∀ g : G, χ g ≠ 0 := fun g h0 => by
    have h1 := hχ_mul g g⁻¹
    rw [mul_inv_cancel, hχ_one, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hχ_in_C : ∀ g : G, χ g ∈ Set.range (algebraMap ℂ Lbar) :=
    chi_in_complex_of_block_action p₀ φ hφ₀ actA Φ_Lbar Φ_inv_Lbar hΦ_Lbar_spec hΦ_inv_Lbar_spec
      hRLbar_dense incB hincB_inj resB hresB_inc χ v_α hv_ne hv_eig hχ_mul hχ_one
  letI : Algebra ℚ (Module.End Lbar B) :=
    { algebraMap := (algebraMap Lbar (Module.End Lbar B)).comp ((algebraMap ℂ Lbar).comp (algebraMap ℚ ℂ))
      smul := fun q T => (algebraMap ℂ Lbar (q : ℂ)) • T
      commutes' := fun q T => Algebra.commutes (algebraMap ℂ Lbar (q : ℂ)) T
      smul_def' := fun q T => Algebra.smul_def (R := Lbar) (A := Module.End Lbar B) (algebraMap ℂ Lbar (q : ℂ)) T }
  letI : Algebra ℂ (Module.End Lbar B) :=
    { algebraMap := (algebraMap Lbar (Module.End Lbar B)).comp (algebraMap ℂ Lbar)
      smul := fun c T => (algebraMap ℂ Lbar c) • T
      commutes' := fun c T => Algebra.commutes (algebraMap ℂ Lbar c) T
      smul_def' := fun c T => Algebra.smul_def (R := Lbar) (A := Module.End Lbar B) (algebraMap ℂ Lbar c) T }
  haveI : IsScalarTower ℂ Lbar (Module.End Lbar B) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact finC_of_block_exp_log (fun _ => rfl) φ actA Φ_Lbar hΦ_Lbar_spec incB hincB_inj
    resB hresB_inc hresB_mul hresB_comm hm_pos χ hχ_mul hχ_ne0 hχ_in_C hχ_nil

/-- Given an irreducible family `(R, p₀, Φ, Φ_inv, φ)` in an abelian subgroup `H ≤ Aut_ℂ(A)`,
there exists a finite-dimensional `G`-invariant `ℂ`-subspace `W ⊆ A` generating `A`! -/
private lemma rlbar_dense {R Lbar : Type}
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field Lbar] [IsAlgClosed Lbar] [Algebra ℂ Lbar]
    {V : Type} [AddCommGroup V] [Module Lbar V] (z : V ⊗[Lbar] (Lbar ⊗[ℂ] R))
    (hz : ∀ p : R →ₐ[ℂ] ℂ,
      TensorProduct.lift ((LinearMap.lsmul Lbar V).comp (evRLbarDef p).toLinearMap).flip z = 0) :
    z = 0 := by
  classical
  let RLbar := Lbar ⊗[ℂ] R
  let evRLbar := fun (p : R →ₐ[ℂ] ℂ) => evRLbarDef (Lbar := Lbar) p
  let bV := Basis.ofVectorSpace Lbar V
  let bLbar := Basis.ofVectorSpace ℂ Lbar
  apply (TensorProduct.comm Lbar V RLbar).injective
  apply tensorCoordMap_injective bV
  ext α
  have hev0 : ∀ p : R →ₐ[ℂ] ℂ, evRLbar p (tensorCoordMap bV ((TensorProduct.comm Lbar V RLbar) z) α) = 0 := by
    intro p
    have h1 : bV.repr (TensorProduct.lift ((LinearMap.lsmul Lbar V).comp (evRLbar p).toLinearMap).flip z) α =
        evRLbar p (tensorCoordMap bV ((TensorProduct.comm Lbar V RLbar) z) α) := by
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul v s =>
        simp only [TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.comp_apply,
          AlgHom.toLinearMap_apply, LinearMap.lsmul_apply, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, TensorProduct.comm_tmul, tensorCoordMap_tmul_apply]
        rw [mul_comm]
      | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
    rw [hz p, map_zero] at h1; exact h1.symm
  let rα := tensorCoordMap bV ((TensorProduct.comm Lbar V RLbar) z) α
  apply (TensorProduct.comm ℂ Lbar R).injective
  apply tensorCoordMap_injective bLbar
  ext β
  by_contra hne
  obtain ⟨p, hp⟩ := nullstellensatz_domain (F := ℂ) (b := tensorCoordMap bLbar ((TensorProduct.comm ℂ Lbar R) rα) β) hne
  have h2 : bLbar.repr (evRLbar p rα) β = p (tensorCoordMap bLbar ((TensorProduct.comm ℂ Lbar R) rα) β) := by
    clear hev0 hne hp
    induction rα using TensorProduct.induction_on with
    | zero => simp
    | tmul c r' =>
      change bLbar.repr (c * algebraMap ℂ Lbar (p r')) β = p (tensorCoordMap bLbar (r' ⊗ₜ[ℂ] c) β)
      rw [tensorCoordMap_tmul_apply, mul_comm, ← Algebra.smul_def, map_smul, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [hev0 p, map_zero] at h2
  exact hp h2.symm

private noncomputable def orbitStep1 {Lbar ALbar RLbar : Type}
    [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar] [CommRing RLbar] [Algebra Lbar RLbar]
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar) :
    ALbar →ₐ[Lbar] ALbar ⊗[Lbar] (RLbar ⊗[Lbar] RLbar) :=
  (Algebra.TensorProduct.assoc Lbar ALbar RLbar RLbar).toAlgHom.comp
    ((Algebra.TensorProduct.map Φ_inv_Lbar (AlgHom.id Lbar RLbar)).comp Φ_Lbar)

private noncomputable def orbitMu {Lbar ALbar RLbar : Type}
    [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar] [CommRing RLbar] [Algebra Lbar RLbar]
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar) :
    ∀ k, ALbar →ₐ[Lbar] ALbar ⊗[Lbar] Rpow Lbar RLbar k :=
  Nat.rec
    (Algebra.TensorProduct.includeLeft : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] Lbar)
    (fun k μk =>
      (Algebra.TensorProduct.assoc Lbar ALbar (Rpow Lbar RLbar k) (RLbar ⊗[Lbar] RLbar)).toAlgHom.comp
        ((Algebra.TensorProduct.map μk (AlgHom.id Lbar (RLbar ⊗[Lbar] RLbar))).comp
          (orbitStep1 Φ_Lbar Φ_inv_Lbar)))

private noncomputable def orbitBasePt {Lbar RLbar : Type}
    [Field Lbar] [CommRing RLbar] [Algebra Lbar RLbar]
    (q₀ : RLbar →ₐ[Lbar] Lbar) :
    ∀ k, Rpow Lbar RLbar k →ₐ[Lbar] Lbar :=
  Nat.rec (AlgHom.id Lbar Lbar)
    (fun _ bk =>
      Algebra.TensorProduct.lift bk
        (Algebra.TensorProduct.lift q₀ q₀ (fun _ _ => Commute.all _ _))
        (fun _ _ => Commute.all _ _))

private noncomputable def orbitSpecPow {Lbar ALbar RLbar : Type}
    [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar] [CommRing RLbar] [Algebra Lbar RLbar]
    (k : ℕ) (w : Rpow Lbar RLbar k →ₐ[Lbar] Lbar) :
    ALbar ⊗[Lbar] Rpow Lbar RLbar k →ₐ[Lbar] ALbar :=
  Algebra.TensorProduct.lift (AlgHom.id Lbar ALbar) ((Algebra.ofId Lbar ALbar).comp w)
    (fun _ _ => Commute.all _ _)

private lemma specALbar_map_left
    {Lbar ALbar RLbar : Type} [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar]
    [CommRing RLbar] [Algebra Lbar RLbar]
    (q : RLbar →ₐ[Lbar] Lbar) (e : ALbar ≃ₐ[Lbar] ALbar) (z : ALbar ⊗[Lbar] RLbar) :
    specALbarDef q (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id Lbar RLbar) z) =
      e (specALbarDef q z) := by
  have hcomp : (specALbarDef q).comp (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id Lbar RLbar)) =
      e.toAlgHom.comp (specALbarDef q) := by
    apply Algebra.TensorProduct.ext'; intro y' s
    simp only [AlgHom.comp_apply, specALbarDef, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
      Algebra.ofId_apply, map_mul, e.commutes]
  exact AlgHom.congr_fun hcomp z

private lemma specALbar_eq_lift
    {Lbar ALbar RLbar : Type} [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar]
    [CommRing RLbar] [Algebra Lbar RLbar]
    (q : RLbar →ₐ[Lbar] Lbar) (z : ALbar ⊗[Lbar] RLbar) :
    specALbarDef q z = TensorProduct.lift ((LinearMap.lsmul Lbar ALbar).comp q.toLinearMap).flip z := by
  have hlin : (specALbarDef q).toLinearMap =
      TensorProduct.lift ((LinearMap.lsmul Lbar ALbar).comp q.toLinearMap).flip := by
    apply TensorProduct.ext'; intro y s
    simp only [AlgHom.toLinearMap_apply, specALbarDef, Algebra.TensorProduct.lift_tmul,
      AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply, TensorProduct.lift.tmul,
      LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.lsmul_apply, Algebra.smul_def, mul_comm]
  exact LinearMap.congr_fun hlin z

private lemma baseChange_one_Phi
    {A R Lbar ALbar G : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field Lbar] [IsAlgClosed Lbar] [Algebra ℂ Lbar]
    [CommRing ALbar] [IsDomain ALbar] [Algebra Lbar ALbar] [Algebra ℂ ALbar] [IsScalarTower ℂ Lbar ALbar]
    [Group G]
    (Φ : A →ₐ[ℂ] A ⊗[ℂ] R) (ψ : (R →ₐ[ℂ] ℂ) → G) (toAut : G → (A ≃ₐ[ℂ] A))
    (hΦ_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ a) = toAut (ψ p) a)
    (iotaALbar : A →ₐ[ℂ] ALbar)
    (embAL : Lbar ⊗[ℂ] A →ₐ[Lbar] ALbar)
    (hembAL_tmul : ∀ c a, embAL (c ⊗ₜ[ℂ] a) = algebraMap Lbar ALbar c * iotaALbar a)
    (hembAL_surj : Function.Surjective embAL)
    (actA : G → ALbar ≃ₐ[Lbar] ALbar)
    (hactA_iota : ∀ (g : G) (a : A), actA g (iotaALbar a) = iotaALbar (toAut g a))
    (hactA_comm : ∀ g₁ g₂ : G, actA g₁ * actA g₂ = actA g₂ * actA g₁) :
    ∃ Φ_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] (Lbar ⊗[ℂ] R),
      (∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar), specALbarDef (evRLbarDef p) (Φ_Lbar y) = actA (ψ p) y) ∧
      (∀ (g : G) (y : ALbar),
        Φ_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar (Lbar ⊗[ℂ] R)) (Φ_Lbar y)) := by
  classical
  let RLbar := Lbar ⊗[ℂ] R
  let evRLbar := fun (p : R →ₐ[ℂ] ℂ) => evRLbarDef (Lbar := Lbar) p
  let specALbar := fun (q : RLbar →ₐ[Lbar] Lbar) => specALbarDef (ALbar := ALbar) q
  let toAR : A ⊗[ℂ] R →ₐ[ℂ] ALbar ⊗[Lbar] RLbar :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := ALbar) (B := RLbar)).restrictScalars ℂ |>.comp iotaALbar)
      ((Algebra.TensorProduct.includeRight (R := Lbar) (A := ALbar) (B := RLbar)).restrictScalars ℂ |>.comp
        (Algebra.TensorProduct.includeRight (R := ℂ) (A := Lbar) (B := R)))
      (fun _ _ => Commute.all _ _)
  let rawΦ : Lbar ⊗[ℂ] A →ₐ[Lbar] ALbar ⊗[Lbar] RLbar :=
    { toRingHom := (Algebra.TensorProduct.lift
        ((Algebra.ofId Lbar (ALbar ⊗[Lbar] RLbar)).restrictScalars ℂ)
        (toAR.comp Φ) (fun _ _ => Commute.all _ _)).toRingHom
      commutes' := fun c => by simp [Algebra.ofId_apply, Algebra.TensorProduct.algebraMap_apply] }
  have hev_incR : ∀ (p : R →ₐ[ℂ] ℂ) (r' : R),
      evRLbar p ((1 : Lbar) ⊗ₜ[ℂ] r') = algebraMap ℂ Lbar (p r') := fun p r' => by
    simp [evRLbar, evRLbarDef, Algebra.ofId_apply]
  have htoAR_spec : ∀ (p : R →ₐ[ℂ] ℂ) (w : A ⊗[ℂ] R),
      specALbar (evRLbar p) (toAR w) =
        iotaALbar (Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _) w) := by
    intro p w
    have hcomp : ((specALbar (evRLbar p)).restrictScalars ℂ).comp toAR =
        iotaALbar.comp (Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
          (fun _ _ => Commute.all _ _)) := by
      apply Algebra.TensorProduct.ext'; intro a' r'
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, toAR, specALbar, specALbarDef,
        Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply, Algebra.ofId_apply,
        map_mul, map_one, one_mul, mul_one]
      change iotaALbar a' * algebraMap Lbar ALbar (evRLbar p ((1 : Lbar) ⊗ₜ[ℂ] r')) =
        iotaALbar a' * iotaALbar (algebraMap ℂ A (p r'))
      rw [hev_incR, ← IsScalarTower.algebraMap_apply ℂ Lbar ALbar, ← iotaALbar.commutes]
    exact AlgHom.congr_fun hcomp w
  have hrawΦ_spec : ∀ (p : R →ₐ[ℂ] ℂ) (t : Lbar ⊗[ℂ] A),
      specALbar (evRLbar p) (rawΦ t) = actA (ψ p) (embAL t) := by
    intro p t
    have hcomp : ((specALbar (evRLbar p)).comp rawΦ).restrictScalars ℂ =
        ((actA (ψ p)).toAlgHom.comp embAL).restrictScalars ℂ := by
      apply Algebra.TensorProduct.ext'; intro c a
      have h1 : specALbar (evRLbar p) (toAR (Φ a)) = iotaALbar (toAut (ψ p) a) := by
        rw [htoAR_spec, hΦ_spec p a]
      simp only [AlgHom.restrictScalars_apply, AlgHom.comp_apply, rawΦ, AlgHom.coe_mk,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
        Algebra.ofId_apply, hembAL_tmul, map_mul, (specALbar (evRLbar p)).commutes]
      change algebraMap Lbar ALbar c * specALbar (evRLbar p) (toAR (Φ a)) =
        actA (ψ p) (algebraMap Lbar ALbar c) * actA (ψ p) (iotaALbar a)
      rw [h1, (actA _).commutes, hactA_iota (ψ p) a]
    exact AlgHom.congr_fun hcomp t
  have hker_rawΦ : ∀ t ∈ RingHom.ker embAL.toRingHom, rawΦ t = 0 := by
    intro t ht; apply rlbar_dense; intro p
    have ht0 : embAL t = 0 := ht
    rw [← specALbar_eq_lift, hrawΦ_spec, ht0, map_zero]
  let eAL := Ideal.quotientKerAlgEquivOfSurjective hembAL_surj
  let Φ_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar :=
    (Ideal.Quotient.liftₐ (RingHom.ker embAL.toRingHom) rawΦ hker_rawΦ).comp eAL.symm.toAlgHom
  have hΦ_Lbar_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
      specALbar (evRLbar p) (Φ_Lbar y) = actA (ψ p) y := by
    intro p y; obtain ⟨t, rfl⟩ := hembAL_surj y
    have h1 : Φ_Lbar (embAL t) = rawΦ t := by
      have h2 : eAL.symm (embAL t) = Ideal.Quotient.mk (RingHom.ker embAL.toRingHom) t := by
        apply eAL.injective; rw [eAL.apply_symm_apply]; rfl
      show Ideal.Quotient.liftₐ _ rawΦ hker_rawΦ (eAL.symm (embAL t)) = _; rw [h2]; rfl
    rw [h1, hrawΦ_spec]
  have hΦ_comm_G : ∀ (g : G) (y : ALbar),
      Φ_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar RLbar) (Φ_Lbar y) := by
    intro g y; apply sub_eq_zero.mp; apply rlbar_dense; intro p
    rw [← specALbar_eq_lift, map_sub, hΦ_Lbar_spec, specALbar_map_left, hΦ_Lbar_spec]
    exact sub_eq_zero.mpr (AlgEquiv.congr_fun (hactA_comm (ψ p) g) y)
  exact ⟨Φ_Lbar, hΦ_Lbar_spec, hΦ_comm_G⟩

private lemma step3a_baseChange_Phi
    {A R Lbar ALbar : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field Lbar] [IsAlgClosed Lbar] [Algebra ℂ Lbar]
    [CommRing ALbar] [IsDomain ALbar] [Algebra Lbar ALbar] [Algebra ℂ ALbar] [IsScalarTower ℂ Lbar ALbar]
    (Φ Φ_inv : A →ₐ[ℂ] A ⊗[ℂ] R) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A))
    (hG_comm : ∀ g₁ ∈ Subgroup.closure (Set.range φ), ∀ g₂ ∈ Subgroup.closure (Set.range φ), g₁ * g₂ = g₂ * g₁)
    (hΦ_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ a) = φ p a)
    (hΦ_inv_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ_inv a) = (φ p)⁻¹ a)
    (iotaALbar : A →ₐ[ℂ] ALbar)
    (embAL : Lbar ⊗[ℂ] A →ₐ[Lbar] ALbar)
    (hembAL_tmul : ∀ c a, embAL (c ⊗ₜ[ℂ] a) = algebraMap Lbar ALbar c * iotaALbar a)
    (hembAL_surj : Function.Surjective embAL)
    (actA : Subgroup.closure (Set.range φ) → ALbar ≃ₐ[Lbar] ALbar)
    (hactA_iota : ∀ (g : Subgroup.closure (Set.range φ)) (a : A), actA g (iotaALbar a) = iotaALbar (g.1 a))
    (hactA_mul : ∀ g₁ g₂, actA (g₁ * g₂) = actA g₁ * actA g₂) :
    ∃ (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] (Lbar ⊗[ℂ] R)),
      (∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
        specALbarDef (evRLbarDef p) (Φ_Lbar y) = actA ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ y) ∧
      (∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
        specALbarDef (evRLbarDef p) (Φ_inv_Lbar y) =
          actA ⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ y) ∧
      (∀ (g : Subgroup.closure (Set.range φ)) (y : ALbar),
        Φ_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar (Lbar ⊗[ℂ] R)) (Φ_Lbar y)) ∧
      (∀ (g : Subgroup.closure (Set.range φ)) (y : ALbar),
        Φ_inv_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar (Lbar ⊗[ℂ] R)) (Φ_inv_Lbar y)) := by
  let G := Subgroup.closure (Set.range φ)
  have hactA_comm : ∀ g₁ g₂ : G, actA g₁ * actA g₂ = actA g₂ * actA g₁ := fun g₁ g₂ => by
    rw [← hactA_mul, ← hactA_mul, show g₁ * g₂ = g₂ * g₁ from Subtype.ext (hG_comm g₁.1 g₁.2 g₂.1 g₂.2)]
  obtain ⟨Φ_Lbar, h1, h3⟩ := baseChange_one_Phi Φ (fun p => (⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ : G))
    Subtype.val hΦ_spec iotaALbar embAL hembAL_tmul hembAL_surj actA hactA_iota hactA_comm
  obtain ⟨Φ_inv_Lbar, h2, h4⟩ := baseChange_one_Phi Φ_inv
    (fun p => (⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ : G))
    Subtype.val hΦ_inv_spec iotaALbar embAL hembAL_tmul hembAL_surj actA hactA_iota hactA_comm
  exact ⟨Φ_Lbar, Φ_inv_Lbar, h1, h2, h3, h4⟩

private lemma step3b_ext_cancel
    {R Lbar ALbar G : Type}
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field Lbar] [IsAlgClosed Lbar] [Algebra ℂ Lbar]
    [CommRing ALbar] [Algebra Lbar ALbar] [Group G]
    (actA : G → ALbar ≃ₐ[Lbar] ALbar)
    (hactA_mul : ∀ g₁ g₂, actA (g₁ * g₂) = actA g₁ * actA g₂)
    (hactA_one : actA 1 = 1)
    (ψ₁ ψ₂ : (R →ₐ[ℂ] ℂ) → G) (hψ_inv : ∀ p, ψ₁ p * ψ₂ p = 1)
    (Φ₁ Φ₂ : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] (Lbar ⊗[ℂ] R))
    (hΦ₁_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar), specALbarDef (evRLbarDef p) (Φ₁ y) = actA (ψ₁ p) y)
    (hΦ₂_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar), specALbarDef (evRLbarDef p) (Φ₂ y) = actA (ψ₂ p) y)
    (q : (Lbar ⊗[ℂ] R) →ₐ[Lbar] Lbar) :
    ((specALbarDef q).comp Φ₁).comp ((specALbarDef q).comp Φ₂) = AlgHom.id Lbar ALbar := by
  let Φ₁_ext : ALbar ⊗[Lbar] (Lbar ⊗[ℂ] R) →ₐ[Lbar] ALbar ⊗[Lbar] (Lbar ⊗[ℂ] R) :=
    Algebra.TensorProduct.lift Φ₁ Algebra.TensorProduct.includeRight (fun _ _ => Commute.all _ _)
  have hΦ₁_ext_tmul : ∀ (y' : ALbar) (s : Lbar ⊗[ℂ] R), Φ₁_ext (y' ⊗ₜ[Lbar] s) = Φ₁ y' * ((1 : ALbar) ⊗ₜ[Lbar] s) :=
    fun y' s => Algebra.TensorProduct.lift_tmul Φ₁ Algebra.TensorProduct.includeRight _ y' s
  have hcancel : ∀ y : ALbar, Φ₁_ext (Φ₂ y) = y ⊗ₜ[Lbar] (1 : Lbar ⊗[ℂ] R) := by
    intro y; apply sub_eq_zero.mp; apply rlbar_dense; intro p
    rw [← specALbar_eq_lift, map_sub]
    have hcomp : (specALbarDef (evRLbarDef p)).comp Φ₁_ext =
        (actA (ψ₁ p)).toAlgHom.comp (specALbarDef (evRLbarDef p)) := by
      apply Algebra.TensorProduct.ext'; intro y' s
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hΦ₁_ext_tmul, map_mul, hΦ₁_spec]
      simp only [specALbarDef, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
        AlgHom.comp_apply, Algebra.ofId_apply, one_mul, map_mul, AlgEquiv.toAlgHom_eq_coe,
        AlgHom.coe_coe, (actA _).commutes]
    change ((specALbarDef (evRLbarDef p)).comp Φ₁_ext) (Φ₂ y) - _ = 0
    rw [hcomp]
    change actA (ψ₁ p) (specALbarDef (evRLbarDef p) (Φ₂ y)) - _ = 0
    rw [hΦ₂_spec]
    have h1 : actA (ψ₁ p) (actA (ψ₂ p) y) = y := by
      change (actA (ψ₁ p) * actA (ψ₂ p)) y = y
      rw [← hactA_mul, hψ_inv p, hactA_one, AlgEquiv.one_apply]
    rw [h1]
    simp only [specALbarDef, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
      AlgHom.comp_apply, map_one, mul_one, sub_self]
  apply AlgHom.ext; intro y
  have hcomp : (specALbarDef q).comp Φ₁_ext = ((specALbarDef q).comp Φ₁).comp (specALbarDef q) := by
    apply Algebra.TensorProduct.ext'; intro y' s
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hΦ₁_ext_tmul, map_mul]
    rw [show specALbarDef q ((1 : ALbar) ⊗ₜ[Lbar] s) = algebraMap Lbar ALbar (q s) by
      simp [specALbarDef, Algebra.ofId_apply]]
    rw [show specALbarDef q (y' ⊗ₜ[Lbar] s) = y' * algebraMap Lbar ALbar (q s) by
      simp [specALbarDef, Algebra.ofId_apply]]
    rw [map_mul, Φ₁.commutes, map_mul, (specALbarDef q).commutes]
  change (((specALbarDef q).comp Φ₁).comp (specALbarDef q)) (Φ₂ y) = y
  rw [← hcomp, AlgHom.comp_apply, hcancel]
  simp [specALbarDef]

private lemma step3b_build_autQ
    {A R Lbar ALbar : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field Lbar] [IsAlgClosed Lbar] [Algebra ℂ Lbar]
    [CommRing ALbar] [Algebra Lbar ALbar]
    (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A))
    (actA : Subgroup.closure (Set.range φ) → ALbar ≃ₐ[Lbar] ALbar)
    (hactA_mul : ∀ g₁ g₂, actA (g₁ * g₂) = actA g₁ * actA g₂)
    (hactA_one : actA 1 = 1)
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] (Lbar ⊗[ℂ] R))
    (hΦ_Lbar_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
      specALbarDef (evRLbarDef p) (Φ_Lbar y) = actA ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ y)
    (hΦ_inv_Lbar_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
      specALbarDef (evRLbarDef p) (Φ_inv_Lbar y) =
        actA ⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ y)
    (hΦ_comm_G : ∀ (g : Subgroup.closure (Set.range φ)) (y : ALbar),
      Φ_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar (Lbar ⊗[ℂ] R)) (Φ_Lbar y)) :
    ∃ (autQ : ((Lbar ⊗[ℂ] R) →ₐ[Lbar] Lbar) → (ALbar ≃ₐ[Lbar] ALbar)),
      (∀ (q : (Lbar ⊗[ℂ] R) →ₐ[Lbar] Lbar) (y : ALbar), autQ q y = specALbarDef q (Φ_Lbar y)) ∧
      (∀ (q : (Lbar ⊗[ℂ] R) →ₐ[Lbar] Lbar) (y : ALbar), (autQ q)⁻¹ y = specALbarDef q (Φ_inv_Lbar y)) ∧
      (∀ (q : (Lbar ⊗[ℂ] R) →ₐ[Lbar] Lbar) (g : Subgroup.closure (Set.range φ)), autQ q * actA g = actA g * autQ q) ∧
      (∀ (q₁ q₂ : (Lbar ⊗[ℂ] R) →ₐ[Lbar] Lbar), autQ q₁ * autQ q₂ = autQ q₂ * autQ q₁) := by
  classical
  let G := Subgroup.closure (Set.range φ)
  let RLbar := Lbar ⊗[ℂ] R
  let autQ (q : RLbar →ₐ[Lbar] Lbar) : ALbar ≃ₐ[Lbar] ALbar :=
    AlgEquiv.ofAlgHom ((specALbarDef q).comp Φ_Lbar) ((specALbarDef q).comp Φ_inv_Lbar)
      (step3b_ext_cancel actA hactA_mul hactA_one
        (fun p => (⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ : G))
        (fun p => (⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ : G))
        (fun p => Subtype.ext (mul_inv_cancel (φ p)))
        Φ_Lbar Φ_inv_Lbar hΦ_Lbar_spec hΦ_inv_Lbar_spec q)
      (step3b_ext_cancel actA hactA_mul hactA_one
        (fun p => (⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ : G))
        (fun p => (⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ : G))
        (fun p => Subtype.ext (inv_mul_cancel (φ p)))
        Φ_inv_Lbar Φ_Lbar hΦ_inv_Lbar_spec hΦ_Lbar_spec q)
  have hautQ_comm_G : ∀ (q : RLbar →ₐ[Lbar] Lbar) (g : G), autQ q * actA g = actA g * autQ q := by
    intro q g; apply AlgEquiv.ext; intro y
    change specALbarDef q (Φ_Lbar (actA g y)) = actA g (specALbarDef q (Φ_Lbar y))
    rw [hΦ_comm_G g y, specALbar_map_left]
  have hautQ_comm : ∀ (q₁ q₂ : RLbar →ₐ[Lbar] Lbar), autQ q₁ * autQ q₂ = autQ q₂ * autQ q₁ := by
    intro q₁ q₂; apply AlgEquiv.ext; intro y
    have hΦ_comm_q₂ : Φ_Lbar (autQ q₂ y) =
        Algebra.TensorProduct.map (autQ q₂).toAlgHom (AlgHom.id Lbar RLbar) (Φ_Lbar y) := by
      apply sub_eq_zero.mp; apply rlbar_dense; intro p
      rw [← specALbar_eq_lift, map_sub, hΦ_Lbar_spec, specALbar_map_left, hΦ_Lbar_spec]
      exact sub_eq_zero.mpr (AlgEquiv.congr_fun (hautQ_comm_G q₂ ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩) y).symm
    change specALbarDef q₁ (Φ_Lbar (autQ q₂ y)) = autQ q₂ (specALbarDef q₁ (Φ_Lbar y))
    rw [hΦ_comm_q₂, specALbar_map_left]
  exact ⟨autQ, fun _ _ => rfl, fun _ _ => rfl, hautQ_comm_G, hautQ_comm⟩

private lemma step3_baseChange_PhiLbar
    {A R Lbar ALbar : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field Lbar] [IsAlgClosed Lbar] [Algebra ℂ Lbar]
    [CommRing ALbar] [IsDomain ALbar] [Algebra Lbar ALbar] [Algebra ℂ ALbar] [IsScalarTower ℂ Lbar ALbar]
    (Φ Φ_inv : A →ₐ[ℂ] A ⊗[ℂ] R) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A))
    (hG_comm : ∀ g₁ ∈ Subgroup.closure (Set.range φ), ∀ g₂ ∈ Subgroup.closure (Set.range φ), g₁ * g₂ = g₂ * g₁)
    (hΦ_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ a) = φ p a)
    (hΦ_inv_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ_inv a) = (φ p)⁻¹ a)
    (iotaALbar : A →ₐ[ℂ] ALbar)
    (embAL : Lbar ⊗[ℂ] A →ₐ[Lbar] ALbar)
    (hembAL_tmul : ∀ c a, embAL (c ⊗ₜ[ℂ] a) = algebraMap Lbar ALbar c * iotaALbar a)
    (hembAL_surj : Function.Surjective embAL)
    (actA : Subgroup.closure (Set.range φ) → ALbar ≃ₐ[Lbar] ALbar)
    (hactA_iota : ∀ (g : Subgroup.closure (Set.range φ)) (a : A), actA g (iotaALbar a) = iotaALbar (g.1 a))
    (hactA_mul : ∀ g₁ g₂, actA (g₁ * g₂) = actA g₁ * actA g₂)
    (hactA_one : actA 1 = 1) :
    ∃ (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] (Lbar ⊗[ℂ] R))
      (autQ : ((Lbar ⊗[ℂ] R) →ₐ[Lbar] Lbar) → (ALbar ≃ₐ[Lbar] ALbar)),
      (∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
        specALbarDef (evRLbarDef p) (Φ_Lbar y) = actA ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ y) ∧
      (∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
        specALbarDef (evRLbarDef p) (Φ_inv_Lbar y) =
          actA ⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ y) ∧
      (∀ (g : Subgroup.closure (Set.range φ)) (y : ALbar),
        Φ_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar (Lbar ⊗[ℂ] R)) (Φ_Lbar y)) ∧
      (∀ (g : Subgroup.closure (Set.range φ)) (y : ALbar),
        Φ_inv_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar (Lbar ⊗[ℂ] R)) (Φ_inv_Lbar y)) ∧
      (∀ (q : (Lbar ⊗[ℂ] R) →ₐ[Lbar] Lbar) (y : ALbar), autQ q y = specALbarDef q (Φ_Lbar y)) ∧
      (∀ (q : (Lbar ⊗[ℂ] R) →ₐ[Lbar] Lbar) (y : ALbar), (autQ q)⁻¹ y = specALbarDef q (Φ_inv_Lbar y)) ∧
      (∀ (q : (Lbar ⊗[ℂ] R) →ₐ[Lbar] Lbar) (g : Subgroup.closure (Set.range φ)), autQ q * actA g = actA g * autQ q) ∧
      (∀ (q₁ q₂ : (Lbar ⊗[ℂ] R) →ₐ[Lbar] Lbar), autQ q₁ * autQ q₂ = autQ q₂ * autQ q₁) := by
  obtain ⟨Φ_Lbar, Φ_inv_Lbar, h1, h2, h3, h4⟩ :=
    step3a_baseChange_Phi Φ Φ_inv φ hG_comm hΦ_spec hΦ_inv_spec iotaALbar embAL hembAL_tmul hembAL_surj actA hactA_iota hactA_mul
  obtain ⟨autQ, h5, h6, h7, h8⟩ :=
    step3b_build_autQ φ actA hactA_mul hactA_one Φ_Lbar Φ_inv_Lbar h1 h2 h3
  exact ⟨Φ_Lbar, Φ_inv_Lbar, autQ, h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma comp_specALbarDef
    {Lbar ALbar RLbar C : Type}
    [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar]
    [CommRing RLbar] [Algebra Lbar RLbar] [CommRing C] [Algebra Lbar C]
    (ψ : ALbar →ₐ[Lbar] C) (q : RLbar →ₐ[Lbar] Lbar) :
    ψ.comp (specALbarDef q) =
      Algebra.TensorProduct.lift ψ ((Algebra.ofId Lbar C).comp q) (fun _ _ => Commute.all _ _) := by
  apply Algebra.TensorProduct.ext'; intro a s
  simp only [AlgHom.comp_apply, specALbarDef, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
    Algebra.ofId_apply, map_mul, ψ.commutes]

private lemma lift_comp_map_id
    {Lbar A₁ A₂ B C : Type}
    [Field Lbar] [CommRing A₁] [Algebra Lbar A₁] [CommRing A₂] [Algebra Lbar A₂]
    [CommRing B] [Algebra Lbar B] [CommRing C] [Algebra Lbar C]
    (f : A₁ →ₐ[Lbar] A₂) (φ : A₂ →ₐ[Lbar] C) (ψ : B →ₐ[Lbar] C) :
    (Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _)).comp
      (Algebra.TensorProduct.map f (AlgHom.id Lbar B)) =
    Algebra.TensorProduct.lift (φ.comp f) ψ (fun _ _ => Commute.all _ _) := by
  apply Algebra.TensorProduct.ext'; intro a b; simp

private lemma lift_comp_assoc_spec
    {Lbar A RLbar C : Type}
    [Field Lbar] [CommRing A] [Algebra Lbar A]
    [CommRing RLbar] [Algebra Lbar RLbar] [CommRing C] [Algebra Lbar C]
    (φ : A →ₐ[Lbar] C) (q₁ q₂ : RLbar →ₐ[Lbar] Lbar) :
    (Algebra.TensorProduct.lift φ
      ((Algebra.ofId Lbar C).comp (Algebra.TensorProduct.lift q₁ q₂ (fun _ _ => Commute.all _ _)))
      (fun _ _ => Commute.all _ _)).comp
      (Algebra.TensorProduct.assoc Lbar A RLbar RLbar).toAlgHom =
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.lift φ ((Algebra.ofId Lbar C).comp q₁) (fun _ _ => Commute.all _ _))
      ((Algebra.ofId Lbar C).comp q₂) (fun _ _ => Commute.all _ _) := by
  apply Algebra.TensorProduct.ext'; intro u s₂
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a s₁ =>
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
      Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
      map_mul, mul_assoc]
  | add u₁ u₂ h₁ h₂ =>
    rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]

private lemma orbitSpecPow_succ_orbitMu
    {Lbar ALbar RLbar : Type}
    [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar]
    [CommRing RLbar] [Algebra Lbar RLbar]
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar)
    (k : ℕ) (w : Rpow Lbar RLbar (k + 1) →ₐ[Lbar] Lbar) :
    let wL : Rpow Lbar RLbar k →ₐ[Lbar] Lbar :=
      w.comp (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar))
    let wR1 : RLbar →ₐ[Lbar] Lbar :=
      w.comp ((Algebra.TensorProduct.includeRight (R := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)).comp
        (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := RLbar) (B := RLbar)))
    let wR2 : RLbar →ₐ[Lbar] Lbar :=
      w.comp ((Algebra.TensorProduct.includeRight (R := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)).comp
        (Algebra.TensorProduct.includeRight (R := Lbar) (A := RLbar) (B := RLbar)))
    (orbitSpecPow (k + 1) w).comp (orbitMu Φ_Lbar Φ_inv_Lbar (k + 1)) =
      ((orbitSpecPow k wL).comp (orbitMu Φ_Lbar Φ_inv_Lbar k)).comp
        (((specALbarDef wR1).comp Φ_inv_Lbar).comp ((specALbarDef wR2).comp Φ_Lbar)) := by
  intro wL wR1 wR2
  have hw_eq : w = Algebra.TensorProduct.lift wL
      (Algebra.TensorProduct.lift wR1 wR2 (fun _ _ => Commute.all _ _)) (fun _ _ => Commute.all _ _) := by
    apply Algebra.TensorProduct.ext'; intro r₃ r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul s₁ s₂ =>
      change w (r₃ ⊗ₜ[Lbar] (s₁ ⊗ₜ[Lbar] s₂)) =
        w (r₃ ⊗ₜ[Lbar] ((1 : RLbar) ⊗ₜ[Lbar] (1 : RLbar))) *
        (w ((1 : Rpow Lbar RLbar k) ⊗ₜ[Lbar] (s₁ ⊗ₜ[Lbar] (1 : RLbar))) *
         w ((1 : Rpow Lbar RLbar k) ⊗ₜ[Lbar] ((1 : RLbar) ⊗ₜ[Lbar] s₂)))
      rw [← map_mul, ← map_mul]; congr 1
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      simp only [mul_one, one_mul]
    | add r₁ r₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
  have hA : (orbitSpecPow (k + 1) w).comp
      (Algebra.TensorProduct.assoc Lbar ALbar (Rpow Lbar RLbar k) (RLbar ⊗[Lbar] RLbar)).toAlgHom =
      Algebra.TensorProduct.lift (orbitSpecPow k wL)
        ((Algebra.ofId Lbar ALbar).comp (Algebra.TensorProduct.lift wR1 wR2 (fun _ _ => Commute.all _ _)))
        (fun _ _ => Commute.all _ _) := by
    apply Algebra.TensorProduct.ext'; intro v r
    induction v using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
    | tmul y₃ r₃ =>
      change orbitSpecPow (k + 1) w (y₃ ⊗ₜ[Lbar] (r₃ ⊗ₜ[Lbar] r)) =
        orbitSpecPow k wL (y₃ ⊗ₜ[Lbar] r₃) * algebraMap Lbar ALbar ((Algebra.TensorProduct.lift wR1 wR2 (fun _ _ => Commute.all _ _)) r)
      simp only [orbitSpecPow, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
        Algebra.ofId_apply]
      conv_lhs => rw [hw_eq]
      erw [Algebra.TensorProduct.lift_tmul]
      rw [map_mul, mul_assoc]
    | add v₁ v₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
  have hμ_succ : orbitMu Φ_Lbar Φ_inv_Lbar (k + 1) =
      ((Algebra.TensorProduct.assoc Lbar ALbar (Rpow Lbar RLbar k) (RLbar ⊗[Lbar] RLbar)).toAlgHom.comp
        (Algebra.TensorProduct.map (orbitMu Φ_Lbar Φ_inv_Lbar k) (AlgHom.id Lbar (RLbar ⊗[Lbar] RLbar)))).comp
      (((Algebra.TensorProduct.assoc Lbar ALbar RLbar RLbar).toAlgHom.comp
        (Algebra.TensorProduct.map Φ_inv_Lbar (AlgHom.id Lbar RLbar))).comp Φ_Lbar) := rfl
  rw [hμ_succ, ← AlgHom.comp_assoc (orbitSpecPow (k + 1) w),
    ← AlgHom.comp_assoc (orbitSpecPow (k + 1) w), hA, lift_comp_map_id,
    ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, lift_comp_assoc_spec, lift_comp_map_id,
    ← comp_specALbarDef, ← comp_specALbarDef]
  rfl

private lemma step4a_orbit_spec
    {Lbar ALbar RLbar G : Type}
    [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar]
    [CommRing RLbar] [Algebra Lbar RLbar] [Group G]
    (actA : G → ALbar ≃ₐ[Lbar] ALbar)
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar)
    (autQ : (RLbar →ₐ[Lbar] Lbar) → (ALbar ≃ₐ[Lbar] ALbar))
    (hautQ_apply : ∀ q y, autQ q y = specALbarDef q (Φ_Lbar y))
    (hautQ_inv_apply : ∀ q y, (autQ q)⁻¹ y = specALbarDef q (Φ_inv_Lbar y))
    (hautQ_comm_G : ∀ q (g : G), autQ q * actA g = actA g * autQ q)
    (hautQ_comm : ∀ q₁ q₂, autQ q₁ * autQ q₂ = autQ q₂ * autQ q₁) :
    ∀ (k : ℕ) (w : Rpow Lbar RLbar k →ₐ[Lbar] Lbar),
      ∃ e : ALbar ≃ₐ[Lbar] ALbar,
        e.toAlgHom = (orbitSpecPow k w).comp (orbitMu Φ_Lbar Φ_inv_Lbar k) ∧
        (∀ g : G, e * actA g = actA g * e) ∧
        (∀ q : RLbar →ₐ[Lbar] Lbar, e * autQ q = autQ q * e) := by
  classical
  intro k
  induction k with
  | zero =>
    intro w
    refine ⟨1, ?_, fun _ => by rw [one_mul, mul_one], fun _ => by rw [one_mul, mul_one]⟩
    apply AlgHom.ext; intro y
    change y = (orbitSpecPow 0 w) (y ⊗ₜ[Lbar] (1 : Lbar))
    simp [orbitSpecPow]
  | succ k ih =>
    intro w
    let wL : Rpow Lbar RLbar k →ₐ[Lbar] Lbar :=
      w.comp (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar))
    let wR1 : RLbar →ₐ[Lbar] Lbar :=
      w.comp ((Algebra.TensorProduct.includeRight (R := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)).comp
        (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := RLbar) (B := RLbar)))
    let wR2 : RLbar →ₐ[Lbar] Lbar :=
      w.comp ((Algebra.TensorProduct.includeRight (R := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)).comp
        (Algebra.TensorProduct.includeRight (R := Lbar) (A := RLbar) (B := RLbar)))
    obtain ⟨eL, heL, heL_G, heL_Q⟩ := ih wL
    let e : ALbar ≃ₐ[Lbar] ALbar := eL * (autQ wR1)⁻¹ * autQ wR2
    have he_eq : e.toAlgHom = (orbitSpecPow (k + 1) w).comp (orbitMu Φ_Lbar Φ_inv_Lbar (k + 1)) := by
      rw [orbitSpecPow_succ_orbitMu, ← heL]
      apply AlgHom.ext; intro y
      change eL ((autQ wR1)⁻¹ (autQ wR2 y)) =
        eL (specALbarDef wR1 (Φ_inv_Lbar (specALbarDef wR2 (Φ_Lbar y))))
      rw [hautQ_apply wR2 y, hautQ_inv_apply wR1]
    refine ⟨e, he_eq, ?_, ?_⟩
    · intro g
      have h1 : (autQ wR1)⁻¹ * actA g = actA g * (autQ wR1)⁻¹ := by
        calc (autQ wR1)⁻¹ * actA g = (autQ wR1)⁻¹ * (actA g * autQ wR1) * (autQ wR1)⁻¹ := by group
          _ = (autQ wR1)⁻¹ * (autQ wR1 * actA g) * (autQ wR1)⁻¹ := by rw [hautQ_comm_G wR1 g]
          _ = actA g * (autQ wR1)⁻¹ := by group
      calc e * actA g = eL * (autQ wR1)⁻¹ * (autQ wR2 * actA g) := by simp [e, mul_assoc]
        _ = eL * ((autQ wR1)⁻¹ * actA g) * autQ wR2 := by rw [hautQ_comm_G wR2 g]; group
        _ = (eL * actA g) * (autQ wR1)⁻¹ * autQ wR2 := by rw [h1]; group
        _ = actA g * e := by rw [heL_G g]; simp [e, mul_assoc]
    · intro q
      have h1 : (autQ wR1)⁻¹ * autQ q = autQ q * (autQ wR1)⁻¹ := by
        calc (autQ wR1)⁻¹ * autQ q = (autQ wR1)⁻¹ * (autQ q * autQ wR1) * (autQ wR1)⁻¹ := by group
          _ = (autQ wR1)⁻¹ * (autQ wR1 * autQ q) * (autQ wR1)⁻¹ := by rw [hautQ_comm wR1 q]
          _ = autQ q * (autQ wR1)⁻¹ := by group
      calc e * autQ q = eL * (autQ wR1)⁻¹ * (autQ wR2 * autQ q) := by simp [e, mul_assoc]
        _ = eL * ((autQ wR1)⁻¹ * autQ q) * autQ wR2 := by rw [hautQ_comm wR2 q]; group
        _ = (eL * autQ q) * (autQ wR1)⁻¹ * autQ wR2 := by rw [h1]; group
        _ = autQ q * e := by rw [heL_Q q]; simp [e, mul_assoc]

private lemma step4b_orbit_base
    {Lbar ALbar RLbar : Type}
    [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar]
    [CommRing RLbar] [Algebra Lbar RLbar]
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar)
    (autQ : (RLbar →ₐ[Lbar] Lbar) → (ALbar ≃ₐ[Lbar] ALbar))
    (q₀ : RLbar →ₐ[Lbar] Lbar)
    (hautQ_apply : ∀ q y, autQ q y = specALbarDef q (Φ_Lbar y))
    (hautQ_inv_apply : ∀ q y, (autQ q)⁻¹ y = specALbarDef q (Φ_inv_Lbar y))
    (hautQ_q₀ : autQ q₀ = 1) :
    ∀ (k : ℕ) (y : ALbar), orbitSpecPow k (orbitBasePt q₀ k) (orbitMu Φ_Lbar Φ_inv_Lbar k y) = y := by
  intro k
  induction k with
  | zero =>
    intro y
    change (orbitSpecPow 0 (orbitBasePt q₀ 0)) (y ⊗ₜ[Lbar] (1 : Lbar)) = y
    simp [orbitSpecPow]
  | succ k ih =>
    intro y
    have h1 := AlgHom.congr_fun (orbitSpecPow_succ_orbitMu Φ_Lbar Φ_inv_Lbar k (orbitBasePt q₀ (k + 1))) y
    change orbitSpecPow (k + 1) (orbitBasePt q₀ (k + 1)) (orbitMu Φ_Lbar Φ_inv_Lbar (k + 1) y) = _ at h1
    rw [h1]
    have hL : (orbitBasePt q₀ (k + 1)).comp
        (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)) =
        orbitBasePt q₀ k := by
      apply AlgHom.ext; intro r
      change Algebra.TensorProduct.lift (orbitBasePt q₀ k)
        (Algebra.TensorProduct.lift q₀ q₀ (fun _ _ => Commute.all _ _)) (fun _ _ => Commute.all _ _)
        (r ⊗ₜ[Lbar] (1 : RLbar ⊗[Lbar] RLbar)) = orbitBasePt q₀ k r
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    have hR1 : (orbitBasePt q₀ (k + 1)).comp
        ((Algebra.TensorProduct.includeRight (R := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)).comp
          (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := RLbar) (B := RLbar))) = q₀ := by
      apply AlgHom.ext; intro s
      change Algebra.TensorProduct.lift (orbitBasePt q₀ k)
        (Algebra.TensorProduct.lift q₀ q₀ (fun _ _ => Commute.all _ _)) (fun _ _ => Commute.all _ _)
        ((1 : Rpow Lbar RLbar k) ⊗ₜ[Lbar] (s ⊗ₜ[Lbar] (1 : RLbar))) = q₀ s
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    have hR2 : (orbitBasePt q₀ (k + 1)).comp
        ((Algebra.TensorProduct.includeRight (R := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)).comp
          (Algebra.TensorProduct.includeRight (R := Lbar) (A := RLbar) (B := RLbar))) = q₀ := by
      apply AlgHom.ext; intro s
      change Algebra.TensorProduct.lift (orbitBasePt q₀ k)
        (Algebra.TensorProduct.lift q₀ q₀ (fun _ _ => Commute.all _ _)) (fun _ _ => Commute.all _ _)
        ((1 : Rpow Lbar RLbar k) ⊗ₜ[Lbar] ((1 : RLbar) ⊗ₜ[Lbar] s)) = q₀ s
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    simp only [AlgHom.comp_apply, hL, hR1, hR2, ih]
    rw [← hautQ_apply q₀ y, ← hautQ_inv_apply q₀, hautQ_q₀, inv_one, AlgEquiv.one_apply, AlgEquiv.one_apply]

private lemma step5a_proj_mu_pair
    {Lbar ALbar RLbar : Type}
    [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar]
    [CommRing RLbar] [Algebra Lbar RLbar]
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar)
    (autQ : (RLbar →ₐ[Lbar] Lbar) → (ALbar ≃ₐ[Lbar] ALbar))
    (hautQ_apply : ∀ q y, autQ q y = specALbarDef q (Φ_Lbar y))
    (hautQ_inv_apply : ∀ q y, (autQ q)⁻¹ y = specALbarDef q (Φ_inv_Lbar y))
    (k : ℕ) (q₁ q₂ : RLbar →ₐ[Lbar] Lbar) (y : ALbar) :
    let projP : Rpow Lbar RLbar (k + 1) →ₐ[Lbar] Rpow Lbar RLbar k :=
      Algebra.TensorProduct.lift (AlgHom.id Lbar (Rpow Lbar RLbar k))
        ((Algebra.ofId Lbar (Rpow Lbar RLbar k)).comp
          (Algebra.TensorProduct.lift q₁ q₂ (fun _ _ => Commute.all _ _)))
        (fun _ _ => Commute.all _ _)
    Algebra.TensorProduct.map (AlgHom.id Lbar ALbar) projP (orbitMu Φ_Lbar Φ_inv_Lbar (k + 1) y) =
      orbitMu Φ_Lbar Φ_inv_Lbar k (((autQ q₁)⁻¹ * autQ q₂) y) := by
  intro projP
  let C := ALbar ⊗[Lbar] Rpow Lbar RLbar k
  have hA : (Algebra.TensorProduct.map (AlgHom.id Lbar ALbar) projP).comp
      (Algebra.TensorProduct.assoc Lbar ALbar (Rpow Lbar RLbar k) (RLbar ⊗[Lbar] RLbar)).toAlgHom =
      Algebra.TensorProduct.lift (AlgHom.id Lbar C)
        ((Algebra.ofId Lbar C).comp (Algebra.TensorProduct.lift q₁ q₂ (fun _ _ => Commute.all _ _)))
        (fun _ _ => Commute.all _ _) := by
    apply Algebra.TensorProduct.ext'; intro v r
    induction v using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
    | tmul y₃ r₃ =>
      change y₃ ⊗ₜ[Lbar] (r₃ * algebraMap Lbar (Rpow Lbar RLbar k) ((Algebra.TensorProduct.lift q₁ q₂ (fun _ _ => Commute.all _ _)) r)) =
        (y₃ ⊗ₜ[Lbar] r₃) * algebraMap Lbar C ((Algebra.TensorProduct.lift q₁ q₂ (fun _ _ => Commute.all _ _)) r)
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, TensorProduct.tmul_smul,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    | add v₁ v₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
  have hcomp : (Algebra.TensorProduct.map (AlgHom.id Lbar ALbar) projP).comp
      (orbitMu Φ_Lbar Φ_inv_Lbar (k + 1)) =
      (orbitMu Φ_Lbar Φ_inv_Lbar k).comp
        (((specALbarDef q₁).comp Φ_inv_Lbar).comp ((specALbarDef q₂).comp Φ_Lbar)) := by
    have hμ_succ : orbitMu Φ_Lbar Φ_inv_Lbar (k + 1) =
        ((Algebra.TensorProduct.assoc Lbar ALbar (Rpow Lbar RLbar k) (RLbar ⊗[Lbar] RLbar)).toAlgHom.comp
          (Algebra.TensorProduct.map (orbitMu Φ_Lbar Φ_inv_Lbar k) (AlgHom.id Lbar (RLbar ⊗[Lbar] RLbar)))).comp
        (((Algebra.TensorProduct.assoc Lbar ALbar RLbar RLbar).toAlgHom.comp
          (Algebra.TensorProduct.map Φ_inv_Lbar (AlgHom.id Lbar RLbar))).comp Φ_Lbar) := rfl
    rw [hμ_succ, ← AlgHom.comp_assoc (Algebra.TensorProduct.map (AlgHom.id Lbar ALbar) projP),
      ← AlgHom.comp_assoc (Algebra.TensorProduct.map (AlgHom.id Lbar ALbar) projP),
      hA, lift_comp_map_id, AlgHom.id_comp, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc,
      lift_comp_assoc_spec, lift_comp_map_id, ← comp_specALbarDef, ← comp_specALbarDef]
    rfl
  have h1 := AlgHom.congr_fun hcomp y
  change Algebra.TensorProduct.map (AlgHom.id Lbar ALbar) projP (orbitMu Φ_Lbar Φ_inv_Lbar (k + 1) y) =
    orbitMu Φ_Lbar Φ_inv_Lbar k (specALbarDef q₁ (Φ_inv_Lbar (specALbarDef q₂ (Φ_Lbar y)))) at h1
  rw [h1, ← hautQ_apply q₂ y, ← hautQ_inv_apply q₁]; rfl

private lemma assoc_comp_map_left
    {Lbar A B C : Type}
    [Field Lbar] [CommRing A] [Algebra Lbar A] [CommRing B] [Algebra Lbar B]
    [CommRing C] [Algebra Lbar C] (f : A →ₐ[Lbar] A) :
    (Algebra.TensorProduct.assoc Lbar A B C).toAlgHom.comp
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map f (AlgHom.id Lbar B)) (AlgHom.id Lbar C)) =
    (Algebra.TensorProduct.map f (AlgHom.id Lbar (B ⊗[Lbar] C))).comp
      (Algebra.TensorProduct.assoc Lbar A B C).toAlgHom := by
  apply Algebra.TensorProduct.ext'; intro u c
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.assoc_tmul]
  | add u₁ u₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]

private lemma step5b_mu_comm_G
    {Lbar ALbar RLbar G : Type}
    [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar]
    [CommRing RLbar] [Algebra Lbar RLbar] [Group G]
    (actA : G → ALbar ≃ₐ[Lbar] ALbar)
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar)
    (hΦ_comm_G : ∀ (g : G) (y : ALbar),
      Φ_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar RLbar) (Φ_Lbar y))
    (hΦ_inv_comm_G : ∀ (g : G) (y : ALbar),
      Φ_inv_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar RLbar) (Φ_inv_Lbar y)) :
    ∀ (k : ℕ) (g : G) (y : ALbar),
      orbitMu Φ_Lbar Φ_inv_Lbar k (actA g y) =
        Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar (Rpow Lbar RLbar k))
          (orbitMu Φ_Lbar Φ_inv_Lbar k y) := by
  intro k
  induction k with
  | zero =>
    intro g y
    change (actA g y) ⊗ₜ[Lbar] (1 : Lbar) =
      (Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar Lbar)) (y ⊗ₜ[Lbar] (1 : Lbar))
    simp [Algebra.TensorProduct.map_tmul]
  | succ k ih =>
    intro g y
    have hΦ_eq : Φ_Lbar.comp (actA g).toAlgHom =
        (Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar RLbar)).comp Φ_Lbar :=
      AlgHom.ext (hΦ_comm_G g)
    have hΦi_eq : Φ_inv_Lbar.comp (actA g).toAlgHom =
        (Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar RLbar)).comp Φ_inv_Lbar :=
      AlgHom.ext (hΦ_inv_comm_G g)
    have hμk_eq : (orbitMu Φ_Lbar Φ_inv_Lbar k).comp (actA g).toAlgHom =
        (Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar (Rpow Lbar RLbar k))).comp
          (orbitMu Φ_Lbar Φ_inv_Lbar k) :=
      AlgHom.ext (ih g)
    have hmap_comp : ∀ {B : Type} [CommRing B] [Algebra Lbar B] {A₁ A₂ : Type}
        [CommRing A₁] [Algebra Lbar A₁] [CommRing A₂] [Algebra Lbar A₂]
        (p : A₁ →ₐ[Lbar] A₂) (q : ALbar →ₐ[Lbar] A₁),
        (Algebra.TensorProduct.map p (AlgHom.id Lbar B)).comp
          (Algebra.TensorProduct.map q (AlgHom.id Lbar B)) =
        Algebra.TensorProduct.map (p.comp q) (AlgHom.id Lbar B) := by
      intro B _ _ A₁ A₂ _ _ _ _ p q
      apply Algebra.TensorProduct.ext'; intro a b; simp
    have hstep1 : (orbitStep1 Φ_Lbar Φ_inv_Lbar).comp (actA g).toAlgHom =
        (Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar (RLbar ⊗[Lbar] RLbar))).comp
          (orbitStep1 Φ_Lbar Φ_inv_Lbar) := by
      change ((Algebra.TensorProduct.assoc Lbar ALbar RLbar RLbar).toAlgHom.comp
        ((Algebra.TensorProduct.map Φ_inv_Lbar (AlgHom.id Lbar RLbar)).comp Φ_Lbar)).comp (actA g).toAlgHom = _
      rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hΦ_eq,
        ← AlgHom.comp_assoc (Algebra.TensorProduct.map Φ_inv_Lbar (AlgHom.id Lbar RLbar)),
        hmap_comp, hΦi_eq, ← hmap_comp, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc,
        assoc_comp_map_left, AlgHom.comp_assoc, AlgHom.comp_assoc]
      rfl
    have hsucc : (orbitMu Φ_Lbar Φ_inv_Lbar (k + 1)).comp (actA g).toAlgHom =
        (Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar (Rpow Lbar RLbar (k + 1)))).comp
          (orbitMu Φ_Lbar Φ_inv_Lbar (k + 1)) := by
      change ((Algebra.TensorProduct.assoc Lbar ALbar (Rpow Lbar RLbar k) (RLbar ⊗[Lbar] RLbar)).toAlgHom.comp
        ((Algebra.TensorProduct.map (orbitMu Φ_Lbar Φ_inv_Lbar k) (AlgHom.id Lbar (RLbar ⊗[Lbar] RLbar))).comp
          (orbitStep1 Φ_Lbar Φ_inv_Lbar))).comp (actA g).toAlgHom = _
      rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hstep1,
        ← AlgHom.comp_assoc (Algebra.TensorProduct.map (orbitMu Φ_Lbar Φ_inv_Lbar k) (AlgHom.id Lbar (RLbar ⊗[Lbar] RLbar))),
        hmap_comp, hμk_eq, ← hmap_comp, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc,
        assoc_comp_map_left, AlgHom.comp_assoc, AlgHom.comp_assoc]
      rfl
    exact AlgHom.congr_fun hsucc y

private lemma step5_inj_of_right_inv
    {Lbar KLbar ALbar RLbar G : Type}
    [Field Lbar] [Field KLbar] [Algebra Lbar KLbar]
    [CommRing ALbar] [Algebra Lbar ALbar]
    [CommRing RLbar] [Algebra Lbar RLbar] [Group G]
    (valA : ALbar →ₐ[Lbar] KLbar) (hvalA_inj : Function.Injective valA)
    (actKLbar : G → KLbar ≃ₐ[Lbar] KLbar)
    (hKLbar_fix : ∀ z : KLbar, (∀ g : G, actKLbar g z = z) → z ∈ Set.range (algebraMap Lbar KLbar))
    (actA : G → ALbar ≃ₐ[Lbar] ALbar)
    (hactA_val : ∀ (g : G) (y : ALbar), valA (actA g y) = actKLbar g (valA y))
    (hactA_inv : ∀ g : G, actA g⁻¹ = (actA g)⁻¹)
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar)
    (q₀ : RLbar →ₐ[Lbar] Lbar)
    (hΦ_comm_G : ∀ (g : G) (y : ALbar),
      Φ_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar RLbar) (Φ_Lbar y))
    (hΦ_inv_comm_G : ∀ (g : G) (y : ALbar),
      Φ_inv_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar RLbar) (Φ_inv_Lbar y))
    (k₀ : ℕ)
    (hbase_μ : ∀ y : ALbar, orbitSpecPow k₀ (orbitBasePt q₀ k₀) (orbitMu Φ_Lbar Φ_inv_Lbar k₀ y) = y)
    (hIk₀_inv_right : ∀ (g : G) (t : KLbar ⊗[Lbar] ALbar),
      t ∈ RingHom.ker (Algebra.TensorProduct.lift
        (Algebra.TensorProduct.includeLeft : KLbar →ₐ[KLbar] KLbar ⊗[Lbar] Rpow Lbar RLbar k₀)
        ((Algebra.TensorProduct.map valA (AlgHom.id Lbar (Rpow Lbar RLbar k₀))).comp (orbitMu Φ_Lbar Φ_inv_Lbar k₀))
        (fun _ _ => Commute.all _ _)).toRingHom →
      TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (actA g).toLinearMap t ∈
        RingHom.ker (Algebra.TensorProduct.lift
          (Algebra.TensorProduct.includeLeft : KLbar →ₐ[KLbar] KLbar ⊗[Lbar] Rpow Lbar RLbar k₀)
          ((Algebra.TensorProduct.map valA (AlgHom.id Lbar (Rpow Lbar RLbar k₀))).comp (orbitMu Φ_Lbar Φ_inv_Lbar k₀))
          (fun _ _ => Commute.all _ _)).toRingHom) :
    Function.Injective
      (Algebra.TensorProduct.lift
        (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := ALbar) (B := Rpow Lbar RLbar k₀))
        (orbitMu Φ_Lbar Φ_inv_Lbar k₀) (fun _ _ => Commute.all _ _)) := by
  classical
  let μ := orbitMu Φ_Lbar Φ_inv_Lbar
  let β0 : KLbar ⊗[Lbar] ALbar →ₐ[KLbar] KLbar ⊗[Lbar] Rpow Lbar RLbar k₀ :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft : KLbar →ₐ[KLbar] KLbar ⊗[Lbar] Rpow Lbar RLbar k₀)
      ((Algebra.TensorProduct.map valA (AlgHom.id Lbar (Rpow Lbar RLbar k₀))).comp (μ k₀))
      (fun _ _ => Commute.all _ _)
  let Ik0 : Ideal (KLbar ⊗[Lbar] ALbar) := RingHom.ker β0.toRingHom
  have hμ_comm_G := step5b_mu_comm_G actA Φ_Lbar Φ_inv_Lbar hΦ_comm_G hΦ_inv_comm_G
  have hIk₀_inv_left : ∀ (g : G) (t : KLbar ⊗[Lbar] ALbar), t ∈ Ik0 →
      TensorProduct.map (actKLbar g).toLinearMap (LinearMap.id : ALbar →ₗ[Lbar] ALbar) t ∈ Ik0 := by
    intro g t ht
    let t₁ := TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (actA g⁻¹).toLinearMap t
    have ht₁ : t₁ ∈ Ik0 := hIk₀_inv_right g⁻¹ t ht
    have hboth : TensorProduct.map (actKLbar g).toLinearMap (actA g).toLinearMap t₁ =
        TensorProduct.map (actKLbar g).toLinearMap (LinearMap.id : ALbar →ₗ[Lbar] ALbar) t := by
      have hlin : (TensorProduct.map (actKLbar g).toLinearMap (actA g).toLinearMap).comp
          (TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (actA g⁻¹).toLinearMap) =
          TensorProduct.map (actKLbar g).toLinearMap (LinearMap.id : ALbar →ₗ[Lbar] ALbar) := by
        apply TensorProduct.ext'; intro c y
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, AlgEquiv.toLinearMap_apply]
        congr 1; rw [hactA_inv g]; exact (actA g).apply_symm_apply y
      exact LinearMap.congr_fun hlin t
    rw [← hboth]
    have hβ_comm : ∀ z : KLbar ⊗[Lbar] ALbar,
        β0 (TensorProduct.map (actKLbar g).toLinearMap (actA g).toLinearMap z) =
        TensorProduct.map (actKLbar g).toLinearMap (LinearMap.id : Rpow Lbar RLbar k₀ →ₗ[Lbar] Rpow Lbar RLbar k₀) (β0 z) := by
      intro z
      have hcomp : (β0.restrictScalars Lbar).comp (Algebra.TensorProduct.map (actKLbar g).toAlgHom (actA g).toAlgHom) =
          (Algebra.TensorProduct.map (actKLbar g).toAlgHom (AlgHom.id Lbar (Rpow Lbar RLbar k₀))).comp
            (β0.restrictScalars Lbar) := by
        apply Algebra.TensorProduct.ext'; intro c y
        change ((actKLbar g c) ⊗ₜ[Lbar] (1 : Rpow Lbar RLbar k₀)) *
            Algebra.TensorProduct.map valA (AlgHom.id Lbar _) (μ k₀ (actA g y)) =
          Algebra.TensorProduct.map (actKLbar g).toAlgHom (AlgHom.id Lbar _)
            ((c ⊗ₜ[Lbar] (1 : Rpow Lbar RLbar k₀)) * Algebra.TensorProduct.map valA (AlgHom.id Lbar _) (μ k₀ y))
        rw [hμ_comm_G k₀ g y, map_mul, Algebra.TensorProduct.map_tmul]
        change ((actKLbar g c) ⊗ₜ[Lbar] (1 : Rpow Lbar RLbar k₀)) * _ =
          ((actKLbar g c) ⊗ₜ[Lbar] (1 : Rpow Lbar RLbar k₀)) * _
        congr 1
        have hcm : (Algebra.TensorProduct.map valA (AlgHom.id Lbar (Rpow Lbar RLbar k₀))).comp
            (Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar (Rpow Lbar RLbar k₀))) =
            (Algebra.TensorProduct.map (actKLbar g).toAlgHom (AlgHom.id Lbar (Rpow Lbar RLbar k₀))).comp
            (Algebra.TensorProduct.map valA (AlgHom.id Lbar (Rpow Lbar RLbar k₀))) := by
          apply Algebra.TensorProduct.ext'; intro y' r'
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_eq_coe,
            AlgHom.coe_coe, AlgHom.id_apply, hactA_val g y']
        exact AlgHom.congr_fun hcm (μ k₀ y)
      exact AlgHom.congr_fun hcomp z
    change β0 _ = 0
    rw [hβ_comm t₁, show β0 t₁ = 0 from ht₁, map_zero]
  have hIk₀_bot : Ik0 = ⊥ := by
    apply Submodule.ext; intro t
    have hsub : (Ik0.restrictScalars KLbar : Submodule KLbar (KLbar ⊗[Lbar] ALbar)) = ⊥ :=
      invariant_subspace_eq_bot_of_fixedField actKLbar hKLbar_fix
        (Ik0.restrictScalars KLbar)
        hIk₀_inv_left
        (fun y hy => by
          have h0 : β0 ((1 : KLbar) ⊗ₜ[Lbar] y) = 0 := hy
          let evBase : KLbar ⊗[Lbar] Rpow Lbar RLbar k₀ →ₐ[Lbar] KLbar :=
            Algebra.TensorProduct.lift (AlgHom.id Lbar KLbar) ((Algebra.ofId Lbar KLbar).comp (orbitBasePt q₀ k₀))
              (fun _ _ => Commute.all _ _)
          have h1 : ∀ u : ALbar ⊗[Lbar] Rpow Lbar RLbar k₀,
              evBase (Algebra.TensorProduct.map valA (AlgHom.id Lbar _) u) =
              valA (orbitSpecPow k₀ (orbitBasePt q₀ k₀) u) := by
            intro u
            have hcomp : evBase.comp (Algebra.TensorProduct.map valA (AlgHom.id Lbar (Rpow Lbar RLbar k₀))) =
                valA.comp (orbitSpecPow k₀ (orbitBasePt q₀ k₀)) := by
              apply Algebra.TensorProduct.ext'; intro y' r'
              simp only [AlgHom.comp_apply, evBase, orbitSpecPow, Algebra.TensorProduct.map_tmul,
                Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, Algebra.ofId_apply, map_mul,
                valA.commutes]
            exact AlgHom.congr_fun hcomp u
          rw [show β0 ((1 : KLbar) ⊗ₜ[Lbar] y) = Algebra.TensorProduct.map valA (AlgHom.id Lbar _) (μ k₀ y) by
            simp only [β0, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply,
              AlgHom.comp_apply, ← Algebra.TensorProduct.one_def, one_mul]] at h0
          have h2 := congr_arg evBase h0
          rw [h1, hbase_μ y, map_zero] at h2
          exact hvalA_inj (h2.trans (map_zero valA).symm))
    change t ∈ Ik0.restrictScalars KLbar ↔ t ∈ (⊥ : Submodule KLbar (KLbar ⊗[Lbar] ALbar))
    rw [hsub]
  let θ : ALbar ⊗[Lbar] ALbar →ₐ[Lbar] ALbar ⊗[Lbar] Rpow Lbar RLbar k₀ :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (μ k₀) (fun _ _ => Commute.all _ _)
  intro t₁ t₂ h
  have h0 : θ (t₁ - t₂) = 0 := by rw [map_sub, h, sub_self]
  let incL : ALbar ⊗[Lbar] ALbar →ₐ[Lbar] KLbar ⊗[Lbar] ALbar :=
    Algebra.TensorProduct.map valA (AlgHom.id Lbar ALbar)
  have hincL_inj : Function.Injective incL :=
    tensor_map_id_injective valA.toLinearMap hvalA_inj
  have hcomm_θ : ∀ t : ALbar ⊗[Lbar] ALbar,
      β0 (incL t) = Algebra.TensorProduct.map valA (AlgHom.id Lbar (Rpow Lbar RLbar k₀)) (θ t) := by
    intro t
    have hcomp : (β0.restrictScalars Lbar).comp incL =
        (Algebra.TensorProduct.map valA (AlgHom.id Lbar (Rpow Lbar RLbar k₀))).comp θ := by
      apply Algebra.TensorProduct.ext'; intro y₁ y₂
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, incL, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, β0, θ, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply,
        map_mul]
    exact AlgHom.congr_fun hcomp t
  have hmem : incL (t₁ - t₂) ∈ Ik0 := by
    change β0 (incL (t₁ - t₂)) = 0
    rw [hcomm_θ, h0, map_zero]
  rw [hIk₀_bot, Ideal.mem_bot] at hmem
  exact sub_eq_zero.mp (hincL_inj (hmem.trans (map_zero incL).symm))

private lemma step5_exists_inj_orbit
    {Lbar KLbar ALbar RLbar G I_gen : Type}
    [Field Lbar] [IsAlgClosed Lbar] [Field KLbar] [Algebra Lbar KLbar]
    [CommRing ALbar] [IsDomain ALbar] [Algebra Lbar ALbar] [Algebra.FiniteType Lbar ALbar]
    [CommRing RLbar] [IsDomain RLbar] [Algebra Lbar RLbar] [Algebra.FiniteType Lbar RLbar]
    [Group G]
    (valA : ALbar →ₐ[Lbar] KLbar) (hvalA_inj : Function.Injective valA)
    (actKLbar : G → KLbar ≃ₐ[Lbar] KLbar)
    (hKLbar_fix : ∀ z : KLbar, (∀ g : G, actKLbar g z = z) → z ∈ Set.range (algebraMap Lbar KLbar))
    (actA : G → ALbar ≃ₐ[Lbar] ALbar)
    (hactA_val : ∀ (g : G) (y : ALbar), valA (actA g y) = actKLbar g (valA y))
    (hactA_one : actA 1 = 1)
    (hactA_mul : ∀ g₁ g₂ : G, actA (g₁ * g₂) = actA g₁ * actA g₂)
    (hactA_inv : ∀ g : G, actA g⁻¹ = (actA g)⁻¹)
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar)
    (autQ : (RLbar →ₐ[Lbar] Lbar) → (ALbar ≃ₐ[Lbar] ALbar))
    (q₀ : RLbar →ₐ[Lbar] Lbar)
    (hautQ_apply : ∀ q y, autQ q y = specALbarDef q (Φ_Lbar y))
    (hautQ_inv_apply : ∀ q y, (autQ q)⁻¹ y = specALbarDef q (Φ_inv_Lbar y))
    (hautQ_q₀ : autQ q₀ = 1)
    (hΦ_comm_G : ∀ (g : G) (y : ALbar),
      Φ_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar RLbar) (Φ_Lbar y))
    (hΦ_inv_comm_G : ∀ (g : G) (y : ALbar),
      Φ_inv_Lbar (actA g y) = Algebra.TensorProduct.map (actA g).toAlgHom (AlgHom.id Lbar RLbar) (Φ_inv_Lbar y))
    (genG : I_gen → G) (genQ : I_gen → (RLbar →ₐ[Lbar] Lbar))
    (hgen_eq : ∀ i, autQ (genQ i) = actA (genG i))
    (hgen_span : Subgroup.closure (Set.range genG) = ⊤)
    (hbase_μ : ∀ (k : ℕ) (y : ALbar), orbitSpecPow k (orbitBasePt q₀ k) (orbitMu Φ_Lbar Φ_inv_Lbar k y) = y) :
    ∃ k₀ : ℕ, Function.Injective
      (Algebra.TensorProduct.lift
        (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := ALbar) (B := Rpow Lbar RLbar k₀))
        (orbitMu Φ_Lbar Φ_inv_Lbar k₀) (fun _ _ => Commute.all _ _)) := by
  classical
  let μ := orbitMu Φ_Lbar Φ_inv_Lbar
  let basePt := orbitBasePt q₀
  let specPow := fun (k : ℕ) (w : Rpow Lbar RLbar k →ₐ[Lbar] Lbar) =>
    orbitSpecPow (Lbar := Lbar) (ALbar := ALbar) (RLbar := RLbar) k w
  let β (k : ℕ) : KLbar ⊗[Lbar] ALbar →ₐ[KLbar] KLbar ⊗[Lbar] Rpow Lbar RLbar k :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft : KLbar →ₐ[KLbar] KLbar ⊗[Lbar] Rpow Lbar RLbar k)
      ((Algebra.TensorProduct.map valA (AlgHom.id Lbar (Rpow Lbar RLbar k))).comp (μ k))
      (fun _ _ => Commute.all _ _)
  let Ik (k : ℕ) : Ideal (KLbar ⊗[Lbar] ALbar) := RingHom.ker (β k).toRingHom
  have hIk_prime : ∀ k, (Ik k).IsPrime := by
    intro k
    haveI : IsDomain (Rpow Lbar RLbar k) := isDomain_Rpow k
    haveI : IsDomain (KLbar ⊗[Lbar] Rpow Lbar RLbar k) := tensor_isDomain_of_algClosed
    rw [Ideal.isPrime_iff]
    refine ⟨?_, fun {a b} hab => by
      simp only [Ik, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul] at hab ⊢
      exact mul_eq_zero.mp hab⟩
    intro htop
    have h1 : (1 : KLbar ⊗[Lbar] ALbar) ∈ Ik k := htop.symm ▸ Submodule.mem_top
    have : (1 : KLbar ⊗[Lbar] Rpow Lbar RLbar k) = 0 := by
      simp only [Ik, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one] at h1
      exact h1
    exact one_ne_zero this
  have hproj_ker : ∀ (k : ℕ) (q₁ q₂ : RLbar →ₐ[Lbar] Lbar) (t : KLbar ⊗[Lbar] ALbar),
      t ∈ Ik (k + 1) →
      TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) ((autQ q₁)⁻¹ * autQ q₂).toLinearMap t ∈ Ik k := by
    intro k q₁ q₂ t ht
    let projP : Rpow Lbar RLbar (k + 1) →ₐ[Lbar] Rpow Lbar RLbar k :=
      Algebra.TensorProduct.lift (AlgHom.id Lbar (Rpow Lbar RLbar k))
        ((Algebra.ofId Lbar (Rpow Lbar RLbar k)).comp
          (Algebra.TensorProduct.lift q₁ q₂ (fun _ _ => Commute.all _ _)))
        (fun _ _ => Commute.all _ _)
    have hcomp : (Algebra.TensorProduct.map (AlgHom.id Lbar KLbar) projP).comp
        ((β (k + 1)).restrictScalars Lbar) =
        ((β k).restrictScalars Lbar).comp
          (Algebra.TensorProduct.map (AlgHom.id Lbar KLbar) ((autQ q₁)⁻¹ * autQ q₂).toAlgHom) := by
      apply Algebra.TensorProduct.ext'; intro c y
      change Algebra.TensorProduct.map (AlgHom.id Lbar KLbar) projP
        ((c ⊗ₜ[Lbar] 1) * Algebra.TensorProduct.map valA (AlgHom.id Lbar _) (μ (k + 1) y)) =
        (c ⊗ₜ[Lbar] 1) * Algebra.TensorProduct.map valA (AlgHom.id Lbar _) (μ k (((autQ q₁)⁻¹ * autQ q₂) y))
      rw [map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
      congr 1
      have hcm : (Algebra.TensorProduct.map (AlgHom.id Lbar KLbar) projP).comp
          (Algebra.TensorProduct.map valA (AlgHom.id Lbar _)) =
          (Algebra.TensorProduct.map valA (AlgHom.id Lbar _)).comp
          (Algebra.TensorProduct.map (AlgHom.id Lbar ALbar) projP) := by
        apply Algebra.TensorProduct.ext'; intro a b; simp
      exact (AlgHom.congr_fun hcm (μ (k + 1) y)).trans
        (congr_arg _ (step5a_proj_mu_pair Φ_Lbar Φ_inv_Lbar autQ hautQ_apply hautQ_inv_apply k q₁ q₂ y))
    change β k (TensorProduct.map LinearMap.id ((autQ q₁)⁻¹ * autQ q₂).toLinearMap t) = 0
    have h0 : β (k + 1) t = 0 := ht
    have h1 := AlgHom.congr_fun hcomp t
    simpa [h0] using h1.symm
  have hIk_anti : ∀ k, Ik (k + 1) ≤ Ik k := fun k t ht => by
    have h := hproj_ker k q₀ q₀ t ht
    rw [hautQ_q₀, inv_one, mul_one] at h
    have hid : TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (1 : ALbar ≃ₐ[Lbar] ALbar).toLinearMap =
        LinearMap.id := by
      ext c y; simp
    rw [hid, LinearMap.id_apply] at h
    exact h
  obtain ⟨sA, hsA⟩ := ‹Algebra.FiniteType Lbar ALbar›.out
  let rA := sA.card
  let eA : Fin rA ≃ sA := (Fintype.equivFinOfCardEq (Fintype.card_coe sA)).symm
  let yA : Fin rA → KLbar ⊗[Lbar] ALbar := fun i => (1 : KLbar) ⊗ₜ[Lbar] (eA i : ALbar)
  have hyA : Algebra.adjoin KLbar (Set.range yA) = ⊤ := by
    rw [eq_top_iff]; rintro t -
    induction t using TensorProduct.induction_on with
    | zero => exact Subalgebra.zero_mem _
    | tmul c y =>
      have hy : y ∈ Algebra.adjoin Lbar (sA : Set ALbar) := by rw [hsA]; trivial
      have h1 : (1 : KLbar) ⊗ₜ[Lbar] y ∈ Algebra.adjoin KLbar (Set.range yA) := by
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
        · intro y' hy'
          exact Algebra.subset_adjoin ⟨eA.symm ⟨y', hy'⟩, by simp [yA]⟩
        · intro l
          have : (1 : KLbar) ⊗ₜ[Lbar] algebraMap Lbar ALbar l =
              algebraMap KLbar (KLbar ⊗[Lbar] ALbar) (algebraMap Lbar KLbar l) := by
            change (1 : KLbar) ⊗ₜ[Lbar] algebraMap Lbar ALbar l = (algebraMap Lbar KLbar l) ⊗ₜ[Lbar] (1 : ALbar)
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          rw [this]; exact Subalgebra.algebraMap_mem _ _
        · intro a b _ _ ha hb; rw [TensorProduct.tmul_add]; exact Subalgebra.add_mem _ ha hb
        · intro a b _ _ ha hb
          rw [show (1 : KLbar) ⊗ₜ[Lbar] (a * b) = ((1 : KLbar) ⊗ₜ[Lbar] a) * ((1 : KLbar) ⊗ₜ[Lbar] b) by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
          exact Subalgebra.mul_mem _ ha hb
      have hc : c ⊗ₜ[Lbar] y = algebraMap KLbar (KLbar ⊗[Lbar] ALbar) c * ((1 : KLbar) ⊗ₜ[Lbar] y) := by
        change c ⊗ₜ[Lbar] y = (c ⊗ₜ[Lbar] (1 : ALbar)) * ((1 : KLbar) ⊗ₜ[Lbar] y)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hc]; exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) h1
    | add t₁ t₂ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
  obtain ⟨k₀, _, hk₀⟩ := prime_chain_stabilizes yA hyA Ik hIk_prime hIk_anti
  have hid_map : TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (1 : ALbar ≃ₐ[Lbar] ALbar).toLinearMap =
      LinearMap.id := by
    ext c y; simp
  have hIk₀_inv_right : ∀ (g : G) (t : KLbar ⊗[Lbar] ALbar), t ∈ Ik k₀ →
      TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (actA g).toLinearMap t ∈ Ik k₀ := by
    have hgen_p : ∀ (i : I_gen) (t : KLbar ⊗[Lbar] ALbar), t ∈ Ik k₀ →
        (TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (actA (genG i)).toLinearMap t ∈ Ik k₀ ∧
         TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (actA (genG i)⁻¹).toLinearMap t ∈ Ik k₀) := by
      intro i t ht
      have ht1 : t ∈ Ik (k₀ + 1) := hk₀ ▸ ht
      constructor
      · have := hproj_ker k₀ q₀ (genQ i) t ht1
        simpa [hautQ_q₀, hgen_eq i] using this
      · have := hproj_ker k₀ (genQ i) q₀ t ht1
        simpa [hautQ_q₀, hgen_eq i, ← hactA_inv] using this
    have hinv_all : ∀ g : G, ∀ s : KLbar ⊗[Lbar] ALbar, s ∈ Ik k₀ →
        (TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (actA g).toLinearMap s ∈ Ik k₀ ∧
         TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (actA g⁻¹).toLinearMap s ∈ Ik k₀) := by
      intro g
      have hg : g ∈ Subgroup.closure (Set.range genG) := by rw [hgen_span]; trivial
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨i, rfl⟩ s hs; exact hgen_p i s hs
      · intro s hs; rw [inv_one, hactA_one, hid_map, LinearMap.id_apply]; exact ⟨hs, hs⟩
      · intro a b _ _ iha ihb s hs
        have hmul : ∀ (u v : G) (z : KLbar ⊗[Lbar] ALbar),
            TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (actA (u * v)).toLinearMap z =
            TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (actA u).toLinearMap
              (TensorProduct.map (LinearMap.id : KLbar →ₗ[Lbar] KLbar) (actA v).toLinearMap z) := by
          intro u v z; rw [hactA_mul u v]
          induction z using TensorProduct.induction_on with
          | zero => rw [map_zero, map_zero, map_zero]
          | tmul c y => simp
          | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
        refine ⟨?_, ?_⟩
        · rw [hmul a b]; exact (iha _ (ihb s hs).1).1
        · rw [mul_inv_rev, hmul b⁻¹ a⁻¹]; exact (ihb _ (iha s hs).2).2
      · intro a _ iha s hs
        exact ⟨(iha s hs).2, by rw [inv_inv]; exact (iha s hs).1⟩
    intro g t ht; exact (hinv_all g t ht).1
  exact ⟨k₀, step5_inj_of_right_inv valA hvalA_inj actKLbar hKLbar_fix actA hactA_val hactA_inv
    Φ_Lbar Φ_inv_Lbar q₀ hΦ_comm_G hΦ_inv_comm_G k₀ (hbase_μ k₀) hIk₀_inv_right⟩

private noncomputable def orbitSwapPow {Lbar RLbar : Type}
    [Field Lbar] [CommRing RLbar] [Algebra Lbar RLbar] :
    ∀ k, Rpow Lbar RLbar k ≃ₐ[Lbar] Rpow Lbar RLbar k :=
  Nat.rec AlgEquiv.refl (fun _ sk =>
    Algebra.TensorProduct.congr sk (Algebra.TensorProduct.comm Lbar RLbar RLbar))

private lemma orbitSpecPow_swap_inv
    {Lbar ALbar RLbar G : Type}
    [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar]
    [CommRing RLbar] [Algebra Lbar RLbar] [Group G]
    (actA : G → ALbar ≃ₐ[Lbar] ALbar)
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar)
    (autQ : (RLbar →ₐ[Lbar] Lbar) → (ALbar ≃ₐ[Lbar] ALbar))
    (hautQ_apply : ∀ q y, autQ q y = specALbarDef q (Φ_Lbar y))
    (hautQ_inv_apply : ∀ q y, (autQ q)⁻¹ y = specALbarDef q (Φ_inv_Lbar y))
    (hspec_μ : ∀ (k : ℕ) (w : Rpow Lbar RLbar k →ₐ[Lbar] Lbar),
      ∃ e : ALbar ≃ₐ[Lbar] ALbar,
        e.toAlgHom = (orbitSpecPow k w).comp (orbitMu Φ_Lbar Φ_inv_Lbar k) ∧
        (∀ g : G, e * actA g = actA g * e) ∧
        (∀ q : RLbar →ₐ[Lbar] Lbar, e * autQ q = autQ q * e)) :
    ∀ (k : ℕ) (w : Rpow Lbar RLbar k →ₐ[Lbar] Lbar) (e : ALbar ≃ₐ[Lbar] ALbar),
      e.toAlgHom = (orbitSpecPow k w).comp (orbitMu Φ_Lbar Φ_inv_Lbar k) →
      e⁻¹.toAlgHom = (orbitSpecPow k (w.comp (orbitSwapPow k).toAlgHom)).comp (orbitMu Φ_Lbar Φ_inv_Lbar k) := by
  intro k
  induction k with
  | zero =>
    intro w e he
    have h1 : e = 1 := by
      apply AlgEquiv.ext; intro y
      have := AlgHom.congr_fun he y
      change e y = (orbitSpecPow 0 w) (y ⊗ₜ[Lbar] (1 : Lbar)) at this
      simpa [orbitSpecPow] using this
    subst h1; apply AlgHom.ext; intro y
    change y = (orbitSpecPow 0 _) (y ⊗ₜ[Lbar] (1 : Lbar))
    simp [orbitSpecPow]
  | succ k ih =>
    intro w e he
    let wL := w.comp (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar))
    let wR1 := w.comp ((Algebra.TensorProduct.includeRight (R := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)).comp
      (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := RLbar) (B := RLbar)))
    let wR2 := w.comp ((Algebra.TensorProduct.includeRight (R := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)).comp
      (Algebra.TensorProduct.includeRight (R := Lbar) (A := RLbar) (B := RLbar)))
    obtain ⟨eL, heL, _, heL_Q⟩ := hspec_μ k wL
    have he_form : e = eL * (autQ wR1)⁻¹ * autQ wR2 := by
      apply AlgEquiv.ext; intro y
      have h1 := AlgHom.congr_fun he y
      change e y = ((orbitSpecPow (k + 1) w).comp (orbitMu Φ_Lbar Φ_inv_Lbar (k + 1))) y at h1
      have h2 := AlgHom.congr_fun (orbitSpecPow_succ_orbitMu Φ_Lbar Φ_inv_Lbar k w) y
      rw [h1, h2]
      change ((orbitSpecPow k wL).comp (orbitMu Φ_Lbar Φ_inv_Lbar k))
        (specALbarDef wR1 (Φ_inv_Lbar (specALbarDef wR2 (Φ_Lbar y)))) = (eL * (autQ wR1)⁻¹ * autQ wR2) y
      rw [← AlgHom.congr_fun heL, ← hautQ_apply wR2 y, ← hautQ_inv_apply wR1]; rfl
    let w' := w.comp (orbitSwapPow (k + 1)).toAlgHom
    have hw'L : w'.comp (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)) =
        wL.comp (orbitSwapPow k).toAlgHom := by
      apply AlgHom.ext; intro r'
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, w', wL,
        Algebra.TensorProduct.includeLeft_apply]
      change w ((orbitSwapPow k) r' ⊗ₜ[Lbar] (Algebra.TensorProduct.comm Lbar RLbar RLbar) 1) = _
      rw [map_one]; rfl
    have hw'R1 : w'.comp ((Algebra.TensorProduct.includeRight (R := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)).comp
        (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := RLbar) (B := RLbar))) = wR2 := by
      apply AlgHom.ext; intro s
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, w', wR2,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply]
      change w ((orbitSwapPow k) 1 ⊗ₜ[Lbar] ((1 : RLbar) ⊗ₜ[Lbar] s)) = _
      rw [map_one]; rfl
    have hw'R2 : w'.comp ((Algebra.TensorProduct.includeRight (R := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)).comp
        (Algebra.TensorProduct.includeRight (R := Lbar) (A := RLbar) (B := RLbar))) = wR1 := by
      apply AlgHom.ext; intro s
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, w', wR1,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply]
      change w ((orbitSwapPow k) 1 ⊗ₜ[Lbar] (s ⊗ₜ[Lbar] (1 : RLbar))) = _
      rw [map_one]; rfl
    have heL_inv := ih wL eL heL
    have he_inv_eq : e⁻¹ = eL⁻¹ * (autQ wR2)⁻¹ * autQ wR1 := by
      rw [he_form, mul_inv_rev, mul_inv_rev, inv_inv]
      have hc2 : eL⁻¹ * (autQ wR2)⁻¹ = (autQ wR2)⁻¹ * eL⁻¹ := by
        have h := heL_Q wR2
        calc eL⁻¹ * (autQ wR2)⁻¹ = (autQ wR2 * eL)⁻¹ := (mul_inv_rev _ _).symm
          _ = (eL * autQ wR2)⁻¹ := by rw [h]
          _ = (autQ wR2)⁻¹ * eL⁻¹ := mul_inv_rev _ _
      have hc3 : eL⁻¹ * autQ wR1 = autQ wR1 * eL⁻¹ := by
        calc eL⁻¹ * autQ wR1 = eL⁻¹ * (autQ wR1 * eL) * eL⁻¹ := by group
          _ = eL⁻¹ * (eL * autQ wR1) * eL⁻¹ := by rw [heL_Q wR1]
          _ = autQ wR1 * eL⁻¹ := by group
      calc (autQ wR2)⁻¹ * (autQ wR1 * eL⁻¹) = (autQ wR2)⁻¹ * (eL⁻¹ * autQ wR1) := by rw [hc3]
        _ = ((autQ wR2)⁻¹ * eL⁻¹) * autQ wR1 := by rw [mul_assoc]
        _ = eL⁻¹ * (autQ wR2)⁻¹ * autQ wR1 := by rw [← hc2]
    rw [he_inv_eq]
    change (eL⁻¹ * (autQ wR2)⁻¹ * autQ wR1).toAlgHom = (orbitSpecPow (k + 1) w').comp (orbitMu Φ_Lbar Φ_inv_Lbar (k + 1))
    rw [orbitSpecPow_succ_orbitMu, hw'L, hw'R1, hw'R2, ← heL_inv]
    apply AlgHom.ext; intro y
    change eL⁻¹ ((autQ wR2)⁻¹ (autQ wR1 y)) = eL⁻¹ (specALbarDef wR2 (Φ_inv_Lbar (specALbarDef wR1 (Φ_Lbar y))))
    rw [hautQ_apply wR1 y, hautQ_inv_apply wR2]

private lemma orbitSpecPow_comm
    {Lbar ALbar RLbar G : Type}
    [Field Lbar] [CommRing ALbar] [Algebra Lbar ALbar]
    [CommRing RLbar] [Algebra Lbar RLbar] [Group G]
    (actA : G → ALbar ≃ₐ[Lbar] ALbar)
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar)
    (autQ : (RLbar →ₐ[Lbar] Lbar) → (ALbar ≃ₐ[Lbar] ALbar))
    (hautQ_apply : ∀ q y, autQ q y = specALbarDef q (Φ_Lbar y))
    (hautQ_inv_apply : ∀ q y, (autQ q)⁻¹ y = specALbarDef q (Φ_inv_Lbar y))
    (hspec_μ : ∀ (k : ℕ) (w : Rpow Lbar RLbar k →ₐ[Lbar] Lbar),
      ∃ e : ALbar ≃ₐ[Lbar] ALbar,
        e.toAlgHom = (orbitSpecPow k w).comp (orbitMu Φ_Lbar Φ_inv_Lbar k) ∧
        (∀ g : G, e * actA g = actA g * e) ∧
        (∀ q : RLbar →ₐ[Lbar] Lbar, e * autQ q = autQ q * e))
    (eu : ALbar ≃ₐ[Lbar] ALbar) (heu_Q : ∀ q : RLbar →ₐ[Lbar] Lbar, eu * autQ q = autQ q * eu) :
    ∀ (k : ℕ) (w : Rpow Lbar RLbar k →ₐ[Lbar] Lbar) (ew : ALbar ≃ₐ[Lbar] ALbar),
      ew.toAlgHom = (orbitSpecPow k w).comp (orbitMu Φ_Lbar Φ_inv_Lbar k) → eu * ew = ew * eu := by
  intro k
  induction k with
  | zero =>
    intro w ew hew
    have h1 : ew = 1 := by
      apply AlgEquiv.ext; intro b
      have := AlgHom.congr_fun hew b
      change ew b = (orbitSpecPow 0 w) (b ⊗ₜ[Lbar] (1 : Lbar)) at this
      simpa [orbitSpecPow] using this
    rw [h1, mul_one, one_mul]
  | succ k ihk =>
    intro w ew hew
    let wL := w.comp (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar))
    let wR1 := w.comp ((Algebra.TensorProduct.includeRight (R := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)).comp
      (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := RLbar) (B := RLbar)))
    let wR2 := w.comp ((Algebra.TensorProduct.includeRight (R := Lbar) (A := Rpow Lbar RLbar k) (B := RLbar ⊗[Lbar] RLbar)).comp
      (Algebra.TensorProduct.includeRight (R := Lbar) (A := RLbar) (B := RLbar)))
    obtain ⟨eL, heL, _, _⟩ := hspec_μ k wL
    have hew_form : ew = eL * (autQ wR1)⁻¹ * autQ wR2 := by
      apply AlgEquiv.ext; intro b
      have h1 := AlgHom.congr_fun hew b
      change ew b = ((orbitSpecPow (k + 1) w).comp (orbitMu Φ_Lbar Φ_inv_Lbar (k + 1))) b at h1
      have h2 := AlgHom.congr_fun (orbitSpecPow_succ_orbitMu Φ_Lbar Φ_inv_Lbar k w) b
      rw [h1, h2]
      change ((orbitSpecPow k wL).comp (orbitMu Φ_Lbar Φ_inv_Lbar k))
        (specALbarDef wR1 (Φ_inv_Lbar (specALbarDef wR2 (Φ_Lbar b)))) = (eL * (autQ wR1)⁻¹ * autQ wR2) b
      rw [← AlgHom.congr_fun heL, ← hautQ_apply wR2 b, ← hautQ_inv_apply wR1]; rfl
    have hcomm_L : eu * eL = eL * eu := ihk wL eL heL
    have hcomm_R1 : eu * (autQ wR1)⁻¹ = (autQ wR1)⁻¹ * eu := by
      calc eu * (autQ wR1)⁻¹ = (autQ wR1)⁻¹ * (autQ wR1 * eu) * (autQ wR1)⁻¹ := by group
        _ = (autQ wR1)⁻¹ * (eu * autQ wR1) * (autQ wR1)⁻¹ := by rw [← heu_Q wR1]
        _ = (autQ wR1)⁻¹ * eu := by group
    rw [hew_form]
    calc eu * (eL * (autQ wR1)⁻¹ * autQ wR2)
        = (eu * eL) * (autQ wR1)⁻¹ * autQ wR2 := by group
      _ = eL * (eu * (autQ wR1)⁻¹) * autQ wR2 := by rw [hcomm_L]; group
      _ = eL * (autQ wR1)⁻¹ * (eu * autQ wR2) := by rw [hcomm_R1]; group
      _ = eL * (autQ wR1)⁻¹ * autQ wR2 * eu := by rw [heu_Q wR2]; group

private lemma step67_bounded_AD
    {Lbar ALbar RLbar G : Type}
    [Field Lbar] [IsAlgClosed Lbar]
    [CommRing ALbar] [IsDomain ALbar] [Algebra Lbar ALbar] [Algebra.FiniteType Lbar ALbar]
    [CommRing RLbar] [IsDomain RLbar] [Algebra Lbar RLbar] [Algebra.FiniteType Lbar RLbar]
    [Group G]
    (actA : G → ALbar ≃ₐ[Lbar] ALbar)
    (hactA_inv : ∀ g : G, actA g⁻¹ = (actA g)⁻¹)
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] RLbar)
    (autQ : (RLbar →ₐ[Lbar] Lbar) → (ALbar ≃ₐ[Lbar] ALbar))
    (hautQ_apply : ∀ q y, autQ q y = specALbarDef q (Φ_Lbar y))
    (hautQ_inv_apply : ∀ q y, (autQ q)⁻¹ y = specALbarDef q (Φ_inv_Lbar y))
    (hspec_μ : ∀ (k : ℕ) (w : Rpow Lbar RLbar k →ₐ[Lbar] Lbar),
      ∃ e : ALbar ≃ₐ[Lbar] ALbar,
        e.toAlgHom = (orbitSpecPow k w).comp (orbitMu Φ_Lbar Φ_inv_Lbar k) ∧
        (∀ g : G, e * actA g = actA g * e) ∧
        (∀ q : RLbar →ₐ[Lbar] Lbar, e * autQ q = autQ q * e))
    (k₀ : ℕ)
    (hθ_inj : Function.Injective
      (Algebra.TensorProduct.lift
        (Algebra.TensorProduct.includeLeft (R := Lbar) (S := Lbar) (A := ALbar) (B := Rpow Lbar RLbar k₀))
        (orbitMu Φ_Lbar Φ_inv_Lbar k₀) (fun _ _ => Commute.all _ _)))
    {r : ℕ} (genA : Fin r → ALbar) :
    ∃ (AD : Submodule Lbar ALbar), FiniteDimensional Lbar AD ∧
      ∀ (g : G) (j : Fin r), actA g (genA j) ∈ AD := by
  classical
  let μ := orbitMu Φ_Lbar Φ_inv_Lbar
  let specPow := fun (k : ℕ) (w : Rpow Lbar RLbar k →ₐ[Lbar] Lbar) =>
    orbitSpecPow (Lbar := Lbar) (ALbar := ALbar) (RLbar := RLbar) k w
  let specALbar := fun (q : RLbar →ₐ[Lbar] Lbar) =>
    specALbarDef (Lbar := Lbar) (ALbar := ALbar) (RLbar := RLbar) q
  let θ : ALbar ⊗[Lbar] ALbar →ₐ[Lbar] ALbar ⊗[Lbar] Rpow Lbar RLbar k₀ :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (μ k₀) (fun _ _ => Commute.all _ _)
  haveI : IsDomain (ALbar ⊗[Lbar] ALbar) := tensor_isDomain_of_algClosed
  haveI : IsDomain (Rpow Lbar RLbar k₀) := isDomain_Rpow k₀
  haveI : IsDomain (ALbar ⊗[Lbar] Rpow Lbar RLbar k₀) := tensor_isDomain_of_algClosed
  haveI : Algebra.FiniteType Lbar (Rpow Lbar RLbar k₀) := finiteType_Rpow k₀
  haveI : Algebra.FiniteType Lbar (ALbar ⊗[Lbar] ALbar) := finiteType_tensorProduct
  haveI : Algebra.FiniteType Lbar (ALbar ⊗[Lbar] Rpow Lbar RLbar k₀) := finiteType_tensorProduct
  obtain ⟨F, hF_ne, hF_lift⟩ := dominant_open_image θ hθ_inj
  -- Pick `x₀ : ALbar →ₐ[Lbar] Lbar` such that `f₀ := (x₀ ⊗ id) F ∈ ALbar` is NONZERO!
  let bAL := Basis.ofVectorSpace Lbar ALbar
  have hF_coord_ne : tensorCoordMap bAL F ≠ 0 := fun h0 =>
    hF_ne (tensorCoordMap_injective bAL (by simpa using h0))
  obtain ⟨α₀, hα₀⟩ := Finsupp.support_nonempty_iff.mpr hF_coord_ne
  obtain ⟨x₀, hx₀_ne⟩ := nullstellensatz_domain (F := Lbar) (b := tensorCoordMap bAL F α₀) (Finsupp.mem_support_iff.mp hα₀)
  let evX₀ : ALbar ⊗[Lbar] ALbar →ₐ[Lbar] ALbar :=
    Algebra.TensorProduct.lift ((Algebra.ofId Lbar ALbar).comp x₀) (AlgHom.id Lbar ALbar)
      (fun _ _ => Commute.all _ _)
  let f₀ : ALbar := evX₀ F
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have h1_all : ∀ z : ALbar ⊗[Lbar] ALbar, bAL.repr (evX₀ z) α₀ = x₀ (tensorCoordMap bAL z α₀) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul y₁ y₂ =>
        change bAL.repr (algebraMap Lbar ALbar (x₀ y₁) * y₂) α₀ = x₀ (tensorCoordMap bAL (y₁ ⊗ₜ[Lbar] y₂) α₀)
        rw [tensorCoordMap_tmul_apply, ← Algebra.smul_def, map_smul, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
    have h1 := h1_all F
    change evX₀ F = 0 at h0
    rw [h0, map_zero] at h1
    exact hx₀_ne h1.symm
  -- Helper: any `y : ALbar →ₐ[Lbar] Lbar` with `y f₀ ≠ 0` lifts to `w : Rpow k₀ →ₐ[Lbar] Lbar` with `y = x₀ ∘ e_w`!
  have hlift_orbit : ∀ y : ALbar →ₐ[Lbar] Lbar, y f₀ ≠ 0 →
      ∃ w : Rpow Lbar RLbar k₀ →ₐ[Lbar] Lbar, y = x₀.comp ((specPow k₀ w).comp (μ k₀)) := by
    intro y hy
    let xy : ALbar ⊗[Lbar] ALbar →ₐ[Lbar] Lbar :=
      Algebra.TensorProduct.lift x₀ y (fun _ _ => Commute.all _ _)
    have hxy_F : xy F ≠ 0 := by
      have h1_all : ∀ z : ALbar ⊗[Lbar] ALbar, xy z = y (evX₀ z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, map_zero]
        | tmul y₁ y₂ =>
          simp only [xy, evX₀, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.id_apply,
            Algebra.ofId_apply, map_mul, y.commutes]; rfl
        | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      rw [h1_all F]; exact hy
    obtain ⟨q, hq⟩ := hF_lift xy hxy_F
    let w : Rpow Lbar RLbar k₀ →ₐ[Lbar] Lbar := q.comp Algebra.TensorProduct.includeRight
    have hq_left : q.comp Algebra.TensorProduct.includeLeft = x₀ := by
      apply AlgHom.ext; intro a
      have := AlgHom.congr_fun hq (a ⊗ₜ[Lbar] (1 : ALbar))
      simpa [θ, xy] using this
    refine ⟨w, ?_⟩
    apply AlgHom.ext; intro a
    have h1 := AlgHom.congr_fun hq ((1 : ALbar) ⊗ₜ[Lbar] a)
    have h2 : q (θ ((1 : ALbar) ⊗ₜ[Lbar] a)) = q (μ k₀ a) := by
      simp only [θ, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply, map_mul]
      rw [← Algebra.TensorProduct.one_def, map_one, one_mul]
    have h3 : xy ((1 : ALbar) ⊗ₜ[Lbar] a) = y a := by simp [xy]
    rw [AlgHom.comp_apply, h2, h3] at h1
    rw [← h1]
    have h4 : ∀ u : ALbar ⊗[Lbar] Rpow Lbar RLbar k₀,
        q u = x₀ (specPow k₀ w u) := by
      intro u
      have hcomp : q = x₀.comp (specPow k₀ w) := by
        apply Algebra.TensorProduct.ext'; intro y' r'
        have hq_y' : q (y' ⊗ₜ[Lbar] (1 : Rpow Lbar RLbar k₀)) = x₀ y' := AlgHom.congr_fun hq_left y'
        have hq_r' : q ((1 : ALbar) ⊗ₜ[Lbar] r') = w r' := rfl
        rw [show y' ⊗ₜ[Lbar] r' = (y' ⊗ₜ[Lbar] (1 : Rpow Lbar RLbar k₀)) * ((1 : ALbar) ⊗ₜ[Lbar] r') by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul, hq_y', hq_r']
        simp only [AlgHom.comp_apply, specPow, orbitSpecPow, Algebra.TensorProduct.lift_tmul,
          AlgHom.id_apply, Algebra.ofId_apply, map_mul, x₀.commutes, map_one, mul_one, one_mul,
          Algebra.id.map_eq_id, RingHom.id_apply]
      exact AlgHom.congr_fun hcomp u
    exact h4 (μ k₀ a)
  have hspec_swap := orbitSpecPow_swap_inv actA Φ_Lbar Φ_inv_Lbar autQ hautQ_apply hautQ_inv_apply hspec_μ
  -- Build the FIXED finite-dimensional `Lbar`-subspace `A_D ⊆ ALbar` containing all `e_{w₂} (e_{w₁}⁻¹ (genA j))`!
  let μ2 : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] (Rpow Lbar RLbar k₀ ⊗[Lbar] Rpow Lbar RLbar k₀) :=
    (Algebra.TensorProduct.assoc Lbar ALbar (Rpow Lbar RLbar k₀) (Rpow Lbar RLbar k₀)).toAlgHom.comp
      ((Algebra.TensorProduct.map (μ k₀) (AlgHom.id Lbar (Rpow Lbar RLbar k₀))).comp (μ k₀))
  let bR2 := Basis.ofVectorSpace Lbar (Rpow Lbar RLbar k₀ ⊗[Lbar] Rpow Lbar RLbar k₀)
  let genAD : Finset ALbar :=
    Finset.univ.biUnion fun j : Fin r =>
      (tensorCoordMap bR2 (μ2 (genA j))).support.image (tensorCoordMap bR2 (μ2 (genA j)))
  let AD : Submodule Lbar ALbar := Submodule.span Lbar (genAD : Set ALbar)
  haveI : FiniteDimensional Lbar AD := FiniteDimensional.span_of_finite Lbar genAD.finite_toSet
  have hact_mem_AD : ∀ (g : G) (j : Fin r), actA g (genA j) ∈ AD := by
    intro g j
    have hprod_ne : f₀ * actA g⁻¹ f₀ ≠ 0 :=
      mul_ne_zero hf₀_ne (fun h0 => hf₀_ne ((actA g⁻¹).injective (by simpa using h0)))
    obtain ⟨y, hy⟩ := nullstellensatz_domain (F := Lbar) hprod_ne
    rw [map_mul] at hy
    have hy1 : y f₀ ≠ 0 := left_ne_zero_of_mul hy
    have hy2 : (y.comp (actA g⁻¹).toAlgHom) f₀ ≠ 0 := right_ne_zero_of_mul hy
    obtain ⟨w₂, hw₂⟩ := hlift_orbit y hy1
    obtain ⟨w₁, hw₁⟩ := hlift_orbit (y.comp (actA g⁻¹).toAlgHom) hy2
    obtain ⟨e₂, he₂, he₂_G, he₂_Q⟩ := hspec_μ k₀ w₂
    obtain ⟨e₁, he₁, he₁_G, he₁_Q⟩ := hspec_μ k₀ w₁
    have hact_eq : actA g = e₂ * e₁⁻¹ := by
      have hx₀_eq : x₀.comp (actA g).toAlgHom = x₀.comp (e₂ * e₁⁻¹).toAlgHom := by
        have h1 : y.comp (actA g⁻¹).toAlgHom = x₀.comp e₁.toAlgHom := by rw [he₁]; exact hw₁
        have h2 : y = x₀.comp e₂.toAlgHom := by rw [he₂]; exact hw₂
        apply AlgHom.ext; intro a
        have h3 := AlgHom.congr_fun h1 (e₁⁻¹ (actA g a))
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
          AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe] at h3
        have he1_cancel : e₁ (e₁⁻¹ (actA g a)) = actA g a := e₁.apply_symm_apply (actA g a)
        rw [he1_cancel] at h3
        have hcomm1 : actA g⁻¹ * e₁⁻¹ = e₁⁻¹ * actA g⁻¹ := by
          have := he₁_G g⁻¹
          calc actA g⁻¹ * e₁⁻¹ = e₁⁻¹ * (e₁ * actA g⁻¹) * e₁⁻¹ := by group
            _ = e₁⁻¹ * (actA g⁻¹ * e₁) * e₁⁻¹ := by rw [this]
            _ = e₁⁻¹ * actA g⁻¹ := by group
        have hact_cancel : actA g⁻¹ (e₁⁻¹ (actA g a)) = e₁⁻¹ a := by
          calc actA g⁻¹ (e₁⁻¹ (actA g a)) = (actA g⁻¹ * e₁⁻¹) (actA g a) := rfl
            _ = (e₁⁻¹ * actA g⁻¹) (actA g a) := by rw [hcomm1]
            _ = e₁⁻¹ ((actA g⁻¹ * actA g) a) := rfl
            _ = e₁⁻¹ a := by rw [hactA_inv g, inv_mul_cancel, AlgEquiv.one_apply]
        rw [hact_cancel, h2] at h3
        exact h3.symm
      have hagree_open : ∀ (a : ALbar) (y' : ALbar →ₐ[Lbar] Lbar), y' f₀ ≠ 0 →
          y' (actA g a) = y' ((e₂ * e₁⁻¹) a) := by
        intro a y' hy'
        obtain ⟨u, hu⟩ := hlift_orbit y' hy'
        obtain ⟨eu, heu, heu_G, heu_Q⟩ := hspec_μ k₀ u
        have hy'_eq : y' = x₀.comp eu.toAlgHom := by rw [heu]; exact hu
        have heu_comm_e := orbitSpecPow_comm actA Φ_Lbar Φ_inv_Lbar autQ hautQ_apply hautQ_inv_apply hspec_μ eu heu_Q
        have hcomm_e1 : eu * e₁⁻¹ = e₁⁻¹ * eu := by
          have h := heu_comm_e k₀ w₁ e₁ he₁
          calc eu * e₁⁻¹ = e₁⁻¹ * (e₁ * eu) * e₁⁻¹ := by group
            _ = e₁⁻¹ * (eu * e₁) * e₁⁻¹ := by rw [h]
            _ = e₁⁻¹ * eu := by group
        have hcomm_e2 : eu * e₂ = e₂ * eu := heu_comm_e k₀ w₂ e₂ he₂
        have hcomm_21 : eu * (e₂ * e₁⁻¹) = (e₂ * e₁⁻¹) * eu := by
          calc eu * (e₂ * e₁⁻¹) = (eu * e₂) * e₁⁻¹ := by group
            _ = e₂ * (eu * e₁⁻¹) := by rw [hcomm_e2]; group
            _ = (e₂ * e₁⁻¹) * eu := by rw [hcomm_e1]; group
        rw [hy'_eq]
        change x₀ (eu (actA g a)) = x₀ (eu ((e₂ * e₁⁻¹) a))
        conv_lhs => rw [← AlgEquiv.mul_apply, heu_G g, AlgEquiv.mul_apply]
        conv_rhs => rw [← AlgEquiv.mul_apply, hcomm_21, AlgEquiv.mul_apply]
        exact AlgHom.congr_fun hx₀_eq (eu a)
      apply AlgEquiv.ext; intro a
      have hprod0 : f₀ * (actA g a - (e₂ * e₁⁻¹) a) = 0 := by
        by_contra hne
        obtain ⟨y', hy'⟩ := nullstellensatz_domain (F := Lbar) hne
        rw [map_mul, map_sub] at hy'
        have hy'f : y' f₀ ≠ 0 := left_ne_zero_of_mul hy'
        have hsub0 : y' (actA g a) - y' ((e₂ * e₁⁻¹) a) = 0 := sub_eq_zero.mpr (hagree_open a y' hy'f)
        exact right_ne_zero_of_mul hy' hsub0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hf₀_ne)
    let w₁' : Rpow Lbar RLbar k₀ →ₐ[Lbar] Lbar := w₁.comp (orbitSwapPow k₀).toAlgHom
    have he₁_inv : e₁⁻¹.toAlgHom = (specPow k₀ w₁').comp (μ k₀) := hspec_swap k₀ w₁ e₁ he₁
    let w21 : Rpow Lbar RLbar k₀ ⊗[Lbar] Rpow Lbar RLbar k₀ →ₐ[Lbar] Lbar :=
      Algebra.TensorProduct.lift w₂ w₁' (fun _ _ => Commute.all _ _)
    let spec2 : ALbar ⊗[Lbar] (Rpow Lbar RLbar k₀ ⊗[Lbar] Rpow Lbar RLbar k₀) →ₐ[Lbar] ALbar :=
      Algebra.TensorProduct.lift (AlgHom.id Lbar ALbar) ((Algebra.ofId Lbar ALbar).comp w21)
        (fun _ _ => Commute.all _ _)
    have hcomp2 : (e₂ * e₁⁻¹) (genA j) = spec2 (μ2 (genA j)) := by
      have hA2 : spec2.comp (Algebra.TensorProduct.assoc Lbar ALbar (Rpow Lbar RLbar k₀) (Rpow Lbar RLbar k₀)).toAlgHom =
          Algebra.TensorProduct.lift (specPow k₀ w₂) ((Algebra.ofId Lbar ALbar).comp w₁')
            (fun _ _ => Commute.all _ _) := by
        apply Algebra.TensorProduct.ext'; intro v r₂
        induction v using TensorProduct.induction_on with
        | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
        | tmul y₃ r₁ =>
          change y₃ * algebraMap Lbar ALbar (w₂ r₁ * w₁' r₂) =
            y₃ * algebraMap Lbar ALbar (w₂ r₁) * algebraMap Lbar ALbar (w₁' r₂)
          rw [map_mul, mul_assoc]
        | add v₁ v₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
      have hμ2_eq : spec2.comp μ2 = e₂.toAlgHom.comp e₁⁻¹.toAlgHom := by
        change spec2.comp ((Algebra.TensorProduct.assoc Lbar ALbar (Rpow Lbar RLbar k₀) (Rpow Lbar RLbar k₀)).toAlgHom.comp
          ((Algebra.TensorProduct.map (μ k₀) (AlgHom.id Lbar (Rpow Lbar RLbar k₀))).comp (μ k₀))) = _
        rw [← AlgHom.comp_assoc spec2, hA2, ← AlgHom.comp_assoc, lift_comp_map_id, ← he₂,
          ← comp_specALbarDef, AlgHom.comp_assoc]
        exact congr_arg (e₂.toAlgHom.comp ·) he₁_inv.symm
      exact (AlgHom.congr_fun hμ2_eq (genA j)).symm
    rw [hact_eq, hcomp2]
    have hrec := tensorCoordMap_reconstruct bR2 (μ2 (genA j))
    rw [← hrec, Finsupp.sum, map_sum]
    refine Submodule.sum_mem AD fun α hα => ?_
    simp only [spec2, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
      Algebra.ofId_apply, mul_comm _ (algebraMap Lbar ALbar _), ← Algebra.smul_def]
    refine Submodule.smul_mem AD _ (Submodule.subset_span (Finset.mem_coe.mpr ?_))
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hα⟩
  exact ⟨AD, inferInstance, hact_mem_AD⟩

private lemma exists_finDim_W_of_bounded_AD
    {A R Lbar ALbar : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field Lbar] [IsAlgClosed Lbar] [Algebra ℂ Lbar]
    [CommRing ALbar] [Algebra Lbar ALbar] [Algebra ℂ ALbar] [IsScalarTower ℂ Lbar ALbar]
    (p₀ : R →ₐ[ℂ] ℂ) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A)) (hφ₀ : φ p₀ = 1)
    (hG_comm : ∀ g₁ ∈ Subgroup.closure (Set.range φ), ∀ g₂ ∈ Subgroup.closure (Set.range φ), g₁ * g₂ = g₂ * g₁)
    (iotaALbar : A →ₐ[ℂ] ALbar) (hiotaALbar_inj : Function.Injective iotaALbar)
    (actA : Subgroup.closure (Set.range φ) → ALbar ≃ₐ[Lbar] ALbar)
    (hactA_iota : ∀ (g : Subgroup.closure (Set.range φ)) (a : A), actA g (iotaALbar a) = iotaALbar (g.1 a))
    (hactA_mul : ∀ g₁ g₂, actA (g₁ * g₂) = actA g₁ * actA g₂)
    (hactA_one : actA 1 = 1)
    (Φ_Lbar Φ_inv_Lbar : ALbar →ₐ[Lbar] ALbar ⊗[Lbar] (Lbar ⊗[ℂ] R))
    (hΦ_Lbar_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
      specALbarDef (evRLbarDef p) (Φ_Lbar y) = actA ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ y)
    (hΦ_inv_Lbar_spec : ∀ (p : R →ₐ[ℂ] ℂ) (y : ALbar),
      specALbarDef (evRLbarDef p) (Φ_inv_Lbar y) =
        actA ⟨(φ p)⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨p, rfl⟩)⟩ y)
    {r : ℕ} (x : Fin r → A) (hx_gen : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (AD : Submodule Lbar ALbar) (hAD_fin : FiniteDimensional Lbar AD)
    (hact_mem_AD : ∀ (g : Subgroup.closure (Set.range φ)) (j : Fin r), actA g (iotaALbar (x j)) ∈ AD) :
    let G := Subgroup.closure (Set.range φ)
    ∃ (W : Submodule ℂ A), FiniteDimensional ℂ W ∧
      Algebra.adjoin ℂ (W : Set A) = ⊤ ∧
      ∀ g ∈ G, ∀ w ∈ W, g w ∈ W := by
  classical
  intro G
  let RLbar := Lbar ⊗[ℂ] R
  haveI : FiniteDimensional Lbar AD := hAD_fin
  have hRLbar_dense : ∀ {V : Type} [AddCommGroup V] [Module Lbar V] (z : V ⊗[Lbar] RLbar),
      (∀ p : R →ₐ[ℂ] ℂ,
        TensorProduct.lift ((LinearMap.lsmul Lbar V).comp (evRLbarDef p).toLinearMap).flip z = 0) →
      z = 0 := fun z hz => rlbar_dense z hz
  let U : Submodule Lbar ALbar :=
    Submodule.span Lbar {y : ALbar | ∃ (g : G) (j : Fin r), y = actA g (iotaALbar (x j))}
  have hU_le_AD : U ≤ AD := by
    rw [Submodule.span_le]; rintro _ ⟨g, j, rfl⟩; exact hact_mem_AD g j
  haveI : FiniteDimensional Lbar U := Submodule.finiteDimensional_of_le hU_le_AD
  have hU_inv : ∀ (g : G) (u : ALbar), u ∈ U → actA g u ∈ U := by
    intro g u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨g', j, rfl⟩
      have hmul : actA g (actA g' (iotaALbar (x j))) = actA (g * g') (iotaALbar (x j)) := by
        rw [hactA_mul]; rfl
      rw [hmul]; exact Submodule.subset_span ⟨g * g', j, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem U
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem U ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem U c ha
  let ρU (g : G) : Module.End Lbar U :=
    { toFun := fun u => ⟨actA g u.1, hU_inv g u.1 u.2⟩
      map_add' := fun u₁ u₂ => Subtype.ext (map_add (actA g) u₁.1 u₂.1)
      map_smul' := fun c u => Subtype.ext (map_smul (actA g) c u.1) }
  have hρU_mul : ∀ g₁ g₂ : G, ρU (g₁ * g₂) = ρU g₁ * ρU g₂ := fun g₁ g₂ => by
    ext u; exact AlgEquiv.congr_fun (hactA_mul g₁ g₂) u.1
  have hρU_one : ρU 1 = 1 := by
    ext u; exact AlgEquiv.congr_fun hactA_one u.1
  have hρU_comm : ∀ g₁ g₂ : G, ρU g₁ * ρU g₂ = ρU g₂ * ρU g₁ := fun g₁ g₂ => by
    rw [← hρU_mul, ← hρU_mul, show g₁ * g₂ = g₂ * g₁ from Subtype.ext (hG_comm g₁.1 g₁.2 g₂.1 g₂.2)]
  obtain ⟨S_blk, hS_sup, hS_ne, hS_inv, hS_nil⟩ := simul_genEigenspace_decomp ρU hρU_comm
  have hblk_finC : ∀ B_α (hB_α : B_α ∈ S_blk),
      ∃ (s : Finset (Module.End Lbar B_α)),
        ∀ g : G, ∃ c : Module.End Lbar B_α → ℂ,
          ({ toFun := fun u => ⟨ρU g u.1, hS_inv B_α hB_α g u.1 u.2⟩
             map_add' := fun u₁ u₂ => Subtype.ext (map_add (ρU g) u₁.1 u₂.1)
             map_smul' := fun c u => Subtype.ext (map_smul (ρU g) c u.1) } : Module.End Lbar B_α) =
          ∑ T ∈ s, (algebraMap ℂ Lbar (c T)) • T := by
    intro B_α hB_mem
    have hB_nontriv : Nontrivial B_α := by
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hS_ne B_α hB_mem)
      exact ⟨⟨⟨u, hu⟩, 0, fun h => hu0 (congr_arg Subtype.val h)⟩⟩
    let resB (g : G) : Module.End Lbar B_α :=
      { toFun := fun u => ⟨ρU g u.1, hS_inv B_α hB_mem g u.1 u.2⟩
        map_add' := fun u₁ u₂ => Subtype.ext (map_add (ρU g) u₁.1 u₂.1)
        map_smul' := fun c u => Subtype.ext (map_smul (ρU g) c u.1) }
    exact finC_of_block_action p₀ φ hφ₀ hG_comm actA Φ_Lbar Φ_inv_Lbar
      hΦ_Lbar_spec hΦ_inv_Lbar_spec hRLbar_dense hB_nontriv
      (U.subtype.comp B_α.subtype) (Subtype.val_injective.comp Subtype.val_injective)
      resB (fun _ _ => rfl)
      (fun g₁ g₂ => by ext u; exact congr_arg Subtype.val (LinearMap.congr_fun (hρU_mul g₁ g₂) u.1))
      (by ext u; exact congr_arg Subtype.val (LinearMap.congr_fun hρU_one u.1))
      (fun g => by
        obtain ⟨c, hc⟩ := hS_nil B_α hB_mem g
        refine ⟨c, fun u => ?_⟩
        apply Subtype.ext
        have hpow : ∀ (k : ℕ) (w : B_α), (((resB g - c • 1) ^ k) w : U) = ((ρU g - c • 1) ^ k) w.1 := by
          intro k; induction k with
          | zero => intro w; rfl
          | succ k ihk => intro w; rw [pow_succ', pow_succ', LinearMap.mul_apply, LinearMap.mul_apply, ← ihk]; rfl
        rw [hpow (Module.finrank Lbar B_α) u]; exact hc u.1 u.2)
  choose sBlk hsBlk using hblk_finC
  have hu_orb_fin : ∀ u : U, ∃ (M : Submodule ℂ U), FiniteDimensional ℂ M ∧ ∀ g : G, ρU g u ∈ M := by
    intro u
    have hu_mem : u ∈ ⨆ B_α ∈ S_blk, B_α := by rw [hS_sup]; trivial
    obtain ⟨f, hf_sum⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (fun B_α : Submodule Lbar U => B_α) u).mp hu_mem
    let genU : Finset U :=
      (Finset.univ : Finset S_blk).biUnion fun B_α =>
        (sBlk B_α.1 B_α.2).image fun T => (T (f B_α.1) : U)
    let M : Submodule ℂ U := Submodule.span ℂ (genU : Set U)
    have hM_fin : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet genU)
    refine ⟨M, hM_fin, fun g => ?_⟩
    rw [← hf_sum, map_sum]
    refine Submodule.sum_mem M fun B_α hB_α => ?_
    obtain ⟨c, hc⟩ := hsBlk B_α hB_α g
    have happly := congr_arg (fun L : Module.End Lbar B_α => (L (f B_α) : U)) hc
    dsimp only at happly
    change ρU g (f B_α : U) = _ at happly
    rw [happly, LinearMap.sum_apply, AddSubmonoidClass.coe_finset_sum]
    refine Submodule.sum_mem M fun T hT => ?_
    rw [LinearMap.smul_apply, SetLike.val_smul, algebraMap_smul]
    refine Submodule.smul_mem M (c T) (Submodule.subset_span (Finset.mem_coe.mpr ?_))
    exact Finset.mem_biUnion.mpr ⟨⟨B_α, hB_α⟩, Finset.mem_univ _, Finset.mem_image_of_mem _ hT⟩
  have hx_mem_U : ∀ j : Fin r, iotaALbar (x j) ∈ U := fun j => by
    have h1 : iotaALbar (x j) = actA 1 (iotaALbar (x j)) := by rw [hactA_one, AlgEquiv.one_apply]
    exact Submodule.subset_span ⟨1, j, h1⟩
  choose Mj hMj_fin hMj_mem using fun j : Fin r => hu_orb_fin ⟨iotaALbar (x j), hx_mem_U j⟩
  let M_all : Submodule ℂ U := ⨆ j : Fin r, Mj j
  have hMall_fin : FiniteDimensional ℂ M_all := by
    haveI : ∀ j : Fin r, FiniteDimensional ℂ (Mj j) := hMj_fin
    have hgen : ∀ s : Finset (Fin r), FiniteDimensional ℂ (⨆ j ∈ s, Mj j : Submodule ℂ U) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · have hbot : (⨆ j ∈ (∅ : Finset (Fin r)), Mj j : Submodule ℂ U) = ⊥ := by simp
        rw [hbot]; infer_instance
      · intro a s' _ ih
        rw [Finset.iSup_insert]; haveI := ih; infer_instance
    have heq : M_all = ⨆ j ∈ (Finset.univ : Finset (Fin r)), Mj j := by simp [M_all]
    rw [heq]; exact hgen Finset.univ
  let W : Submodule ℂ A := Submodule.span ℂ {a : A | ∃ (g : G) (j : Fin r), a = g.1 (x j)}
  have hW_to_U : ∀ w ∈ W, iotaALbar w ∈ U := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨g, j, rfl⟩
      rw [← hactA_iota g (x j)]; exact Submodule.subset_span ⟨g, j, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem U
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem U ha hb
    · intro c a _ ha
      rw [map_smul, ← algebraMap_smul Lbar c]; exact Submodule.smul_mem U _ ha
  have hW_to_Mall : ∀ w (hw : w ∈ W), (⟨iotaALbar w, hW_to_U w hw⟩ : U) ∈ M_all := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨g, j, rfl⟩
      have h1 : (⟨iotaALbar (g.1 (x j)), hW_to_U (g.1 (x j)) (Submodule.subset_span ⟨g, j, rfl⟩)⟩ : U) =
          ρU g ⟨iotaALbar (x j), hx_mem_U j⟩ :=
        Subtype.ext (hactA_iota g (x j)).symm
      rw [h1]
      exact Submodule.mem_iSup_of_mem j (hMj_mem j g)
    · convert Submodule.zero_mem M_all; exact map_zero iotaALbar
    · intro a b ha hb iha ihb
      convert Submodule.add_mem M_all iha ihb; exact map_add iotaALbar a b
    · intro c a ha iha
      convert Submodule.smul_mem M_all c iha
      rw [Submodule.coe_smul_of_tower, map_smul]
  let embW : W →ₗ[ℂ] M_all :=
    { toFun := fun w => ⟨⟨iotaALbar w.1, hW_to_U w.1 w.2⟩, hW_to_Mall w.1 w.2⟩
      map_add' := fun w₁ w₂ => Subtype.ext (Subtype.ext (map_add iotaALbar w₁.1 w₂.1))
      map_smul' := fun c w => Subtype.ext (Subtype.ext (by
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, map_smul])) }
  have hembW_inj : Function.Injective embW := fun w₁ w₂ h => by
    apply Subtype.ext; apply hiotaALbar_inj
    exact congr_arg (fun z : M_all => z.1.1) h
  have hW_fin : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective embW hembW_inj
  refine ⟨W, hW_fin, ?_, ?_⟩
  · rw [eq_top_iff, ← hx_gen, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact Algebra.subset_adjoin (Submodule.subset_span ⟨1, j, rfl⟩)
  · intro g hg w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨g', j, rfl⟩
      exact Submodule.subset_span ⟨⟨g, hg⟩ * g', j, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem W
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem W ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem W c ha

private lemma exists_finiteDim_invariant_of_KLbar {A R Lbar KLbar : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field Lbar] [IsAlgClosed Lbar] [Algebra ℂ Lbar]
    [CommRing KLbar] [IsDomain KLbar] [Algebra Lbar KLbar] [Algebra ℂ KLbar] [IsScalarTower ℂ Lbar KLbar]
    (hKLbar_isField : IsField KLbar)
    (p₀ : R →ₐ[ℂ] ℂ) (Φ Φ_inv : A →ₐ[ℂ] A ⊗[ℂ] R) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A))
    (hφ₀ : φ p₀ = 1)
    (hG_comm : ∀ g₁ ∈ Subgroup.closure (Set.range φ), ∀ g₂ ∈ Subgroup.closure (Set.range φ), g₁ * g₂ = g₂ * g₁)
    (hΦ_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ a) = φ p a)
    (hΦ_inv_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ_inv a) = (φ p)⁻¹ a)
    {r : ℕ} (x : Fin r → A) (hx_gen : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (actKLbar : Subgroup.closure (Set.range φ) → KLbar ≃ₐ[Lbar] KLbar)
    (hactKLbar_one : actKLbar 1 = 1)
    (hactKLbar_mul : ∀ g₁ g₂, actKLbar (g₁ * g₂) = actKLbar g₁ * actKLbar g₂)
    (hKLbar_fix : ∀ z : KLbar, (∀ g : Subgroup.closure (Set.range φ), actKLbar g z = z) →
      z ∈ Set.range (algebraMap Lbar KLbar))
    (iotaA : A →ₐ[ℂ] KLbar) (hiotaA_inj : Function.Injective iotaA)
    (hact_iotaA : ∀ (g : Subgroup.closure (Set.range φ)) (a : A), actKLbar g (iotaA a) = iotaA (g.1 a)) :
    let G := Subgroup.closure (Set.range φ)
    ∃ (W : Submodule ℂ A), FiniteDimensional ℂ W ∧
      Algebra.adjoin ℂ (W : Set A) = ⊤ ∧
      ∀ g ∈ G, ∀ w ∈ W, g w ∈ W := by
  classical
  intro G
  let ALbar : Subalgebra Lbar KLbar := Algebra.adjoin Lbar (Set.range (fun j : Fin r => iotaA (x j)))
  have hiotaA_mem : ∀ a : A, iotaA a ∈ ALbar := by
    intro a
    have ha : a ∈ Algebra.adjoin ℂ (Set.range x) := by rw [hx_gen]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨j, rfl⟩; exact Algebra.subset_adjoin ⟨j, rfl⟩
    · intro c
      rw [iotaA.commutes, IsScalarTower.algebraMap_apply ℂ Lbar KLbar]
      exact Subalgebra.algebraMap_mem ALbar (algebraMap ℂ Lbar c)
    · intro a₁ a₂ _ _ h₁ h₂; rw [map_add]; exact Subalgebra.add_mem ALbar h₁ h₂
    · intro a₁ a₂ _ _ h₁ h₂; rw [map_mul]; exact Subalgebra.mul_mem ALbar h₁ h₂
  haveI : Algebra.FiniteType Lbar ALbar :=
    ⟨⟨Finset.univ.image (fun j : Fin r => (⟨iotaA (x j), Algebra.subset_adjoin ⟨j, rfl⟩⟩ : ALbar)), by
      rw [eq_top_iff]; rintro ⟨y, hy⟩ -
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      · intro c; exact Subalgebra.algebraMap_mem _ c
      · intro a₁ a₂ _ _ ih₁ ih₂; exact Subalgebra.add_mem _ ih₁ ih₂
      · intro a₁ a₂ _ _ ih₁ ih₂; exact Subalgebra.mul_mem _ ih₁ ih₂⟩⟩
  have hact_ALbar_mem : ∀ (g : G) (y : ALbar), actKLbar g y.1 ∈ ALbar := by
    intro g y
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ y.2
    · rintro _ ⟨j, rfl⟩; rw [hact_iotaA]; exact hiotaA_mem _
    · intro c; rw [(actKLbar g).commutes]; exact Subalgebra.algebraMap_mem ALbar c
    · intro a₁ a₂ _ _ h₁ h₂; rw [map_add]; exact Subalgebra.add_mem ALbar h₁ h₂
    · intro a₁ a₂ _ _ h₁ h₂; rw [map_mul]; exact Subalgebra.mul_mem ALbar h₁ h₂
  let actA (g : G) : ALbar ≃ₐ[Lbar] ALbar :=
    { toFun := fun y => ⟨actKLbar g y.1, hact_ALbar_mem g y⟩
      invFun := fun y => ⟨actKLbar g⁻¹ y.1, hact_ALbar_mem g⁻¹ y⟩
      left_inv := fun y => Subtype.ext (by
        change (actKLbar g⁻¹ * actKLbar g) y.1 = y.1
        rw [← hactKLbar_mul, inv_mul_cancel, hactKLbar_one, AlgEquiv.one_apply])
      right_inv := fun y => Subtype.ext (by
        change (actKLbar g * actKLbar g⁻¹) y.1 = y.1
        rw [← hactKLbar_mul, mul_inv_cancel, hactKLbar_one, AlgEquiv.one_apply])
      map_mul' := fun y₁ y₂ => Subtype.ext (map_mul (actKLbar g) y₁.1 y₂.1)
      map_add' := fun y₁ y₂ => Subtype.ext (map_add (actKLbar g) y₁.1 y₂.1)
      commutes' := fun c => Subtype.ext ((actKLbar g).commutes c) }
  let RLbar := Lbar ⊗[ℂ] R
  haveI : IsDomain RLbar := tensor_isDomain_of_algClosed
  haveI : Algebra.FiniteType Lbar RLbar := by
    obtain ⟨sR, hsR⟩ := ‹Algebra.FiniteType ℂ R›.out
    refine ⟨⟨sR.image (fun r' => (1 : Lbar) ⊗ₜ[ℂ] r'), ?_⟩⟩
    rw [eq_top_iff]; rintro t -
    induction t using TensorProduct.induction_on with
    | zero => exact Subalgebra.zero_mem _
    | tmul c r' =>
      have hr' : r' ∈ Algebra.adjoin ℂ (sR : Set R) := by rw [hsR]; trivial
      have h1 : (1 : Lbar) ⊗ₜ[ℂ] r' ∈ Algebra.adjoin Lbar ((sR.image (fun r'' => (1 : Lbar) ⊗ₜ[ℂ] r'') : Finset RLbar) : Set RLbar) := by
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr'
        · intro r'' hr''; exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr''))
        · intro z
          have : (1 : Lbar) ⊗ₜ[ℂ] algebraMap ℂ R z = algebraMap Lbar RLbar (algebraMap ℂ Lbar z) := by
            change (1 : Lbar) ⊗ₜ[ℂ] algebraMap ℂ R z = (algebraMap ℂ Lbar z) ⊗ₜ[ℂ] (1 : R)
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
          rw [this]; exact Subalgebra.algebraMap_mem _ _
        · intro r₁ r₂ _ _ h₁ h₂; rw [TensorProduct.tmul_add]; exact Subalgebra.add_mem _ h₁ h₂
        · intro r₁ r₂ _ _ h₁ h₂
          rw [show (1 : Lbar) ⊗ₜ[ℂ] (r₁ * r₂) = ((1 : Lbar) ⊗ₜ[ℂ] r₁) * ((1 : Lbar) ⊗ₜ[ℂ] r₂) by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
          exact Subalgebra.mul_mem _ h₁ h₂
      have hc : c ⊗ₜ[ℂ] r' = algebraMap Lbar RLbar c * ((1 : Lbar) ⊗ₜ[ℂ] r') := by
        change c ⊗ₜ[ℂ] r' = (c ⊗ₜ[ℂ] (1 : R)) * ((1 : Lbar) ⊗ₜ[ℂ] r')
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hc]; exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) h1
    | add t₁ t₂ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
  let iotaALbar : A →ₐ[ℂ] ALbar :=
    { toFun := fun a => ⟨iotaA a, hiotaA_mem a⟩
      map_one' := Subtype.ext (map_one iotaA)
      map_mul' := fun a₁ a₂ => Subtype.ext (map_mul iotaA a₁ a₂)
      map_zero' := Subtype.ext (map_zero iotaA)
      map_add' := fun a₁ a₂ => Subtype.ext (map_add iotaA a₁ a₂)
      commutes' := fun c => Subtype.ext (iotaA.commutes c) }
  have hiotaALbar_inj : Function.Injective iotaALbar := fun a₁ a₂ h =>
    hiotaA_inj (congr_arg Subtype.val h)
  have hactA_one : actA 1 = 1 :=
    AlgEquiv.ext fun y => Subtype.ext (AlgEquiv.congr_fun hactKLbar_one y.1)
  have hactA_mul : ∀ g₁ g₂ : G, actA (g₁ * g₂) = actA g₁ * actA g₂ := fun g₁ g₂ =>
    AlgEquiv.ext fun y => Subtype.ext (AlgEquiv.congr_fun (hactKLbar_mul g₁ g₂) y.1)
  have hactA_inv : ∀ g : G, actA g⁻¹ = (actA g)⁻¹ := fun g =>
    eq_inv_of_mul_eq_one_left (by rw [← hactA_mul, inv_mul_cancel, hactA_one])
  let embAL : Lbar ⊗[ℂ] A →ₐ[Lbar] ALbar :=
    { toRingHom := (Algebra.TensorProduct.lift ((Algebra.ofId Lbar ALbar).restrictScalars ℂ)
        iotaALbar (fun _ _ => Commute.all _ _)).toRingHom
      commutes' := fun c => by simp; rfl }
  have hembAL_tmul : ∀ c a, embAL (c ⊗ₜ[ℂ] a) = algebraMap Lbar ALbar c * iotaALbar a := fun c a => by
    simp only [embAL, AlgHom.coe_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.lift_tmul, AlgHom.restrictScalars_apply, Algebra.ofId_apply]
  have hembAL_surj : Function.Surjective embAL := by
    rintro ⟨y, hy⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩
      refine ⟨(1 : Lbar) ⊗ₜ[ℂ] x j, Subtype.ext ?_⟩; rw [hembAL_tmul]; simp [iotaALbar]
    · intro c; refine ⟨c ⊗ₜ[ℂ] (1 : A), Subtype.ext ?_⟩; rw [hembAL_tmul]; simp
    · intro a₁ a₂ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩; exact ⟨t₁ + t₂, by rw [map_add, ht₁, ht₂]; rfl⟩
    · intro a₁ a₂ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩; exact ⟨t₁ * t₂, by rw [map_mul, ht₁, ht₂]; rfl⟩
  obtain ⟨Φ_Lbar, Φ_inv_Lbar, autQ, hΦ_Lbar_spec, hΦ_inv_Lbar_spec, hΦ_comm_G, hΦ_inv_comm_G,
      hautQ_apply, hautQ_inv_apply, hautQ_comm_G, hautQ_comm⟩ :=
    step3_baseChange_PhiLbar Φ Φ_inv φ hG_comm hΦ_spec hΦ_inv_spec iotaALbar embAL hembAL_tmul hembAL_surj actA
      (fun g a => Subtype.ext (hact_iotaA g a)) hactA_mul hactA_one
  have hautQ_p₀ : autQ (evRLbarDef p₀) = 1 := by
    apply AlgEquiv.ext; intro y
    rw [hautQ_apply, hΦ_Lbar_spec]
    have h1 : (⟨φ p₀, Subgroup.subset_closure ⟨p₀, rfl⟩⟩ : G) = 1 := Subtype.ext hφ₀
    rw [h1, hactA_one, AlgEquiv.one_apply]
  have hspec_μ := step4a_orbit_spec actA Φ_Lbar Φ_inv_Lbar autQ
    hautQ_apply hautQ_inv_apply hautQ_comm_G hautQ_comm
  have hbase_μ := step4b_orbit_base Φ_Lbar Φ_inv_Lbar autQ (evRLbarDef p₀)
    hautQ_apply hautQ_inv_apply hautQ_p₀
  have hgen_span : Subgroup.closure (Set.range (fun p : R →ₐ[ℂ] ℂ =>
      (⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩ : G))) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨g, hg⟩ _
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨p, rfl⟩; exact Subgroup.subset_closure ⟨p, rfl⟩
    · exact Subgroup.one_mem _
    · intro a b ha hb iha ihb; exact Subgroup.mul_mem _ iha ihb
    · intro a ha iha; exact Subgroup.inv_mem _ iha
  let F := FractionRing KLbar
  have hf_surj : Function.Surjective (algebraMap KLbar F) := by
    intro q
    obtain ⟨a, ⟨b, hb⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors KLbar) q
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    obtain ⟨b', hb'⟩ := hKLbar_isField.mul_inv_cancel hb0
    refine ⟨a * b', ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc, mul_comm b' b, hb', mul_one]
  let eF : KLbar ≃ₐ[Lbar] F :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom Lbar KLbar F) ⟨IsFractionRing.injective KLbar F, hf_surj⟩
  let actF (g : G) : F ≃ₐ[Lbar] F := (eF.symm.trans (actKLbar g)).trans eF
  have hF_fix : ∀ z : F, (∀ g : G, actF g z = z) → z ∈ Set.range (algebraMap Lbar F) := by
    intro z hz
    have hfix' : ∀ g : G, actKLbar g (eF.symm z) = eF.symm z := fun g =>
      eF.injective (by simpa [actF] using hz g)
    obtain ⟨c, hc⟩ := hKLbar_fix (eF.symm z) hfix'
    refine ⟨c, ?_⟩
    have h1 := congr_arg eF hc
    rw [eF.commutes, eF.apply_symm_apply] at h1
    exact h1
  obtain ⟨k₀, hθ_inj⟩ :=
    step5_exists_inj_orbit (eF.toAlgHom.comp ALbar.val) (eF.injective.comp Subtype.val_injective)
      actF hF_fix actA (fun g y => by simp [actF, actA]) hactA_one hactA_mul hactA_inv
      Φ_Lbar Φ_inv_Lbar autQ (evRLbarDef p₀) hautQ_apply hautQ_inv_apply hautQ_p₀
      hΦ_comm_G hΦ_inv_comm_G
      (fun p => ⟨φ p, Subgroup.subset_closure ⟨p, rfl⟩⟩) (fun p => evRLbarDef p)
      (fun p => AlgEquiv.ext fun y => by rw [hautQ_apply, hΦ_Lbar_spec])
      hgen_span hbase_μ
  obtain ⟨AD, hAD_fin, hact_mem_AD⟩ :=
    step67_bounded_AD actA hactA_inv Φ_Lbar Φ_inv_Lbar autQ hautQ_apply hautQ_inv_apply
      hspec_μ k₀ hθ_inj (fun j => iotaALbar (x j))
  exact exists_finDim_W_of_bounded_AD p₀ φ hφ₀ hG_comm iotaALbar hiotaALbar_inj actA
    (fun g a => Subtype.ext (hact_iotaA g a)) hactA_mul hactA_one
    Φ_Lbar Φ_inv_Lbar hΦ_Lbar_spec hΦ_inv_Lbar_spec x hx_gen AD hAD_fin hact_mem_AD

private lemma tensor_fixedField_eq_left {L K Lbar G : Type}
    [Field L] [Field K] [Algebra L K] [Field Lbar] [Algebra L Lbar] [Group G]
    (actK : G → K ≃ₐ[L] K)
    (hK_fix : ∀ z : K, (∀ g : G, actK g z = z) → z ∈ Set.range (algebraMap L K))
    (z : Lbar ⊗[L] K)
    (hz : ∀ g : G, Algebra.TensorProduct.congr (AlgEquiv.refl : Lbar ≃ₐ[L] Lbar) (actK g) z = z) :
    z ∈ Set.range (algebraMap Lbar (Lbar ⊗[L] K)) := by
  classical
  let bLbar := Basis.ofVectorSpace L Lbar
  let z' : K ⊗[L] Lbar := TensorProduct.comm L Lbar K z
  have hcoord_fix : ∀ i, tensorCoordMap bLbar z' i ∈ Set.range (algebraMap L K) := by
    intro i
    apply hK_fix
    intro g
    have h1 : tensorCoordMap bLbar (TensorProduct.comm L Lbar K
        (Algebra.TensorProduct.congr (AlgEquiv.refl : Lbar ≃ₐ[L] Lbar) (actK g) z)) i =
        tensorCoordMap bLbar z' i :=
      congr_arg (fun w => tensorCoordMap bLbar (TensorProduct.comm L Lbar K w) i) (hz g)
    have hcomm_c : ∀ w : Lbar ⊗[L] K, tensorCoordMap bLbar (TensorProduct.comm L Lbar K
        (Algebra.TensorProduct.congr (AlgEquiv.refl : Lbar ≃ₐ[L] Lbar) (actK g) w)) i =
        actK g (tensorCoordMap bLbar (TensorProduct.comm L Lbar K w) i) := by
      intro w
      have hlin : (Finsupp.lapply (R := L) i).comp ((tensorCoordMap bLbar).comp
          ((TensorProduct.comm L Lbar K).toLinearMap.comp
            (Algebra.TensorProduct.congr (AlgEquiv.refl : Lbar ≃ₐ[L] Lbar) (actK g)).toLinearMap)) =
          (actK g).toLinearMap.comp ((Finsupp.lapply (R := L) i).comp
            ((tensorCoordMap bLbar).comp (TensorProduct.comm L Lbar K).toLinearMap)) := by
        apply TensorProduct.ext'; intro c k
        change tensorCoordMap bLbar (actK g k ⊗ₜ[L] c) i = actK g (tensorCoordMap bLbar (k ⊗ₜ[L] c) i)
        rw [tensorCoordMap_tmul_apply, tensorCoordMap_tmul_apply, map_smul]
      exact LinearMap.congr_fun hlin w
    rw [hcomm_c] at h1; exact h1
  choose coordL hcoordL using hcoord_fix
  let c : Lbar := ∑ i ∈ (tensorCoordMap bLbar z').support,
    algebraMap L Lbar (coordL i) * bLbar i
  refine ⟨c, ?_⟩
  apply (TensorProduct.comm L Lbar K).injective
  change (1 : K) ⊗ₜ[L] c = z'
  rw [← tensorCoordMap_reconstruct bLbar z']
  simp only [c, TensorProduct.tmul_sum, Finsupp.sum]
  apply Finset.sum_congr rfl; intro i _
  rw [← hcoordL i, ← Algebra.smul_def (R := L) (A := Lbar), ← TensorProduct.smul_tmul,
    Algebra.smul_def (R := L) (A := K), mul_one]

private lemma isField_tensor_comm {L K Lbar : Type} [Field L] [Field K] [Algebra L K]
    [Field Lbar] [Algebra L Lbar] (h0 : IsField (K ⊗[L] Lbar)) :
    IsField (Lbar ⊗[L] K) := by
  let e := Algebra.TensorProduct.comm L K Lbar
  refine ⟨?_, mul_comm, fun {a} ha => ?_⟩
  · obtain ⟨x₁, y₁, hxy⟩ := h0.exists_pair_ne
    exact ⟨e x₁, e y₁, fun h => hxy (e.injective h)⟩
  · have ha' : e.symm a ≠ 0 := fun h0' => ha (by rw [← e.apply_symm_apply a, h0', map_zero])
    obtain ⟨b, hb⟩ := h0.mul_inv_cancel ha'
    exact ⟨e b, by
      calc a * e b = e (e.symm a) * e b := by rw [e.apply_symm_apply]
        _ = e (e.symm a * b) := (map_mul e _ _).symm
        _ = e 1 := by rw [hb]
        _ = 1 := map_one e⟩

private noncomputable def tensorRightAlgHom {A L K Lbar : Type} [CommRing A] [Algebra ℂ A]
    [Field L] [Algebra ℂ L] [Field K] [Algebra ℂ K] [Algebra A K] [IsScalarTower ℂ A K]
    [Algebra L K] [IsScalarTower ℂ L K]
    [Field Lbar] [Algebra ℂ Lbar] [Algebra L Lbar] [IsScalarTower ℂ L Lbar] :
    A →ₐ[ℂ] Lbar ⊗[L] K :=
  { toFun := fun a => (1 : Lbar) ⊗ₜ[L] (algebraMap A K a)
    map_one' := by
      change (1 : Lbar) ⊗ₜ[L] (algebraMap A K 1) = (1 : Lbar) ⊗ₜ[L] (1 : K)
      rw [map_one]
    map_mul' := fun a₁ a₂ => by
      change (1 : Lbar) ⊗ₜ[L] (algebraMap A K (a₁ * a₂)) =
        ((1 : Lbar) ⊗ₜ[L] (algebraMap A K a₁)) * ((1 : Lbar) ⊗ₜ[L] (algebraMap A K a₂))
      rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    map_zero' := by
      change (1 : Lbar) ⊗ₜ[L] (algebraMap A K 0) = 0
      rw [map_zero, TensorProduct.tmul_zero]
    map_add' := fun a₁ a₂ => by
      change (1 : Lbar) ⊗ₜ[L] (algebraMap A K (a₁ + a₂)) =
        (1 : Lbar) ⊗ₜ[L] (algebraMap A K a₁) + (1 : Lbar) ⊗ₜ[L] (algebraMap A K a₂)
      rw [map_add, TensorProduct.tmul_add]
    commutes' := fun c => by
      change (1 : Lbar) ⊗ₜ[L] (algebraMap A K (algebraMap ℂ A c)) =
        (algebraMap ℂ Lbar c) ⊗ₜ[L] (1 : K)
      calc (1 : Lbar) ⊗ₜ[L] (algebraMap A K (algebraMap ℂ A c))
          = (1 : Lbar) ⊗ₜ[L] (algebraMap L K (algebraMap ℂ L c)) := by
              rw [← IsScalarTower.algebraMap_apply ℂ A K, IsScalarTower.algebraMap_apply ℂ L K]
        _ = (1 : Lbar) ⊗ₜ[L] ((algebraMap ℂ L c) • (1 : K)) := by
              rw [Algebra.algebraMap_eq_smul_one]
        _ = ((algebraMap ℂ L c) • (1 : Lbar)) ⊗ₜ[L] (1 : K) := by
              rw [TensorProduct.smul_tmul]
        _ = (algebraMap L Lbar (algebraMap ℂ L c)) ⊗ₜ[L] (1 : K) := by
              rw [← Algebra.algebraMap_eq_smul_one]
        _ = (algebraMap ℂ Lbar c) ⊗ₜ[L] (1 : K) := by
              rw [← IsScalarTower.algebraMap_apply ℂ L Lbar] }

private lemma tensorRightAlgHom_injective {A L K Lbar : Type} [CommRing A] [Algebra ℂ A]
    [Field L] [Algebra ℂ L] [Field K] [Algebra ℂ K] [Algebra A K] [IsScalarTower ℂ A K]
    [Algebra L K] [IsScalarTower ℂ L K]
    [Field Lbar] [Algebra ℂ Lbar] [Algebra L Lbar] [IsScalarTower ℂ L Lbar]
    (hinj : Function.Injective (algebraMap A K)) :
    Function.Injective (tensorRightAlgHom (A := A) (L := L) (K := K) (Lbar := Lbar)) := by
  classical
  intro a₁ a₂ h
  have h0 : tensorRightAlgHom (A := A) (L := L) (K := K) (Lbar := Lbar) (a₁ - a₂) = 0 := by
    rw [map_sub, h, sub_self]
  let bLbar := Basis.ofVectorSpace L Lbar
  have hsupp : (bLbar.repr (1 : Lbar)).support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro h1; exact one_ne_zero (bLbar.repr.injective (by rw [map_zero]; exact h1)))
  obtain ⟨i, hi⟩ := hsupp
  have hc : bLbar.repr (1 : Lbar) i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have h1 := congr_arg (fun w => tensorCoordMap bLbar (TensorProduct.comm L Lbar K w) i) h0
  change tensorCoordMap bLbar ((algebraMap A K (a₁ - a₂)) ⊗ₜ[L] (1 : Lbar)) i = 0 at h1
  rw [tensorCoordMap_tmul_apply] at h1
  have h2 : algebraMap A K (a₁ - a₂) = 0 := (smul_eq_zero.mp h1).resolve_left hc
  exact sub_eq_zero.mp (hinj (by rw [map_zero]; exact h2))

private lemma exists_finiteDim_invariant_of_fieldPair {A R L K Lbar : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field L] [Algebra ℂ L]
    [Field K] [Algebra ℂ K] [Algebra A K] [IsScalarTower ℂ A K] [Algebra L K] [IsScalarTower ℂ L K]
    [Field Lbar] [Algebra ℂ Lbar] [Algebra L Lbar] [IsScalarTower ℂ L Lbar] [IsAlgClosed Lbar]
    (p₀ : R →ₐ[ℂ] ℂ) (Φ Φ_inv : A →ₐ[ℂ] A ⊗[ℂ] R) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A))
    (hφ_comm : ∀ p q : R →ₐ[ℂ] ℂ, φ p * φ q = φ q * φ p)
    (hφ₀ : φ p₀ = 1)
    (hΦ_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ a) = φ p a)
    (hΦ_inv_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ_inv a) = (φ p)⁻¹ a)
    (hKLbar_isField : IsField (Lbar ⊗[L] K))
    (hinj_AK : Function.Injective (algebraMap A K))
    (actK_L : Subgroup.closure (Set.range φ) → (K ≃ₐ[L] K))
    (hactK_one : actK_L 1 = 1)
    (hactK_mul : ∀ g₁ g₂, actK_L (g₁ * g₂) = actK_L g₁ * actK_L g₂)
    (hactK_alg : ∀ g (a : A), actK_L g (algebraMap A K a) = algebraMap A K (g.1 a))
    (hK_fix : ∀ k : K, (∀ g, actK_L g k = k) → k ∈ Set.range (algebraMap L K)) :
    let G := Subgroup.closure (Set.range φ)
    ∃ (W : Submodule ℂ A), FiniteDimensional ℂ W ∧
      Algebra.adjoin ℂ (W : Set A) = ⊤ ∧
      ∀ g ∈ G, ∀ w ∈ W, g w ∈ W := by
  classical
  intro G
  have hG_comm : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ * g₂ = g₂ * g₁ := by
    have h1 : ∀ p : R →ₐ[ℂ] ℂ, ∀ g ∈ G, φ p * g = g * φ p := by
      intro p g hg
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨q, rfl⟩; exact hφ_comm p q
      · simp
      · intro a b _ _ ha hb; rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
      · intro a _ ha
        calc φ p * a⁻¹ = a⁻¹ * (a * φ p) * a⁻¹ := by group
          _ = a⁻¹ * (φ p * a) * a⁻¹ := by rw [ha]
          _ = a⁻¹ * φ p := by group
    intro g₁ hg₁ g₂ hg₂
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg₁
    · rintro _ ⟨p, rfl⟩; exact h1 p g₂ hg₂
    · simp
    · intro a b _ _ ha hb; rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    · intro a _ ha
      calc a⁻¹ * g₂ = a⁻¹ * (g₂ * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * g₂) * a⁻¹ := by rw [ha]
        _ = g₂ * a⁻¹ := by group
  obtain ⟨sGen, hsGen⟩ := ‹Algebra.FiniteType ℂ A›.out
  let r := sGen.card
  let eGen : Fin r ≃ sGen := (Fintype.equivFinOfCardEq (Fintype.card_coe sGen)).symm
  let x : Fin r → A := fun j => (eGen j : A)
  have hx_gen : Algebra.adjoin ℂ (Set.range x) = ⊤ := by
    have hr : Set.range x = (sGen : Set A) := by
      ext a; constructor
      · rintro ⟨j, rfl⟩; exact (eGen j).2
      · intro ha; exact ⟨eGen.symm ⟨a, ha⟩, by simp [x]⟩
    rw [hr, hsGen]
  haveI : Nontrivial (Lbar ⊗[L] K) := ⟨hKLbar_isField.exists_pair_ne⟩
  haveI : NoZeroDivisors (Lbar ⊗[L] K) := ⟨fun {a b} hab => by
    by_contra h; push_neg at h
    obtain ⟨a', ha'⟩ := hKLbar_isField.mul_inv_cancel h.1
    have h1 : b = 0 := by
      calc b = 1 * b := (one_mul b).symm
        _ = (a' * a) * b := by rw [mul_comm a' a, ha']
        _ = a' * (a * b) := mul_assoc a' a b
        _ = 0 := by rw [hab, mul_zero]
    exact h.2 h1⟩
  haveI : IsDomain (Lbar ⊗[L] K) := NoZeroDivisors.to_isDomain (Lbar ⊗[L] K)
  let actKLbar (g : G) : (Lbar ⊗[L] K) ≃ₐ[Lbar] (Lbar ⊗[L] K) :=
    { (Algebra.TensorProduct.congr (AlgEquiv.refl : Lbar ≃ₐ[L] Lbar) (actK_L g)).toRingEquiv with
      commutes' := fun c => by
        change c ⊗ₜ[L] (actK_L g 1) = c ⊗ₜ[L] (1 : K)
        rw [map_one] }
  have hKLbar_fix : ∀ z : Lbar ⊗[L] K, (∀ g : G, actKLbar g z = z) →
      z ∈ Set.range (algebraMap Lbar (Lbar ⊗[L] K)) :=
    tensor_fixedField_eq_left actK_L hK_fix
  let iotaA : A →ₐ[ℂ] (Lbar ⊗[L] K) := tensorRightAlgHom
  have hiotaA_inj : Function.Injective iotaA := tensorRightAlgHom_injective hinj_AK
  have hact_iotaA : ∀ (g : G) (a : A), actKLbar g (iotaA a) = iotaA (g.1 a) := by
    intro g a
    change (1 : Lbar) ⊗ₜ[L] actK_L g (algebraMap A K a) = (1 : Lbar) ⊗ₜ[L] algebraMap A K (g.1 a)
    rw [hactK_alg]
  have hactKLbar_one : actKLbar 1 = 1 := by
    have hcomp : (actKLbar 1).toAlgHom.restrictScalars L = AlgHom.id L (Lbar ⊗[L] K) := by
      apply Algebra.TensorProduct.ext'; intro c k'
      change c ⊗ₜ[L] actK_L 1 k' = c ⊗ₜ[L] k'; rw [hactK_one, AlgEquiv.one_apply]
    exact AlgEquiv.ext (AlgHom.congr_fun hcomp)
  have hactKLbar_mul : ∀ g₁ g₂ : G, actKLbar (g₁ * g₂) = actKLbar g₁ * actKLbar g₂ := by
    intro g₁ g₂
    have hcomp : (actKLbar (g₁ * g₂)).toAlgHom.restrictScalars L =
        ((actKLbar g₁ * actKLbar g₂).toAlgHom).restrictScalars L := by
      apply Algebra.TensorProduct.ext'; intro c k'
      change c ⊗ₜ[L] actK_L (g₁ * g₂) k' = c ⊗ₜ[L] actK_L g₁ (actK_L g₂ k')
      rw [hactK_mul]; rfl
    exact AlgEquiv.ext (AlgHom.congr_fun hcomp)
  exact exists_finiteDim_invariant_of_KLbar hKLbar_isField p₀ Φ Φ_inv φ hφ₀ hG_comm
    hΦ_spec hΦ_inv_spec x hx_gen actKLbar hactKLbar_one hactKLbar_mul hKLbar_fix
    iotaA hiotaA_inj hact_iotaA

private lemma exists_finiteDim_invariant_of_fixedField {A R L : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Field L] [Algebra ℂ L] [Algebra L (FractionRing A)] [IsScalarTower ℂ L (FractionRing A)]
    (p₀ : R →ₐ[ℂ] ℂ) (Φ Φ_inv : A →ₐ[ℂ] A ⊗[ℂ] R) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A))
    (hφ_comm : ∀ p q : R →ₐ[ℂ] ℂ, φ p * φ q = φ q * φ p)
    (hφ₀ : φ p₀ = 1)
    (hΦ_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ a) = φ p a)
    (hΦ_inv_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ_inv a) = (φ p)⁻¹ a)
    (hL_fixed : ∀ g ∈ Subgroup.closure (Set.range φ), ∀ l : L,
      liftToFrac g (algebraMap L (FractionRing A) l) = algebraMap L (FractionRing A) l)
    (hL_mem : ∀ z : FractionRing A, (∀ g ∈ Subgroup.closure (Set.range φ), liftToFrac g z = z) →
      z ∈ Set.range (algebraMap L (FractionRing A)))
    (hL_closed : ∀ z : FractionRing A, IsAlgebraic L z → z ∈ Set.range (algebraMap L (FractionRing A))) :
    let G := Subgroup.closure (Set.range φ)
    ∃ (W : Submodule ℂ A), FiniteDimensional ℂ W ∧
      Algebra.adjoin ℂ (W : Set A) = ⊤ ∧
      ∀ g ∈ G, ∀ w ∈ W, g w ∈ W := by
  let G := Subgroup.closure (Set.range φ)
  let actK_L (g : G) : FractionRing A ≃ₐ[L] FractionRing A :=
    { (liftToFrac g.1).toRingEquiv with
      commutes' := fun l => hL_fixed g.1 g.2 l }
  exact exists_finiteDim_invariant_of_fieldPair (K := FractionRing A) (Lbar := AlgebraicClosure L)
    p₀ Φ Φ_inv φ hφ_comm hφ₀ hΦ_spec hΦ_inv_spec
    (isField_tensor_comm (isField_tensor_algClosure hL_closed))
    (IsFractionRing.injective A (FractionRing A))
    actK_L
    (AlgEquiv.ext fun k => by change liftToFrac 1 k = k; rw [liftToFrac_one, AlgEquiv.one_apply])
    (fun g₁ g₂ => AlgEquiv.ext fun k => by
      change liftToFrac (g₁.1 * g₂.1) k = liftToFrac g₁.1 (liftToFrac g₂.1 k)
      rw [liftToFrac_mul]; rfl)
    (fun g a => liftToFrac_algebraMap g.1 a)
    (fun k hk => hL_mem k (fun g hg => hk ⟨g, hg⟩))

theorem exists_finiteDim_invariant_of_irred_family {A R : Type}
    [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (p₀ : R →ₐ[ℂ] ℂ) (Φ Φ_inv : A →ₐ[ℂ] A ⊗[ℂ] R) (φ : (R →ₐ[ℂ] ℂ) → (A ≃ₐ[ℂ] A))
    (hφ_comm : ∀ p q : R →ₐ[ℂ] ℂ, φ p * φ q = φ q * φ p)
    (hφ₀ : φ p₀ = 1)
    (hΦ_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ a) = φ p a)
    (hΦ_inv_spec : ∀ (p : R →ₐ[ℂ] ℂ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp p)
        (fun _ _ => Commute.all _ _) (Φ_inv a) = (φ p)⁻¹ a) :
    let G := Subgroup.closure (Set.range φ)
    ∃ (W : Submodule ℂ A), FiniteDimensional ℂ W ∧
      Algebra.adjoin ℂ (W : Set A) = ⊤ ∧
      ∀ g ∈ G, ∀ w ∈ W, g w ∈ W := by
  let G := Subgroup.closure (Set.range φ)
  exact exists_finiteDim_invariant_of_fixedField (L := fixedFieldSubgroup G)
    p₀ Φ Φ_inv φ hφ_comm hφ₀ hΦ_spec hΦ_inv_spec
    (fun g hg l => l.2 g hg)
    (fun z hz => ⟨⟨z, hz⟩, rfl⟩)
    (fun z hz => ⟨⟨z, fixedField_isAlgClosed_in_frac p₀ Φ φ hφ₀ hΦ_spec G rfl z hz⟩, rfl⟩)

/-! ## Section 4: Main Theorem (`fate-x::99`, Cantat–Regeta–Xie Theorem A) -/

/-- **Theorem B (Bounded-Degree Orbit)**: Every uncountable abelian centralizer subgroup
`H ≤ Aut_ℂ(A)` contains an infinite subgroup `G ≤ H` stabilizing a finite-dimensional
`ℂ`-subspace `W ⊆ A` generating `A`. -/
theorem exists_finiteDim_invariant_of_uncountable_centralizer
    {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (H : Subgroup (A ≃ₐ[ℂ] A))
    (hH_comm : ∀ g₁ ∈ H, ∀ g₂ ∈ H, g₁ * g₂ = g₂ * g₁)
    (hH_cent : ∃ S : Set (A ≃ₐ[ℂ] A), (H : Set (A ≃ₐ[ℂ] A)) = {g | ∀ s ∈ S, g * s = s * g})
    (hH_uncount : ¬ (H : Set (A ≃ₐ[ℂ] A)).Countable) :
    ∃ (G : Subgroup (A ≃ₐ[ℂ] A)), G ≤ H ∧ (G : Set (A ≃ₐ[ℂ] A)).Infinite ∧
      ∃ (W : Submodule ℂ A), FiniteDimensional ℂ W ∧
        Algebra.adjoin ℂ (W : Set A) = ⊤ ∧
        ∀ g ∈ G, ∀ w ∈ W, g w ∈ W := by
  obtain ⟨R, _, _, _, _, p₀, Φ, Φ_inv, φ, hφH, hφ₀, hφ_inj, hR_inf, hΦ_spec, hΦ_inv_spec⟩ :=
    exists_irred_family_in_centralizer H hH_cent hH_uncount
  have hφ_comm : ∀ p q : R →ₐ[ℂ] ℂ, φ p * φ q = φ q * φ p :=
    fun p q => hH_comm (φ p) (hφH p) (φ q) (hφH q)
  obtain ⟨W, hW_fin, hW_gen, hW_inv⟩ :=
    exists_finiteDim_invariant_of_irred_family p₀ Φ Φ_inv φ hφ_comm hφ₀ hΦ_spec hΦ_inv_spec
  let G := Subgroup.closure (Set.range φ)
  refine ⟨G, ?_, ?_, W, hW_fin, hW_gen, hW_inv⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨p, rfl⟩; exact hφH p
  · exact Set.infinite_of_injective_forall_mem hφ_inj (fun p => Subgroup.subset_closure ⟨p, rfl⟩)

/-- **Target Theorem (`fate-x::99`, Cantat–Regeta–Xie 2023 Theorem A)**:
If `A` is a finitely generated `ℂ`-domain and `Aut_ℂ(A) ≃* Aut_ℂ(ℂ[x₁..xₙ])` (`n ≥ 1`),
then `A ≃ₐ[ℂ] ℂ[x₁..xₙ]`. -/
theorem equiv_of_aut_equiv_impl {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {n : ℕ} (hn : n ≥ 1)
    (e : (A ≃ₐ[ℂ] A) ≃* (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  -- For each `i : Fin n`, let `H i := e⁻¹(U_i)`!
  have hex_lnd : ∀ i : Fin n, ∃ (D : Derivation ℂ A A) (hD : IsLND D),
      D ≠ 0 ∧ ∀ t : ℂ, e (expLND (t • D) (hD.smul_complex t)) ∈ Ui_set n i := by
    intro i
    -- Define the subgroup `Hi := {g : A ≃ₐ[ℂ] A | e g ∈ Ui_set n i}`.
    let Hi : Subgroup (A ≃ₐ[ℂ] A) :=
      { carrier := {g | e g ∈ Ui_set n i}
        mul_mem' := fun {a b} ⟨ca, hca⟩ ⟨cb, hcb⟩ => ⟨ca + cb, by
          rw [map_mul, hca, hcb, ← transEquiv_add, Pi.single_add]⟩
        one_mem' := ⟨0, by rw [map_one, Pi.single_zero, transEquiv_zero]⟩
        inv_mem' := fun {a} ⟨ca, hca⟩ => ⟨-ca, by
          rw [map_inv, hca]
          apply inv_eq_of_mul_eq_one_right
          rw [← transEquiv_add, ← Pi.single_add, add_neg_cancel, Pi.single_zero, transEquiv_zero]⟩ }
    have hHi_comm : ∀ g₁ ∈ Hi, ∀ g₂ ∈ Hi, g₁ * g₂ = g₂ * g₁ := by
      intro g₁ ⟨c₁, hc₁⟩ g₂ ⟨c₂, hc₂⟩
      apply e.injective
      rw [map_mul, map_mul, hc₁, hc₂, transEquiv_comm]
    have hHi_tf : ∀ g ∈ Hi, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1 := by
      intro g hg m hm hpow
      apply e.injective
      rw [map_one]
      exact Ui_torsionFree i hg hm (by rw [← map_pow, hpow, map_one])
    have hHi_cent : ∃ S : Set (A ≃ₐ[ℂ] A), (Hi : Set (A ≃ₐ[ℂ] A)) = {g | ∀ s ∈ S, g * s = s * g} := by
      let S_poly : Set (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) :=
        Set.range (fun j : Fin n => transEquiv (Pi.single j 1)) ∪
        {d | ∃ t : Fin n → ℂˣ, t i = 1 ∧ d = diagEquiv t}
      refine ⟨e.symm '' S_poly, ?_⟩
      ext g
      change e g ∈ Ui_set n i ↔ ∀ s ∈ e.symm '' S_poly, g * s = s * g
      rw [Ui_eq_centralizer i (e g)]
      constructor
      · rintro ⟨h1, h2⟩ _ ⟨s', hs', rfl⟩
        apply e.injective
        rw [map_mul, map_mul, e.apply_symm_apply]
        rcases hs' with ⟨j, rfl⟩ | ⟨t, hti, rfl⟩
        · exact h1 j
        · exact h2 t hti
      · intro hall
        refine ⟨fun j => ?_, fun t hti => ?_⟩
        · have h := congr_arg e (hall (e.symm (transEquiv (Pi.single j 1)))
            ⟨transEquiv (Pi.single j 1), Or.inl ⟨j, rfl⟩, rfl⟩)
          simpa using h
        · have h := congr_arg e (hall (e.symm (diagEquiv t))
            ⟨diagEquiv t, Or.inr ⟨t, hti, rfl⟩, rfl⟩)
          simpa using h
    have hHi_uncount : ¬ (Hi : Set (A ≃ₐ[ℂ] A)).Countable := by
      intro hcnt
      apply Ui_uncountable i
      have heq : Ui_set n i = e '' (Hi : Set (A ≃ₐ[ℂ] A)) := by
        ext y; constructor
        · intro hy; exact ⟨e.symm y, by change e (e.symm y) ∈ Ui_set n i; simpa using hy, e.apply_symm_apply y⟩
        · rintro ⟨g, hg, rfl⟩; exact hg
      rw [heq]; exact hcnt.image e
    obtain ⟨G, hG_le, hG_inf, W, hW_fin, hW_gen, hW_inv⟩ :=
      exists_finiteDim_invariant_of_uncountable_centralizer Hi hHi_comm hHi_cent hHi_uncount
    exact exists_lnd_of_finiteDim_invariant Hi hHi_comm hHi_tf hHi_cent G hG_le hG_inf W hW_gen hW_inv
  choose D hLND hne hUi using hex_lnd
  exact equiv_of_aut_equiv_of_lnds hn e D hLND hne hUi

end FX99Mod4b2



/--
Let $A$ be a finite-type $\mathbb{C}$-algebra, $n \in \mathbb{N}$, $n \ge 1$. If $A$ is a domain,
and $\mathrm{Aut}_\mathbb{C}\ A$ is isomorphic to $\mathrm{Aut}_\mathbb{C}\ \mathbb{C}[x_1, \dots, x_n]$,
then $A$ is isomorphic to $\mathbb{C}[x_1, \dots, x_n]$ as $\mathbb{C}$-algebras.
-/
theorem equiv_of_aut_equiv {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {n : ℕ} (hn : n ≥ 1)
    (e : (A ≃ₐ[ℂ] A) ≃* (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) :=
  FX99Mod4b2.equiv_of_aut_equiv_impl hn e
