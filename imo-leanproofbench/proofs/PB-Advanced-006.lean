import Mathlib

/-
Find all functions$f:\mathbb{Z}\rightarrow\mathbb{Z}$
such that the equation
\[
f(x-f(xy))=f(x)f(1-y)
\]
holds for all $x,y\in\mathbb{Z}$.

$f_{3}(x)\equiv x$, $f_{4}(x)=\begin{cases}
0, & x=2n\\
1, & x=2n+1
\end{cases}$, where $n\in\mathbb{Z}$, $f_{5}(x)=\begin{cases}
0, & x=3n\\
1, & x=3n+1\\
-1, & x=3n+2
\end{cases}$, where $n\in\mathbb{Z}$
-/

private lemma PB006_classify (f : ℤ → ℤ)
    (hf : ∀ x y, f (x - f (x * y)) = f x * f (1 - y)) :
    f = (fun _ => 0) ∨ f = (fun _ => 1) ∨ f = id ∨
      f = (fun x => x % 2) ∨
      f = (fun x => if 3 ∣ x then 0 else if 3 ∣ x - 1 then 1 else -1) := by
  by_cases hf0 : f 0 ≠ 0
  · right; left
    have hconst : ∀ t : ℤ, f t = f 0 := by
      intro t
      have h1 := hf 0 (1 - t)
      have h2 := hf 0 1
      simp only [zero_mul, sub_sub_cancel, sub_self] at h1 h2
      have heq : f 0 * f t = f 0 * f 0 := by linarith
      exact mul_left_cancel₀ hf0 heq
    have hf0_sq : f 0 = f 0 * f 0 := by
      have h := hf 0 1
      simp only [zero_mul, sub_self] at h
      rw [hconst (0 - f 0)] at h
      exact h
    have hf0_one : f 0 = 1 := by
      have : f 0 * (f 0 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hf0
      · omega
    funext t
    rw [hconst t, hf0_one]
  · push_neg at hf0
    by_cases hf1 : f 1 ≠ 1
    · left
      funext x
      have h := hf x 0
      simp only [mul_zero, hf0, sub_zero] at h
      have : f x * (f 1 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with hx | h1
      · exact hx
      · exact absurd (by omega : f 1 = 1) hf1
    · push_neg at hf1
      have hL1 : ∀ x : ℤ, f (x - f x) = 0 := by
        intro x
        have h := hf x 1
        simp only [mul_one, sub_self, hf0, mul_zero] at h
        exact h
      have hL2 : ∀ y : ℤ, f (1 - f y) = f (1 - y) := by
        intro y
        have h := hf 1 y
        simp only [one_mul, hf1, one_mul] at h
        exact h
      have hL3 : ∀ z : ℤ, f z = 0 → f (1 - z) = 1 ∧ f (-z) = 0 ∧ f (1 + z) = 1 := by
        intro z hz
        have h1mz : f (1 - z) = 1 := by
          have h := hL2 z
          rw [hz, sub_zero, hf1] at h
          exact h.symm
        have hnz : f (-z) = 0 := by
          have h := hL1 (1 - z)
          rw [h1mz] at h
          simpa using h
        have h1pz : f (1 + z) = 1 := by
          have h := hL2 (-z)
          rw [hnz, sub_zero, hf1, sub_neg_eq_add] at h
          exact h.symm
        exact ⟨h1mz, hnz, h1pz⟩
      have hL4 : ∀ x y : ℤ, f (x * y) = 0 → f x = 0 ∨ f y = 0 := by
        intro x y hxy
        by_cases hx : f x = 0
        · exact Or.inl hx
        · right
          have h := hf x y
          rw [hxy, sub_zero] at h
          have h1my : f (1 - y) = 1 := by
            have : f x * (f (1 - y) - 1) = 0 := by linarith
            rcases mul_eq_zero.mp this with h0 | h1
            · exact absurd h0 hx
            · omega
          have hny : f (-y) = 0 := by
            have h1 := hL1 (1 - y)
            rw [h1my] at h1
            simpa using h1
          have hnn := (hL3 (-y) hny).2.1
          simpa using hnn
      have hneg2 : f (-2) = f (-1) * f 2 := by
        have h := hf (-1) (-1)
        norm_num [hf1] at h
        exact h
      have hu_sq : f (-1) ^ 2 = 1 := by
        have h1 := hf (-1) 2
        have h1' : f (-1 - f (-2)) = f (-1) ^ 2 := by
          have : (-1 : ℤ) * 2 = -2 := by norm_num
          have h12 : (1 : ℤ) - 2 = -1 := by norm_num
          rw [this, h12] at h1
          linarith [sq (f (-1))]
        have h2 := hL1 (-2)
        have h3 := (hL3 (-2 - f (-2)) h2).2.2
        have h4 : 1 + (-2 - f (-2)) = -1 - f (-2) := by ring
        rw [h4] at h3
        linarith
      have hu_cases : f (-1) = 1 ∨ f (-1) = -1 := by
        have : (f (-1) - 1) * (f (-1) + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
      rcases hu_cases with hu | hu
      · -- Case f(-1) = 1 => f(x) = x % 2
        right; right; right; left
        have hf_neg2 : f (-2) = 0 := by
          have h := hL1 (-1)
          rw [hu] at h
          norm_num at h
          exact h
        have hstep2 : ∀ k : ℤ, f k = 0 → f (k + 2) = 0 := by
          intro k hk
          have hk1 : f (k + 1) = 1 := by
            simpa [add_comm] using (hL3 k hk).2.2
          have h := hf (-1) (-(k + 1))
          have hmul : (-1 : ℤ) * -(k + 1) = k + 1 := by ring
          have hsub : (1 : ℤ) - -(k + 1) = k + 2 := by ring
          rw [hmul, hk1, hsub, hu, one_mul] at h
          have : (-1 : ℤ) - 1 = -2 := by norm_num
          rw [this, hf_neg2] at h
          exact h.symm
        have heven_nat : ∀ n : ℕ, f (2 * (n : ℤ)) = 0 := by
          intro n
          induction n with
          | zero => simpa using hf0
          | succ n ih =>
            have h := hstep2 (2 * (n : ℤ)) ih
            have heq : 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 := by push_cast; ring
            rw [heq]
            exact h
        have heven : ∀ m : ℤ, f (2 * m) = 0 := by
          intro m
          rcases Int.natAbs_eq m with hm | hm
          · rw [hm]; exact heven_nat m.natAbs
          · have h0 := heven_nat m.natAbs
            have hneg := (hL3 (2 * (m.natAbs : ℤ)) h0).2.1
            have heq : 2 * m = -(2 * (m.natAbs : ℤ)) := by omega
            rw [heq]
            exact hneg
        funext x
        have hmod := Int.emod_add_mul_ediv x 2
        have h0 := Int.emod_nonneg x (by norm_num : (2 : ℤ) ≠ 0)
        have h1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2)
        have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hx with hx0 | hx1
        · have hx_eq : x = 2 * (x / 2) := by omega
          rw [hx0, hx_eq]
          exact heven (x / 2)
        · have hx_eq : x = 1 + 2 * (x / 2) := by omega
          rw [hx1, hx_eq]
          exact (hL3 (2 * (x / 2)) (heven (x / 2))).2.2
      · -- Case f(-1) = -1 => f = id or mod 3
        by_cases hzero : ∀ z : ℤ, f z = 0 → z = 0
        · right; right; left
          funext x
          have h := hzero (x - f x) (hL1 x)
          simp only [id_eq]
          omega
        · right; right; right; right
          push_neg at hzero
          obtain ⟨z0, hz0_eq, hz0_ne⟩ := hzero
          have hex_pos : ∃ n : ℕ, 0 < n ∧ f (n : ℤ) = 0 := by
            refine ⟨z0.natAbs, Int.natAbs_pos.mpr hz0_ne, ?_⟩
            rcases Int.natAbs_eq z0 with h | h
            · rw [← h]; exact hz0_eq
            · have hneg := (hL3 z0 hz0_eq).2.1
              have : (z0.natAbs : ℤ) = -z0 := by omega
              rw [this]; exact hneg
          classical
          let p : ℕ := Nat.find hex_pos
          have hp_spec : 0 < p ∧ f (p : ℤ) = 0 := Nat.find_spec hex_pos
          have hp_min : ∀ k < p, ¬ (0 < k ∧ f (k : ℤ) = 0) := fun k hk => Nat.find_min hex_pos hk
          have hf2_ne0 : f 2 ≠ 0 := by
            intro h2
            have h := hL2 2
            rw [h2, sub_zero, hf1] at h
            norm_num [hu] at h
          have hp_odd : p % 2 = 1 := by
            by_contra heven
            have hdiv : 2 ∣ p := by omega
            rcases hdiv with ⟨k, hk⟩
            have hk_pos : 0 < k := by omega
            have hk_lt : k < p := by omega
            have hfk_ne0 : f (k : ℤ) ≠ 0 := fun h0 => hp_min k hk_lt ⟨hk_pos, h0⟩
            have hmul : f (2 * (k : ℤ)) = 0 := by
              have : (p : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
              rw [← this]; exact hp_spec.2
            rcases hL4 2 (k : ℤ) hmul with h2 | hk0
            · exact hf2_ne0 h2
            · exact hfk_ne0 hk0
          let m : ℕ := (p + 1) / 2
          have h2m : 2 * (m : ℤ) = 1 + (p : ℤ) := by
            have : 2 * m = p + 1 := by omega
            omega
          have hf2m : f (2 * (m : ℤ)) = 1 := by
            rw [h2m]
            exact (hL3 (p : ℤ) hp_spec.2).2.2
          have hf2_mul : f 2 * f (1 - (m : ℤ)) = 1 := by
            have h := hf 2 (m : ℤ)
            rw [hf2m] at h
            norm_num [hf1] at h
            exact h.symm
          have hf2_cases : f 2 = 1 ∨ f 2 = -1 := by
            rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hf2_mul with ⟨h, _⟩ | ⟨h, _⟩
            · exact Or.inl h
            · exact Or.inr h
          have hf2_eq : f 2 = -1 := by
            rcases hf2_cases with h1 | hm1
            · exfalso
              have h := hL1 2
              rw [h1] at h
              norm_num [hf1] at h
            · exact hm1
          have hf_neg2 : f (-2) = 1 := by
            rw [hneg2, hu, hf2_eq]; norm_num
          have hstep3 : ∀ k : ℤ, f k = 0 →
              f (k + 1) = 1 ∧ f (k + 2) = -1 ∧ f (k + 3) = 0 := by
            intro k hk
            have hk1 : f (k + 1) = 1 := by
              simpa [add_comm] using (hL3 k hk).2.2
            have hk2 : f (k + 2) = -1 := by
              have h := hf (-1) (-(k + 1))
              have hmul : (-1 : ℤ) * -(k + 1) = k + 1 := by ring
              have hsub : (1 : ℤ) - -(k + 1) = k + 2 := by ring
              rw [hmul, hk1, hsub, hu] at h
              have : (-1 : ℤ) - 1 = -2 := by norm_num
              rw [this, hf_neg2] at h
              linarith
            have hk3 : f (k + 3) = 0 := by
              have h := hL1 (k + 2)
              rw [hk2] at h
              have : k + 2 - (-1) = k + 3 := by ring
              rw [this] at h
              exact h
            exact ⟨hk1, hk2, hk3⟩
          have hdiv3_nat : ∀ n : ℕ, f (3 * (n : ℤ)) = 0 := by
            intro n
            induction n with
            | zero => simpa using hf0
            | succ n ih =>
              have h := (hstep3 (3 * (n : ℤ)) ih).2.2
              have heq : 3 * ((n + 1 : ℕ) : ℤ) = 3 * (n : ℤ) + 3 := by push_cast; ring
              rw [heq]; exact h
          have hdiv3 : ∀ q : ℤ, f (3 * q) = 0 := by
            intro q
            rcases Int.natAbs_eq q with hq | hq
            · rw [hq]; exact hdiv3_nat q.natAbs
            · have h0 := hdiv3_nat q.natAbs
              have hneg := (hL3 (3 * (q.natAbs : ℤ)) h0).2.1
              have heq : 3 * q = -(3 * (q.natAbs : ℤ)) := by omega
              rw [heq]; exact hneg
          funext x
          have hmod := Int.emod_add_mul_ediv x 3
          have h0 := Int.emod_nonneg x (by norm_num : (3 : ℤ) ≠ 0)
          have h1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 3)
          have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
          rcases hx with hx0 | hx1 | hx2
          · have hd : (3 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero hx0
            rw [if_pos hd]
            have hx_eq : x = 3 * (x / 3) := by omega
            rw [hx_eq]; exact hdiv3 (x / 3)
          · have hnd : ¬ (3 : ℤ) ∣ x := by
              intro h; have := Int.emod_eq_zero_of_dvd h; omega
            have hd1 : (3 : ℤ) ∣ x - 1 := ⟨x / 3, by omega⟩
            rw [if_neg hnd, if_pos hd1]
            have hx_eq : x = 3 * (x / 3) + 1 := by omega
            rw [hx_eq]; exact (hstep3 (3 * (x / 3)) (hdiv3 (x / 3))).1
          · have hnd : ¬ (3 : ℤ) ∣ x := by
              intro h; have := Int.emod_eq_zero_of_dvd h; omega
            have hnd1 : ¬ (3 : ℤ) ∣ x - 1 := by
              rintro ⟨q, hq⟩; omega
            rw [if_neg hnd, if_neg hnd1]
            have hx_eq : x = 3 * (x / 3) + 2 := by omega
            rw [hx_eq]; exact (hstep3 (3 * (x / 3)) (hdiv3 (x / 3))).2.1

private lemma PB006_verify_zero :
    ∀ x y : ℤ, ((fun _ : ℤ => (0 : ℤ)) (x - (fun _ : ℤ => (0 : ℤ)) (x * y))) =
      (fun _ : ℤ => (0 : ℤ)) x * (fun _ : ℤ => (0 : ℤ)) (1 - y) := by
  intros; simp

private lemma PB006_verify_one :
    ∀ x y : ℤ, ((fun _ : ℤ => (1 : ℤ)) (x - (fun _ : ℤ => (1 : ℤ)) (x * y))) =
      (fun _ : ℤ => (1 : ℤ)) x * (fun _ : ℤ => (1 : ℤ)) (1 - y) := by
  intros; simp

private lemma PB006_verify_id :
    ∀ x y : ℤ, (id (x - id (x * y))) = id x * id (1 - y) := by
  intros; simp [id]; ring

private lemma PB006_verify_mod2 :
    ∀ x y : ℤ, ((fun x : ℤ => x % 2) (x - (fun x : ℤ => x % 2) (x * y))) =
      (fun x : ℤ => x % 2) x * (fun x : ℤ => x % 2) (1 - y) := by
  intro x y
  simp only
  rw [Int.mul_emod, Int.sub_emod]
  have hy1 : (1 - y) % 2 = (1 - y % 2) % 2 := by
    rw [Int.sub_emod]; norm_num
  rw [hy1, Int.sub_emod]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by
    have h1 := Int.emod_nonneg x (by norm_num : (2 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2)
    omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by
    have h1 := Int.emod_nonneg y (by norm_num : (2 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 2)
    omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> norm_num

private lemma PB006_verify_mod3 :
    ∀ x y : ℤ, ((fun x : ℤ => if 3 ∣ x then 0 else if 3 ∣ x - 1 then 1 else -1)
        (x - (fun x : ℤ => if 3 ∣ x then 0 else if 3 ∣ x - 1 then 1 else -1) (x * y))) =
      (fun x : ℤ => if 3 ∣ x then 0 else if 3 ∣ x - 1 then 1 else -1) x *
      (fun x : ℤ => if 3 ∣ x then 0 else if 3 ∣ x - 1 then 1 else -1) (1 - y) := by
  intro x y
  have hm : ∀ t : ℤ, (if 3 ∣ t then (0 : ℤ) else if 3 ∣ t - 1 then 1 else -1) =
      (if t % 3 = 0 then (0 : ℤ) else if t % 3 = 1 then 1 else -1) := by
    intro t
    have h0 := Int.emod_nonneg t (by norm_num : (3 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos t (by norm_num : (0 : ℤ) < 3)
    have hd0 : 3 ∣ t ↔ t % 3 = 0 := by
      constructor
      · rintro ⟨k, rfl⟩; rw [Int.mul_emod]; norm_num
      · intro h; exact Int.dvd_of_emod_eq_zero h
    have hd1 : 3 ∣ t - 1 ↔ t % 3 = 1 := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
      omega
    by_cases hc : t % 3 = 0
    · rw [if_pos (hd0.mpr hc), if_pos hc]
    · rw [if_neg (mt hd0.mp hc)]
      by_cases hc1 : t % 3 = 1
      · rw [if_pos (hd1.mpr hc1), if_neg hc, if_pos hc1]
      · rw [if_neg (mt hd1.mp hc1), if_neg hc, if_neg hc1]
  simp only
  rw [hm, hm, hm, hm, Int.mul_emod, Int.sub_emod]
  have hy1 : (1 - y) % 3 = (1 - y % 3) % 3 := by
    rw [Int.sub_emod]; norm_num
  rw [hy1, Int.sub_emod]
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by
    have h1 := Int.emod_nonneg x (by norm_num : (3 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 3)
    omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by
    have h1 := Int.emod_nonneg y (by norm_num : (3 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 3)
    omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] <;> norm_num

theorem PBAdvanced006 :
    {f : ℤ → ℤ | ∀ x y, f (x - f (x * y)) = f x * f (1 - y)}
      = {(fun _ => 0), (fun _ => 1), id, (fun x => x % 2),
          (fun x => if 3 ∣ x then 0 else if 3 ∣ x - 1 then 1
            else -1)} := by
  ext f
  constructor
  · intro hf
    rcases PB006_classify f hf with h | h | h | h | h <;> simp [h]
  · intro hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact PB006_verify_zero
    · exact PB006_verify_one
    · exact PB006_verify_id
    · exact PB006_verify_mod2
    · exact PB006_verify_mod3
