import Mathlib

structure PreNecklaces where
  c : Fin 7 → Fin 2
  color : ∃ S : Finset (Fin 7), S.card = 4 ∧ ∀ i ∈ S, c i = 0
  deriving Fintype

def myDihedralGroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure {finRotate n, Fin.revPerm}

instance Necklaces.setoid : Setoid PreNecklaces where
  r n1 n2 := ∃ s ∈ myDihedralGroup 7, n1.c = n2.c ∘ s
  iseqv :=
  { refl n := ⟨1, one_mem _, by simp⟩
    symm := by
      rintro m n ⟨p, hp, eqp⟩
      refine ⟨p⁻¹, inv_mem hp, eqp ▸ ?_⟩
      ext x
      simp
    trans := by
      rintro a b c ⟨p, hp, eqp⟩ ⟨q, hq, eqq⟩
      refine ⟨q * p, mul_mem hq hp, ?_⟩
      rw [eqp, eqq]
      ext x
      simp }

abbrev Necklaces := Quotient Necklaces.setoid

noncomputable instance : Fintype Necklaces := by
  have := Quotient.finite (Necklaces.setoid)
  exact Fintype.ofFinite Necklaces

abbrev brualdi_ch14_26_solution : ℕ := 9

def r7 : Equiv.Perm (Fin 7) := finRotate 7
def v7 : Equiv.Perm (Fin 7) := Fin.revPerm

private lemma r7_pow_7 : r7 ^ 7 = 1 := by
  ext x; fin_cases x <;> decide

private lemma v7_sq : v7 * v7 = 1 := by
  ext x; fin_cases x <;> decide

private lemma v7_r7 : v7 * r7 = r7 ^ 6 * v7 := by
  ext x; fin_cases x <;> decide

private lemma r7_pow_mod (k : ℕ) : r7 ^ k = r7 ^ (k % 7) := by
  conv_lhs => rw [← Nat.div_add_mod k 7]
  rw [pow_add, pow_mul, r7_pow_7, one_pow, one_mul]

private lemma v7_mul_r7_pow (k : ℕ) : v7 * r7 ^ k = r7 ^ (6 * k) * v7 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, v7_r7, ← mul_assoc, ← pow_add]
    ring_nf

private def D7 : Finset (Equiv.Perm (Fin 7)) :=
  ((Finset.range 7).image (fun k => r7 ^ k)) ∪
  ((Finset.range 7).image (fun k => r7 ^ k * v7))

private lemma mem_D7_pow (k : ℕ) : r7 ^ k ∈ D7 := by
  rw [r7_pow_mod k]
  simp only [D7, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact Or.inl ⟨k % 7, Nat.mod_lt _ (by omega), rfl⟩

private lemma mem_D7_pow_v (k : ℕ) : r7 ^ k * v7 ∈ D7 := by
  rw [r7_pow_mod k]
  simp only [D7, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact Or.inr ⟨k % 7, Nat.mod_lt _ (by omega), rfl⟩

private lemma D7_one : (1 : Equiv.Perm (Fin 7)) ∈ D7 := by
  simpa using mem_D7_pow 0

private lemma D7_mul : ∀ a ∈ D7, ∀ b ∈ D7, a * b ∈ D7 := by
  intro a ha b hb
  simp only [D7, Finset.mem_union, Finset.mem_image, Finset.mem_range] at ha hb
  rcases ha with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> rcases hb with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
  · rw [← pow_add]; exact mem_D7_pow _
  · rw [← mul_assoc, ← pow_add]; exact mem_D7_pow_v _
  · rw [mul_assoc, v7_mul_r7_pow, ← mul_assoc, ← pow_add]; exact mem_D7_pow_v _
  · rw [mul_assoc, ← mul_assoc v7 (r7 ^ j) v7, v7_mul_r7_pow, mul_assoc, v7_sq, mul_one, ← pow_add]
    exact mem_D7_pow _

private lemma D7_inv : ∀ a ∈ D7, a⁻¹ ∈ D7 := by
  intro a ha
  simp only [D7, Finset.mem_union, Finset.mem_image, Finset.mem_range] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have hinv : (r7 ^ i)⁻¹ = r7 ^ (7 - i) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, Nat.add_sub_of_le (by omega), r7_pow_7]
    rw [hinv]; exact mem_D7_pow _
  · have hinv : (r7 ^ i * v7)⁻¹ = r7 ^ i * v7 := by
      apply inv_eq_of_mul_eq_one_right
      rw [mul_assoc, ← mul_assoc v7 (r7 ^ i) v7, v7_mul_r7_pow, mul_assoc, v7_sq, mul_one,
          ← pow_add, show i + 6 * i = 7 * i by omega, pow_mul, r7_pow_7, one_pow]
    rw [hinv]; exact mem_D7_pow_v _

private def D7Group : Subgroup (Equiv.Perm (Fin 7)) where
  carrier := {x | x ∈ D7}
  mul_mem' := fun ha hb => D7_mul _ ha _ hb
  one_mem' := D7_one
  inv_mem' := fun ha => D7_inv _ ha

private lemma D7Group_eq : D7Group = myDihedralGroup 7 := by
  apply le_antisymm
  · intro x hx
    change x ∈ D7 at hx
    have hr : r7 ∈ myDihedralGroup 7 := Subgroup.subset_closure (by simp [r7])
    have hv : v7 ∈ myDihedralGroup 7 := Subgroup.subset_closure (by simp [v7])
    simp only [D7, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
    · exact Subgroup.pow_mem _ hr k
    · exact mul_mem (Subgroup.pow_mem _ hr k) hv
  · rw [myDihedralGroup]
    apply (Subgroup.closure_le D7Group).mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simpa [D7Group, r7] using mem_D7_pow 1
    · simpa [D7Group, v7] using mem_D7_pow_v 0

private lemma mem_myDihedralGroup_iff (s : Equiv.Perm (Fin 7)) :
    s ∈ myDihedralGroup 7 ↔ s ∈ D7 := by
  rw [← D7Group_eq]
  simp [D7Group]

private abbrev validC (c : Fin 7 → Fin 2) : Prop :=
  4 ≤ (Finset.univ.filter (fun i => c i = 0)).card

private lemma validC_iff_color (c : Fin 7 → Fin 2) :
    validC c ↔ ∃ S : Finset (Fin 7), S.card = 4 ∧ ∀ i ∈ S, c i = 0 := by
  constructor
  · intro h
    rcases Finset.exists_subset_card_eq h with ⟨S, hSsub, hScard⟩
    refine ⟨S, hScard, ?_⟩
    intro i hi
    exact (Finset.mem_filter.mp (hSsub hi)).2
  · rintro ⟨S, hS, hzero⟩
    have hsub : S ⊆ Finset.univ.filter (fun i => c i = 0) := by
      intro i hi
      simp [hzero i hi]
    calc 4 = S.card := hS.symm
      _ ≤ (Finset.univ.filter (fun i => c i = 0)).card := Finset.card_le_card hsub

private def repMask (i : Fin 9) : ℕ :=
  match i.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | 4 => 9
  | 5 => 7
  | 6 => 11
  | 7 => 19
  | _ => 21

private def reps (i : Fin 9) (x : Fin 7) : Fin 2 :=
  ⟨(repMask i / 2 ^ x.1) % 2, Nat.mod_lt _ (by omega)⟩

private def d7Action (k : Fin 7) (b : Bool) (x : Fin 7) : Fin 7 :=
  if b then ⟨(6 - x.1 + k.1) % 7, Nat.mod_lt _ (by omega)⟩
  else ⟨(x.1 + k.1) % 7, Nat.mod_lt _ (by omega)⟩

private lemma r7_apply (x : Fin 7) : r7 x = ⟨(x.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ := by
  fin_cases x <;> decide

private lemma v7_apply (x : Fin 7) : v7 x = ⟨6 - x.1, by omega⟩ := by
  fin_cases x <;> decide

private lemma r7_pow_apply (k : ℕ) (x : Fin 7) :
    (r7 ^ k) x = ⟨(x.1 + k) % 7, Nat.mod_lt _ (by omega)⟩ := by
  induction k generalizing x with
  | zero =>
    apply Fin.ext
    simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, r7_apply]
    apply Fin.ext
    change ((x.1 + k) % 7 + 1) % 7 = (x.1 + (k + 1)) % 7
    omega

private lemma d7Action_eq_perm (k : Fin 7) (b : Bool) :
    ∃ s ∈ D7, (∀ x : Fin 7, s x = d7Action k b x) := by
  cases b with
  | false =>
    refine ⟨r7 ^ k.1, mem_D7_pow k.1, fun x => ?_⟩
    simp [d7Action, r7_pow_apply]
  | true =>
    refine ⟨r7 ^ k.1 * v7, mem_D7_pow_v k.1, fun x => ?_⟩
    simp [d7Action, Equiv.Perm.mul_apply, r7_pow_apply, v7_apply]

private lemma perm_eq_d7Action (s : Equiv.Perm (Fin 7)) (hs : s ∈ D7) :
    ∃ (k : Fin 7) (b : Bool), ∀ x : Fin 7, s x = d7Action k b x := by
  simp only [D7, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hs
  rcases hs with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · refine ⟨⟨k, hk⟩, false, fun x => ?_⟩
    simp [d7Action, r7_pow_apply]
  · refine ⟨⟨k, hk⟩, true, fun x => ?_⟩
    simp [d7Action, Equiv.Perm.mul_apply, r7_pow_apply, v7_apply]

private def countZeros (c : Fin 7 → Fin 2) : ℕ :=
  (if c 0 = 0 then 1 else 0) + (if c 1 = 0 then 1 else 0) + (if c 2 = 0 then 1 else 0) +
  (if c 3 = 0 then 1 else 0) + (if c 4 = 0 then 1 else 0) + (if c 5 = 0 then 1 else 0) +
  (if c 6 = 0 then 1 else 0)

private lemma countZeros_eq (c : Fin 7 → Fin 2) :
    countZeros c = (Finset.univ.filter (fun i => c i = 0)).card := by
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [countZeros]
  omega

private def maskToFn (m : Fin 128) : Fin 7 → Fin 2 :=
  fun i => ⟨(m.1 / 2 ^ i.1) % 2, Nat.mod_lt _ (by omega)⟩

private def fnToMask (c : Fin 7 → Fin 2) : Fin 128 :=
  ⟨(c 0).1 + 2 * (c 1).1 + 4 * (c 2).1 + 8 * (c 3).1 + 16 * (c 4).1 + 32 * (c 5).1 + 64 * (c 6).1, by
    have h0 := (c 0).2; have h1 := (c 1).2; have h2 := (c 2).2; have h3 := (c 3).2
    have h4 := (c 4).2; have h5 := (c 5).2; have h6 := (c 6).2; omega⟩

private lemma maskToFn_fnToMask (c : Fin 7 → Fin 2) : maskToFn (fnToMask c) = c := by
  funext i
  apply Fin.ext
  have h0 := (c 0).2; have h1 := (c 1).2; have h2 := (c 2).2; have h3 := (c 3).2
  have h4 := (c 4).2; have h5 := (c 5).2; have h6 := (c 6).2
  fin_cases i <;> simp [maskToFn, fnToMask] <;> omega

private lemma reps_valid : ∀ i : Fin 9, validC (reps i) := by
  intro i
  rw [validC, ← countZeros_eq]
  fin_cases i <;> decide

private def witBlk0 : ℕ → Fin 9 × Fin 7 × Bool
  | 0 => (0, 0, false) | 1 => (1, 0, false) | 2 => (1, 2, true) | 3 => (2, 0, false)
  | 4 => (1, 3, true) | 5 => (3, 0, false) | 6 => (2, 3, true) | 7 => (5, 0, false)
  | 8 => (1, 4, false) | 9 => (4, 0, false) | 10 => (3, 4, true) | 11 => (6, 0, false)
  | 12 => (2, 4, true) | 13 => (6, 4, true) | 14 => (5, 4, true) | _ => (0, 0, false)

private def witBlk1 : ℕ → Fin 9 × Fin 7 × Bool
  | 0 => (1, 3, false) | 1 => (4, 1, true) | 2 => (4, 5, true) | 3 => (7, 0, false)
  | 4 => (3, 5, false) | 5 => (8, 0, false) | 6 => (6, 6, false) | 8 => (2, 4, false)
  | 9 => (7, 4, false) | 10 => (6, 5, true) | 12 => (5, 5, false) | _ => (0, 0, false)

private def witBlk2 : ℕ → Fin 9 × Fin 7 × Bool
  | 0 => (1, 2, false) | 1 => (3, 1, true) | 2 => (4, 2, false) | 3 => (6, 2, true)
  | 4 => (4, 5, false) | 5 => (8, 2, false) | 6 => (7, 3, true) | 8 => (3, 4, false)
  | 9 => (8, 1, true) | 10 => (8, 6, false) | 12 => (6, 5, false) | _ => (0, 0, false)

private def witBlk3 : ℕ → Fin 9 × Fin 7 × Bool
  | 0 => (2, 3, false) | 1 => (6, 3, false) | 2 => (7, 3, false) | 4 => (6, 6, true)
  | 8 => (5, 4, false) | _ => (0, 0, false)

private def witBlk4 : ℕ → Fin 9 × Fin 7 × Bool
  | 0 => (1, 0, true) | 1 => (2, 1, false) | 2 => (3, 1, false) | 3 => (5, 1, false)
  | 4 => (4, 1, false) | 5 => (6, 1, false) | 6 => (6, 3, true) | 8 => (4, 0, true)
  | 9 => (7, 1, false) | 10 => (8, 1, false) | 12 => (7, 4, true) | _ => (0, 0, false)

private def witBlk5 : ℕ → Fin 9 × Fin 7 × Bool
  | 0 => (3, 0, true) | 1 => (6, 1, true) | 2 => (8, 2, true) | 4 => (8, 0, true)
  | 8 => (6, 4, false) | _ => (0, 0, false)

private def witBlk6 : ℕ → Fin 9 × Fin 7 × Bool
  | 0 => (2, 0, true) | 1 => (5, 1, true) | 2 => (6, 2, false) | 4 => (7, 0, true)
  | 8 => (6, 0, true) | _ => (0, 0, false)

private def witBlk7 : ℕ → Fin 9 × Fin 7 × Bool
  | 0 => (5, 0, true) | _ => (0, 0, false)

private def witFn (m : ℕ) : Fin 9 × Fin 7 × Bool :=
  match m / 16 with
  | 0 => witBlk0 (m % 16)
  | 1 => witBlk1 (m % 16)
  | 2 => witBlk2 (m % 16)
  | 3 => witBlk3 (m % 16)
  | 4 => witBlk4 (m % 16)
  | 5 => witBlk5 (m % 16)
  | 6 => witBlk6 (m % 16)
  | _ => witBlk7 (m % 16)

-- Fast pure-Nat bit check avoids expensive Fin/Array reduction depth under default maxHeartbeats
private def bitAt (m x : ℕ) : ℕ := (m / 2 ^ x) % 2

private def countZerosNat (m : ℕ) : ℕ :=
  (if bitAt m 0 = 0 then 1 else 0) + (if bitAt m 1 = 0 then 1 else 0) +
  (if bitAt m 2 = 0 then 1 else 0) + (if bitAt m 3 = 0 then 1 else 0) +
  (if bitAt m 4 = 0 then 1 else 0) + (if bitAt m 5 = 0 then 1 else 0) +
  (if bitAt m 6 = 0 then 1 else 0)

private def actIdx (k : ℕ) (b : Bool) (x : ℕ) : ℕ :=
  if b then (6 - x + k) % 7 else (x + k) % 7

private def checkOneMask (m : ℕ) : Bool :=
  if countZerosNat m < 4 then true
  else
    let w := witFn m
    let rm := repMask w.1
    (bitAt m 0 == bitAt rm (actIdx w.2.1.1 w.2.2 0)) &&
    (bitAt m 1 == bitAt rm (actIdx w.2.1.1 w.2.2 1)) &&
    (bitAt m 2 == bitAt rm (actIdx w.2.1.1 w.2.2 2)) &&
    (bitAt m 3 == bitAt rm (actIdx w.2.1.1 w.2.2 3)) &&
    (bitAt m 4 == bitAt rm (actIdx w.2.1.1 w.2.2 4)) &&
    (bitAt m 5 == bitAt rm (actIdx w.2.1.1 w.2.2 5)) &&
    (bitAt m 6 == bitAt rm (actIdx w.2.1.1 w.2.2 6))

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkOneMask (start + n) && checkRange start n

private lemma checkRange_sound {start len : ℕ} (h : checkRange start len = true) :
    ∀ k < len, checkOneMask (start + k) = true := by
  induction len with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro k hk
    by_cases hkn : k = n
    · subst hkn; exact h.1
    · exact ih h.2 k (by omega)

private lemma cr0 : checkRange 0 16 = true := by rfl
private lemma cr1 : checkRange 16 16 = true := by rfl
private lemma cr2 : checkRange 32 16 = true := by rfl
private lemma cr3 : checkRange 48 16 = true := by rfl
private lemma cr4 : checkRange 64 16 = true := by rfl
private lemma cr5 : checkRange 80 16 = true := by rfl
private lemma cr6 : checkRange 96 16 = true := by rfl
private lemma cr7 : checkRange 112 16 = true := by rfl

private lemma checkOneMask_all (m : ℕ) (hm : m < 128) : checkOneMask m = true := by
  have hq : m / 16 < 8 := by omega
  have hr : m % 16 < 16 := Nat.mod_lt _ (by omega)
  have hdecomp : 16 * (m / 16) + m % 16 = m := by omega
  rcases (show m / 16 = 0 ∨ m / 16 = 1 ∨ m / 16 = 2 ∨ m / 16 = 3 ∨
      m / 16 = 4 ∨ m / 16 = 5 ∨ m / 16 = 6 ∨ m / 16 = 7 by omega) with
    h | h | h | h | h | h | h | h
  · have := checkRange_sound cr0 (m % 16) hr; rwa [show 0 + m % 16 = m by omega] at this
  · have := checkRange_sound cr1 (m % 16) hr; rwa [show 16 + m % 16 = m by omega] at this
  · have := checkRange_sound cr2 (m % 16) hr; rwa [show 32 + m % 16 = m by omega] at this
  · have := checkRange_sound cr3 (m % 16) hr; rwa [show 48 + m % 16 = m by omega] at this
  · have := checkRange_sound cr4 (m % 16) hr; rwa [show 64 + m % 16 = m by omega] at this
  · have := checkRange_sound cr5 (m % 16) hr; rwa [show 80 + m % 16 = m by omega] at this
  · have := checkRange_sound cr6 (m % 16) hr; rwa [show 96 + m % 16 = m by omega] at this
  · have := checkRange_sound cr7 (m % 16) hr; rwa [show 112 + m % 16 = m by omega] at this

private lemma countZerosNat_eq (m : Fin 128) : countZerosNat m.1 = countZeros (maskToFn m) := by
  simp [countZerosNat, countZeros, maskToFn, bitAt, Fin.ext_iff]

private lemma reps_cover_mask_wit (m : Fin 128) (hm : 4 ≤ countZeros (maskToFn m))
    (x : Fin 7) :
    let w := witFn m.1
    maskToFn m x = reps w.1 (d7Action w.2.1 w.2.2 x) := by
  dsimp only
  have hc := checkOneMask_all m.1 m.2
  have hge : ¬ countZerosNat m.1 < 4 := by
    rw [countZerosNat_eq m]; omega
  simp only [checkOneMask, hge, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
  apply Fin.ext
  have hact : (d7Action (witFn m.1).2.1 (witFn m.1).2.2 x).1 =
      actIdx (witFn m.1).2.1.1 (witFn m.1).2.2 x.1 := by
    cases (witFn m.1).2.2 <;> simp [d7Action, actIdx]
  change bitAt m.1 x.1 = bitAt (repMask (witFn m.1).1) (d7Action (witFn m.1).2.1 (witFn m.1).2.2 x).1
  rw [hact]
  fin_cases x
  · exact hc.1.1.1.1.1.1
  · exact hc.1.1.1.1.1.2
  · exact hc.1.1.1.1.2
  · exact hc.1.1.1.2
  · exact hc.1.1.2
  · exact hc.1.2
  · exact hc.2

private lemma reps_cover_mask : ∀ m : Fin 128, 4 ≤ countZeros (maskToFn m) →
    ∃ i : Fin 9, ∃ (k : Fin 7) (b : Bool), ∀ x : Fin 7, maskToFn m x = reps i (d7Action k b x) := by
  intro m hm
  let w := witFn m.1
  exact ⟨w.1, w.2.1, w.2.2, reps_cover_mask_wit m hm⟩

private lemma reps_cover_action : ∀ c : Fin 7 → Fin 2, validC c →
    ∃ i : Fin 9, ∃ (k : Fin 7) (b : Bool), ∀ x : Fin 7, c x = reps i (d7Action k b x) := by
  intro c hc
  have hc' : 4 ≤ countZeros (maskToFn (fnToMask c)) := by
    rw [maskToFn_fnToMask c, countZeros_eq c]
    exact hc
  rcases reps_cover_mask (fnToMask c) hc' with ⟨i, k, b, h⟩
  exact ⟨i, k, b, fun x => by rw [← maskToFn_fnToMask c]; exact h x⟩

private def pairDistinct (i j : Fin 9) : Bool :=
  (List.range 7).all fun k =>
    [false, true].all fun b =>
      !((bitAt (repMask i) 0 == bitAt (repMask j) (actIdx k b 0)) &&
        (bitAt (repMask i) 1 == bitAt (repMask j) (actIdx k b 1)) &&
        (bitAt (repMask i) 2 == bitAt (repMask j) (actIdx k b 2)) &&
        (bitAt (repMask i) 3 == bitAt (repMask j) (actIdx k b 3)) &&
        (bitAt (repMask i) 4 == bitAt (repMask j) (actIdx k b 4)) &&
        (bitAt (repMask i) 5 == bitAt (repMask j) (actIdx k b 5)) &&
        (bitAt (repMask i) 6 == bitAt (repMask j) (actIdx k b 6)))

private lemma pairDistinct_ne : ∀ i j : Fin 9, i ≠ j → pairDistinct i j = true := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl

private lemma reps_distinct_action : ∀ i j : Fin 9,
    (∃ (k : Fin 7) (b : Bool), ∀ x : Fin 7, reps i x = reps j (d7Action k b x)) → i = j := by
  rintro i j ⟨k, b, h⟩
  by_contra hij
  have hd := pairDistinct_ne i j hij
  simp only [pairDistinct, List.all_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hd
  have hkb := hd k.1 k.2 b (by cases b <;> simp)
  have hb0 : bitAt (repMask i) 0 = bitAt (repMask j) (actIdx k.1 b 0) := by
    have := congrArg Fin.val (h 0); cases b <;> simpa [reps, d7Action, bitAt, actIdx] using this
  have hb1 : bitAt (repMask i) 1 = bitAt (repMask j) (actIdx k.1 b 1) := by
    have := congrArg Fin.val (h 1); cases b <;> simpa [reps, d7Action, bitAt, actIdx] using this
  have hb2 : bitAt (repMask i) 2 = bitAt (repMask j) (actIdx k.1 b 2) := by
    have := congrArg Fin.val (h 2); cases b <;> simpa [reps, d7Action, bitAt, actIdx] using this
  have hb3 : bitAt (repMask i) 3 = bitAt (repMask j) (actIdx k.1 b 3) := by
    have := congrArg Fin.val (h 3); cases b <;> simpa [reps, d7Action, bitAt, actIdx] using this
  have hb4 : bitAt (repMask i) 4 = bitAt (repMask j) (actIdx k.1 b 4) := by
    have := congrArg Fin.val (h 4); cases b <;> simpa [reps, d7Action, bitAt, actIdx] using this
  have hb5 : bitAt (repMask i) 5 = bitAt (repMask j) (actIdx k.1 b 5) := by
    have := congrArg Fin.val (h 5); cases b <;> simpa [reps, d7Action, bitAt, actIdx] using this
  have hb6 : bitAt (repMask i) 6 = bitAt (repMask j) (actIdx k.1 b 6) := by
    have := congrArg Fin.val (h 6); cases b <;> simpa [reps, d7Action, bitAt, actIdx] using this
  simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6] at hkb

private lemma reps_cover : ∀ c : Fin 7 → Fin 2, validC c →
    ∃ i : Fin 9, ∃ s ∈ D7, c = reps i ∘ s := by
  intro c hc
  rcases reps_cover_action c hc with ⟨i, k, b, h⟩
  rcases d7Action_eq_perm k b with ⟨s, hs, hseq⟩
  refine ⟨i, s, hs, ?_⟩
  ext x
  simp [h x, hseq x]

private lemma reps_distinct : ∀ i j : Fin 9,
    (∃ s ∈ D7, reps i = reps j ∘ s) → i = j := by
  rintro i j ⟨s, hs, heq⟩
  rcases perm_eq_d7Action s hs with ⟨k, b, hseq⟩
  apply reps_distinct_action i j
  refine ⟨k, b, fun x => ?_⟩
  have hx := congrFun heq x
  simpa [hseq x] using hx

private noncomputable def repPre (i : Fin 9) : PreNecklaces :=
  ⟨reps i, (validC_iff_color _).mp (reps_valid i)⟩

private lemma card_eq_nine : Fintype.card Necklaces = 9 := by
  classical
  have hcover : ∀ x : PreNecklaces, ∃ i : Fin 9, Necklaces.setoid.r x (repPre i) := by
    intro x
    rcases reps_cover x.c ((validC_iff_color x.c).mpr x.color) with ⟨i, s, hsD, heq⟩
    refine ⟨i, s, (mem_myDihedralGroup_iff s).mpr hsD, ?_⟩
    simpa [repPre] using heq
  have huniq : ∀ i j : Fin 9, Necklaces.setoid.r (repPre i) (repPre j) → i = j := by
    intro i j h
    rcases h with ⟨s, hsG, heq⟩
    exact reps_distinct i j ⟨s, (mem_myDihedralGroup_iff s).mp hsG, heq⟩
  let f : PreNecklaces → Fin 9 := fun x => Classical.choose (hcover x)
  have hf : ∀ x, Necklaces.setoid.r x (repPre (f x)) := fun x => Classical.choose_spec (hcover x)
  have hf_respect : ∀ x y, Necklaces.setoid.r x y → f x = f y := by
    intro x y hxy
    apply huniq (f x) (f y)
    have h1 : Necklaces.setoid.r (repPre (f x)) x := Necklaces.setoid.iseqv.symm (hf x)
    have h2 : Necklaces.setoid.r (repPre (f x)) y := Necklaces.setoid.iseqv.trans h1 hxy
    have h3 : Necklaces.setoid.r (repPre (f x)) (repPre (f y)) :=
      Necklaces.setoid.iseqv.trans h2 (hf y)
    rcases h3 with ⟨s, hs, heq⟩
    exact ⟨s, hs, by simpa [repPre] using heq⟩
  let F : Necklaces → Fin 9 := Quotient.lift f (fun x y h => hf_respect x y h)
  let Gmap : Fin 9 → Necklaces := fun i => Quotient.mk Necklaces.setoid (repPre i)
  have left_inv : ∀ q : Necklaces, Gmap (F q) = q := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      change Quotient.mk Necklaces.setoid (repPre (f x)) = Quotient.mk Necklaces.setoid x
      exact (Quotient.sound (hf x)).symm
  have right_inv : ∀ i : Fin 9, F (Gmap i) = i := by
    intro i
    change f (repPre i) = i
    let j := f (repPre i)
    have hj : Necklaces.setoid.r (repPre i) (repPre j) := hf (repPre i)
    have : i = j := huniq i j hj
    exact this.symm
  let e : Necklaces ≃ Fin 9 :=
    { toFun := F, invFun := Gmap, left_inv := left_inv, right_inv := right_inv }
  calc Fintype.card Necklaces = Fintype.card (Fin 9) := Fintype.card_congr e
    _ = 9 := Fintype.card_fin 9

/--
How many different necklaces are there that contain four red and three blue beads?
-/
theorem brualdi_ch14_26 : Fintype.card Necklaces = brualdi_ch14_26_solution := by
  simpa [brualdi_ch14_26_solution] using card_eq_nine
