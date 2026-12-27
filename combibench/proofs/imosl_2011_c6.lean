import Mathlib

def appears (W : ℤ → Fin 2) (U : Σ n, Fin n → Fin 2) : Prop :=
  ∃ k, ∀ i : Fin U.1, U.2 i = W (k + i)

def ubiquitous (W : ℤ → Fin 2) (U : Σ n, Fin n → Fin 2) : Prop :=
  appears W ⟨U.1 + 1, Fin.snoc U.2 0⟩ ∧ -- U a
  appears W ⟨U.1 + 1, Fin.snoc U.2 1⟩ ∧ -- U b
  appears W ⟨U.1 + 1, Fin.cons 0 U.2⟩ ∧ -- a U
  appears W ⟨U.1 + 1, Fin.cons 1 U.2⟩ -- b U

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma periodic_mod_eq (W : ℤ → Fin 2) (N : ℕ) (hW : Function.Periodic W N)
    (x y : ℤ) (h : x % (N : ℤ) = y % (N : ℤ)) : W x = W y := by
  have hmod : ∀ z : ℤ, W z = W (z % (N : ℤ)) := by
    intro z
    have h1 : W (z % (N : ℤ) + (z / (N : ℤ)) * (N : ℤ)) = W (z % (N : ℤ)) := by
      simpa using (hW.int_mul (z / (N : ℤ))) (z % (N : ℤ))
    have h2 : z % (N : ℤ) + (z / (N : ℤ)) * (N : ℤ) = z := by
      have := Int.mul_ediv_add_emod z (N : ℤ)
      linarith
    rw [h2] at h1
    exact h1
  rw [hmod x, hmod y, h]

private def occ (W : ℤ → Fin 2) (N : ℕ) (U : Σ k, Fin k → Fin 2) : Finset (Fin N) :=
  Finset.univ.filter (fun s : Fin N => ∀ i : Fin U.1, U.2 i = W ((s.1 : ℤ) + (i.1 : ℤ)))

private lemma appears_iff_occ_nonempty (W : ℤ → Fin 2) (N : ℕ) (hN : 0 < N)
    (hW : Function.Periodic W N) (U : Σ k, Fin k → Fin 2) :
    appears W U ↔ (occ W N U).Nonempty := by
  constructor
  · rintro ⟨k, hk⟩
    have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    let r : ℤ := k % (N : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k (ne_of_gt hNpos)
    have hrN : r < (N : ℤ) := Int.emod_lt_of_pos k hNpos
    let s : Fin N := ⟨r.toNat, by omega⟩
    have hs : (s.1 : ℤ) = r := Int.toNat_of_nonneg hr0
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩⟩
    rw [hk i]
    apply periodic_mod_eq W N hW
    rw [hs]
    show (k + (i.1 : ℤ)) % (N : ℤ) = (k % (N : ℤ) + (i.1 : ℤ)) % (N : ℤ)
    rw [Int.add_emod (k % (N : ℤ)), Int.emod_emod, ← Int.add_emod]
  · rintro ⟨s, hs⟩
    exact ⟨(s.1 : ℤ), (Finset.mem_filter.mp hs).2⟩

private lemma occ_card_le_one_of_len_ge (W : ℤ → Fin 2) (N : ℕ) (hN : 0 < N)
    (hW : Function.Periodic W N) (hW' : ∀ N', 0 < N' ∧ N' < N → ¬ Function.Periodic W N')
    (U : Σ k, Fin k → Fin 2) (hU : N ≤ U.1) :
    (occ W N U).card ≤ 1 := by
  have haux : ∀ a b : Fin N, a ∈ occ W N U → b ∈ occ W N U → a.1 < b.1 → False := by
    intro a b ha hb hab
    have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    let N' : ℕ := b.1 - a.1
    have hN'1 : 0 < N' := by omega
    have hN'2 : N' < N := by have := b.2; omega
    apply hW' N' ⟨hN'1, hN'2⟩
    intro x
    let r : ℤ := (x - (a.1 : ℤ)) % (N : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hNpos)
    have hrN : r < (N : ℤ) := Int.emod_lt_of_pos _ hNpos
    let i : Fin U.1 := ⟨r.toNat, by omega⟩
    have hi : (i.1 : ℤ) = r := Int.toNat_of_nonneg hr0
    have ha_i : U.2 i = W ((a.1 : ℤ) + (i.1 : ℤ)) := (Finset.mem_filter.mp ha).2 i
    have hb_i : U.2 i = W ((b.1 : ℤ) + (i.1 : ℤ)) := (Finset.mem_filter.mp hb).2 i
    have hmod_a : ((a.1 : ℤ) + (i.1 : ℤ)) % (N : ℤ) = x % (N : ℤ) := by
      rw [hi]
      show ((a.1 : ℤ) + (x - (a.1 : ℤ)) % (N : ℤ)) % (N : ℤ) = x % (N : ℤ)
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring
    have hmod_b : ((b.1 : ℤ) + (i.1 : ℤ)) % (N : ℤ) = (x + (N' : ℤ)) % (N : ℤ) := by
      rw [hi]
      show ((b.1 : ℤ) + (x - (a.1 : ℤ)) % (N : ℤ)) % (N : ℤ) = (x + (N' : ℤ)) % (N : ℤ)
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1
      have hcast : (N' : ℤ) = (b.1 : ℤ) - (a.1 : ℤ) := by
        dsimp only [N']
        exact Nat.cast_sub (le_of_lt hab)
      linarith
    have h1 := periodic_mod_eq W N hW _ _ hmod_b
    have h2 := periodic_mod_eq W N hW _ _ hmod_a
    rw [← h1, ← hb_i, ha_i, h2]
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  have hval : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact haux a b ha hb hlt
  · exact haux b a hb ha hgt

private lemma mem_occ_snoc_iff (W : ℤ → Fin 2) (N : ℕ) (U : Σ k, Fin k → Fin 2)
    (c : Fin 2) (s : Fin N) :
    s ∈ occ W N ⟨U.1 + 1, Fin.snoc U.2 c⟩ ↔
      s ∈ occ W N U ∧ W ((s.1 : ℤ) + (U.1 : ℤ)) = c := by
  simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi := h i.castSucc
      simpa [Fin.snoc_castSucc] using hi
    · have hl := h (Fin.last U.1)
      simpa [Fin.snoc_last] using hl.symm
  · rintro ⟨hU, hc⟩ j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [Fin.snoc_last] using hc.symm
    · simpa [Fin.snoc_castSucc] using hU i

private lemma occ_snoc_card_add (W : ℤ → Fin 2) (N : ℕ) (U : Σ k, Fin k → Fin 2) :
    (occ W N ⟨U.1 + 1, Fin.snoc U.2 0⟩).card + (occ W N ⟨U.1 + 1, Fin.snoc U.2 1⟩).card =
      (occ W N U).card := by
  have hunion : occ W N ⟨U.1 + 1, Fin.snoc U.2 0⟩ ∪ occ W N ⟨U.1 + 1, Fin.snoc U.2 1⟩ =
      occ W N U := by
    ext s
    simp only [Finset.mem_union, mem_occ_snoc_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases fin2_eq_zero_or_one (W ((s.1 : ℤ) + (U.1 : ℤ))) with h0 | h1
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h1⟩
  have hdisj : Disjoint (occ W N ⟨U.1 + 1, Fin.snoc U.2 0⟩) (occ W N ⟨U.1 + 1, Fin.snoc U.2 1⟩) := by
    rw [Finset.disjoint_left]
    intro s hs0 hs1
    rw [mem_occ_snoc_iff] at hs0 hs1
    have h01 : (0 : Fin 2) = 1 := hs0.2.symm.trans hs1.2
    exact absurd h01 (by decide)
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private def rot {N : ℕ} (hN : 0 < N) (s : Fin N) : Fin N :=
  ⟨(s.1 + 1) % N, Nat.mod_lt _ hN⟩

private lemma rot_bijective {N : ℕ} (hN : 0 < N) : Function.Bijective (rot hN) := by
  rw [← Finite.injective_iff_bijective]
  intro a b hab
  have hv : (a.1 + 1) % N = (b.1 + 1) % N := congrArg Fin.val hab
  have ha := a.2
  have hb := b.2
  by_cases ha1 : a.1 + 1 < N <;> by_cases hb1 : b.1 + 1 < N
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hv
    exact Fin.ext (by omega)
  · have hbN : b.1 + 1 = N := by omega
    rw [Nat.mod_eq_of_lt ha1, hbN, Nat.mod_self] at hv
    omega
  · have haN : a.1 + 1 = N := by omega
    rw [haN, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hv
    omega
  · exact Fin.ext (by omega)

private lemma rot_val_mod {N : ℕ} (hN : 0 < N) (s : Fin N) :
    (((rot hN s).1 : ℤ)) % (N : ℤ) = ((s.1 : ℤ) + 1) % (N : ℤ) := by
  show ((((s.1 + 1) % N : ℕ) : ℤ)) % (N : ℤ) = ((s.1 : ℤ) + 1) % (N : ℤ)
  have hs := s.2
  by_cases hlt : s.1 + 1 < N
  · rw [Nat.mod_eq_of_lt hlt]
    push_cast; rfl
  · have heq : s.1 + 1 = N := by omega
    rw [heq, Nat.mod_self]
    have hcast : (s.1 : ℤ) + 1 = (N : ℤ) := by exact_mod_cast heq
    rw [hcast, Int.emod_self]
    simp

private lemma mem_occ_cons_iff (W : ℤ → Fin 2) (N : ℕ) (hN : 0 < N)
    (hW : Function.Periodic W N) (U : Σ k, Fin k → Fin 2) (c : Fin 2) (s : Fin N) :
    s ∈ occ W N ⟨U.1 + 1, Fin.cons c U.2⟩ ↔
      rot hN s ∈ occ W N U ∧ W (s.1 : ℤ) = c := by
  simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and]
  have hshift : ∀ i : Fin U.1,
      W ((s.1 : ℤ) + ((i.1 + 1 : ℕ) : ℤ)) = W (((rot hN s).1 : ℤ) + (i.1 : ℤ)) := by
    intro i
    apply periodic_mod_eq W N hW
    rw [Int.add_emod, Int.add_emod ((rot hN s).1 : ℤ), rot_val_mod hN s]
    rw [← Int.add_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi := h i.succ
      simp only [Fin.cons_succ, Fin.val_succ] at hi
      rw [← hshift i]
      exact hi
    · have h0 := h 0
      simpa [Fin.cons_zero] using h0.symm
  · rintro ⟨hU, hc⟩ j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [Fin.cons_zero] using hc.symm
    · simp only [Fin.cons_succ, Fin.val_succ]
      rw [hshift i]
      exact hU i

private lemma occ_cons_card_add (W : ℤ → Fin 2) (N : ℕ) (hN : 0 < N)
    (hW : Function.Periodic W N) (U : Σ k, Fin k → Fin 2) :
    (occ W N ⟨U.1 + 1, Fin.cons 0 U.2⟩).card + (occ W N ⟨U.1 + 1, Fin.cons 1 U.2⟩).card =
      (occ W N U).card := by
  have hdisj : Disjoint (occ W N ⟨U.1 + 1, Fin.cons 0 U.2⟩) (occ W N ⟨U.1 + 1, Fin.cons 1 U.2⟩) := by
    rw [Finset.disjoint_left]
    intro s hs0 hs1
    rw [mem_occ_cons_iff W N hN hW] at hs0 hs1
    have h01 : (0 : Fin 2) = 1 := hs0.2.symm.trans hs1.2
    exact absurd h01 (by decide)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hbij := rot_bijective hN
  have himg : (occ W N ⟨U.1 + 1, Fin.cons 0 U.2⟩ ∪ occ W N ⟨U.1 + 1, Fin.cons 1 U.2⟩).image (rot hN) =
      occ W N U := by
    ext x
    simp only [Finset.mem_image, Finset.mem_union, mem_occ_cons_iff W N hN hW]
    constructor
    · rintro ⟨s, ⟨h, _⟩ | ⟨h, _⟩, rfl⟩ <;> exact h
    · intro hx
      obtain ⟨s, rfl⟩ := hbij.2 x
      rcases fin2_eq_zero_or_one (W (s.1 : ℤ)) with h0 | h1
      · exact ⟨s, Or.inl ⟨hx, h0⟩, rfl⟩
      · exact ⟨s, Or.inr ⟨hx, h1⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hbij.1]

private lemma right_special_cons_of_not_appears (W : ℤ → Fin 2) (N : ℕ) (hN : 0 < N)
    (hW : Function.Periodic W N) (U : Σ k, Fin k → Fin 2) (c₁ c₂ : Fin 2) (hcne : c₁ ≠ c₂)
    (hno : ¬ appears W ⟨U.1 + 1, Fin.cons c₂ U.2⟩)
    (hr0 : appears W ⟨U.1 + 1, Fin.snoc U.2 0⟩)
    (hr1 : appears W ⟨U.1 + 1, Fin.snoc U.2 1⟩) :
    appears W ⟨U.1 + 2, Fin.snoc (Fin.cons c₁ U.2) 0⟩ ∧
    appears W ⟨U.1 + 2, Fin.snoc (Fin.cons c₁ U.2) 1⟩ := by
  have hstep : ∀ d : Fin 2, appears W ⟨U.1 + 1, Fin.snoc U.2 d⟩ →
      appears W ⟨U.1 + 2, Fin.snoc (Fin.cons c₁ U.2) d⟩ := by
    intro d hd
    rw [appears_iff_occ_nonempty W N hN hW] at hd ⊢
    obtain ⟨s, hs⟩ := hd
    rw [mem_occ_snoc_iff] at hs
    obtain ⟨t, rfl⟩ := (rot_bijective hN).2 s
    refine ⟨t, ?_⟩
    rw [mem_occ_snoc_iff W N ⟨U.1 + 1, Fin.cons c₁ U.2⟩ d t, mem_occ_cons_iff W N hN hW]
    have hWt : W (t.1 : ℤ) = c₁ := by
      by_contra hne
      have hWt2 : W (t.1 : ℤ) = c₂ := by
        rcases fin2_eq_zero_or_one (W (t.1 : ℤ)) with hw | hw <;>
        rcases fin2_eq_zero_or_one c₁ with h1 | h1 <;>
        rcases fin2_eq_zero_or_one c₂ with h2 | h2 <;> simp_all
      apply hno
      rw [appears_iff_occ_nonempty W N hN hW]
      exact ⟨t, (mem_occ_cons_iff W N hN hW U c₂ t).mpr ⟨hs.1, hWt2⟩⟩
    refine ⟨⟨hs.1, hWt⟩, ?_⟩
    rw [← hs.2]
    apply periodic_mod_eq W N hW
    rw [Int.add_emod, Int.add_emod ((rot hN t).1 : ℤ), rot_val_mod hN t]
    rw [← Int.add_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  exact ⟨hstep 0 hr0, hstep 1 hr1⟩

private lemma extend_right (W : ℤ → Fin 2) (N : ℕ) (hN : 0 < N)
    (hW : Function.Periodic W N) (hW' : ∀ N', 0 < N' ∧ N' < N → ¬ Function.Periodic W N') :
    ∀ (d : ℕ) (U : Σ k, Fin k → Fin 2), N - U.1 ≤ d → 2 ≤ (occ W N U).card →
      ∃ U' : Σ k, Fin k → Fin 2, U.1 ≤ U'.1 ∧ (occ W N U').card = (occ W N U).card ∧
        appears W ⟨U'.1 + 1, Fin.snoc U'.2 0⟩ ∧ appears W ⟨U'.1 + 1, Fin.snoc U'.2 1⟩ := by
  intro d
  induction d with
  | zero =>
    intro U hd hcard
    have hlen : N ≤ U.1 := by omega
    have hle1 := occ_card_le_one_of_len_ge W N hN hW hW' U hlen
    omega
  | succ d ih =>
    intro U hd hcard
    have hltN : U.1 < N := by
      by_contra hge
      have hle1 := occ_card_le_one_of_len_ge W N hN hW hW' U (by omega)
      omega
    by_cases h0 : appears W ⟨U.1 + 1, Fin.snoc U.2 0⟩
    · by_cases h1 : appears W ⟨U.1 + 1, Fin.snoc U.2 1⟩
      · exact ⟨U, le_rfl, rfl, h0, h1⟩
      · have hemp : (occ W N ⟨U.1 + 1, Fin.snoc U.2 1⟩).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro s hs
          exact h1 ((appears_iff_occ_nonempty W N hN hW _).mpr ⟨s, hs⟩)
        have hsum := occ_snoc_card_add W N U
        have hc0 : (occ W N ⟨U.1 + 1, Fin.snoc U.2 0⟩).card = (occ W N U).card := by omega
        obtain ⟨U', hlen', hc', hr0, hr1⟩ :=
          ih ⟨U.1 + 1, Fin.snoc U.2 0⟩ (by simp; omega) (by omega)
        exact ⟨U', by simp at hlen'; omega, hc'.trans hc0, hr0, hr1⟩
    · have hemp : (occ W N ⟨U.1 + 1, Fin.snoc U.2 0⟩).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs
        exact h0 ((appears_iff_occ_nonempty W N hN hW _).mpr ⟨s, hs⟩)
      have hsum := occ_snoc_card_add W N U
      have hc1 : (occ W N ⟨U.1 + 1, Fin.snoc U.2 1⟩).card = (occ W N U).card := by omega
      obtain ⟨U', hlen', hc', hr0, hr1⟩ :=
        ih ⟨U.1 + 1, Fin.snoc U.2 1⟩ (by simp; omega) (by omega)
      exact ⟨U', by simp at hlen'; omega, hc'.trans hc1, hr0, hr1⟩

private lemma extend_left (W : ℤ → Fin 2) (N : ℕ) (hN : 0 < N)
    (hW : Function.Periodic W N) (hW' : ∀ N', 0 < N' ∧ N' < N → ¬ Function.Periodic W N') :
    ∀ (d : ℕ) (U : Σ k, Fin k → Fin 2), N - U.1 ≤ d → 2 ≤ (occ W N U).card →
      appears W ⟨U.1 + 1, Fin.snoc U.2 0⟩ → appears W ⟨U.1 + 1, Fin.snoc U.2 1⟩ →
      ∃ V : Σ k, Fin k → Fin 2, U.1 ≤ V.1 ∧ (occ W N V).card = (occ W N U).card ∧
        ubiquitous W V := by
  intro d
  induction d with
  | zero =>
    intro U hd hcard _ _
    have hlen : N ≤ U.1 := by omega
    have hle1 := occ_card_le_one_of_len_ge W N hN hW hW' U hlen
    omega
  | succ d ih =>
    intro U hd hcard hr0 hr1
    have hltN : U.1 < N := by
      by_contra hge
      have hle1 := occ_card_le_one_of_len_ge W N hN hW hW' U (by omega)
      omega
    by_cases h0 : appears W ⟨U.1 + 1, Fin.cons 0 U.2⟩
    · by_cases h1 : appears W ⟨U.1 + 1, Fin.cons 1 U.2⟩
      · exact ⟨U, le_rfl, rfl, hr0, hr1, h0, h1⟩
      · have hemp : (occ W N ⟨U.1 + 1, Fin.cons 1 U.2⟩).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro s hs
          exact h1 ((appears_iff_occ_nonempty W N hN hW _).mpr ⟨s, hs⟩)
        have hsum := occ_cons_card_add W N hN hW U
        have hc0 : (occ W N ⟨U.1 + 1, Fin.cons 0 U.2⟩).card = (occ W N U).card := by omega
        have ⟨hr0', hr1'⟩ :=
          right_special_cons_of_not_appears W N hN hW U 0 1 (by decide) h1 hr0 hr1
        obtain ⟨V, hlen', hc', hub⟩ :=
          ih ⟨U.1 + 1, Fin.cons 0 U.2⟩ (by simp; omega) (by omega) hr0' hr1'
        exact ⟨V, by simp at hlen'; omega, hc'.trans hc0, hub⟩
    · have hemp : (occ W N ⟨U.1 + 1, Fin.cons 0 U.2⟩).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs
        exact h0 ((appears_iff_occ_nonempty W N hN hW _).mpr ⟨s, hs⟩)
      have hsum := occ_cons_card_add W N hN hW U
      have hc1 : (occ W N ⟨U.1 + 1, Fin.cons 1 U.2⟩).card = (occ W N U).card := by omega
      have ⟨hr0', hr1'⟩ :=
        right_special_cons_of_not_appears W N hN hW U 1 0 (by decide) h0 hr0 hr1
      obtain ⟨V, hlen', hc', hub⟩ :=
        ih ⟨U.1 + 1, Fin.cons 1 U.2⟩ (by simp; omega) (by omega) hr0' hr1'
      exact ⟨V, by simp at hlen'; omega, hc'.trans hc1, hub⟩

private lemma find_ubiquitous (W : ℤ → Fin 2) (N : ℕ) (hN : 0 < N)
    (hW : Function.Periodic W N) (hW' : ∀ N', 0 < N' ∧ N' < N → ¬ Function.Periodic W N')
    (U : Σ k, Fin k → Fin 2) (hcard : 2 ≤ (occ W N U).card) :
    ∃ V : Σ k, Fin k → Fin 2, U.1 ≤ V.1 ∧ (occ W N V).card = (occ W N U).card ∧
      ubiquitous W V := by
  obtain ⟨U', hlen1, hc1, hr0, hr1⟩ :=
    extend_right W N hN hW hW' (N - U.1) U le_rfl hcard
  obtain ⟨V, hlen2, hc2, hub⟩ :=
    extend_left W N hN hW hW' (N - U'.1) U' le_rfl (by omega) hr0 hr1
  exact ⟨V, le_trans hlen1 hlen2, hc2.trans hc1, hub⟩

private lemma build_ubiq_chain (W : ℤ → Fin 2) (N : ℕ) (hN : 0 < N)
    (hW : Function.Periodic W N) (hW' : ∀ N', 0 < N' ∧ N' < N → ¬ Function.Periodic W N') :
    ∀ (m : ℕ) (U : Σ k, Fin k → Fin 2), 1 ≤ U.1 → 2 ^ m < (occ W N U).card →
      ∃ f : Fin (m + 1) → (Σ k, Fin k → Fin 2),
        (∀ i, U.1 ≤ (f i).1) ∧
        (∀ i j, i < j → (f i).1 < (f j).1) ∧
        (∀ i, ubiquitous W (f i)) := by
  intro m
  induction m with
  | zero =>
    intro U hU hcard
    have hc2 : 2 ≤ (occ W N U).card := by simp at hcard; omega
    obtain ⟨V, hlen, _, hub⟩ := find_ubiquitous W N hN hW hW' U hc2
    refine ⟨fun _ => V, fun _ => hlen, fun i j hij => ?_, fun _ => hub⟩
    omega
  | succ m ih =>
    intro U hU hcard
    have hc2 : 2 ≤ (occ W N U).card := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ] at hcard
      omega
    obtain ⟨V, hlenV, hcV, hubV⟩ := find_ubiquitous W N hN hW hW' U hc2
    have hsum := occ_snoc_card_add W N V
    have hsplit : 2 ^ m < (occ W N ⟨V.1 + 1, Fin.snoc V.2 0⟩).card ∨
        2 ^ m < (occ W N ⟨V.1 + 1, Fin.snoc V.2 1⟩).card := by
      rw [pow_succ] at hcard
      omega
    obtain ⟨U', hU'len, hU'card⟩ :
        ∃ U' : Σ k, Fin k → Fin 2, U'.1 = V.1 + 1 ∧ 2 ^ m < (occ W N U').card := by
      rcases hsplit with h0 | h1
      · exact ⟨⟨V.1 + 1, Fin.snoc V.2 0⟩, rfl, h0⟩
      · exact ⟨⟨V.1 + 1, Fin.snoc V.2 1⟩, rfl, h1⟩
    obtain ⟨f, hflen, hfmono, hfub⟩ := ih U' (by omega) hU'card
    refine ⟨Fin.cons V f, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [Fin.cons_zero] using hlenV
      · simp only [Fin.cons_succ]
        have := hflen j
        omega
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (lt_irrefl _)
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          have := hflen j'
          omega
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (Fin.not_lt_zero _)
        · intro hij
          simp only [Fin.cons_succ]
          exact hfmono i' j' (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [Fin.cons_zero] using hubV
      · simpa [Fin.cons_succ] using hfub j

/--
Let $n$ be a positive integer and let $W=\ldots x_{-1} x_{0} x_{1} x_{2} \ldots$ be an infinite periodic word consisting of the letters $a$ and $b$. Suppose that the minimal period $N$ of $W$ is greater than $2^{n}$. A finite nonempty word $U$ is said to appear in $W$ if there exist indices $k \leq \ell$ such that $U=x_{k} x_{k+1} \ldots x_{\ell}$. A finite word $U$ is called ubiquitous if the four words $U a, U b, a U$, and $b U$ all appear in $W$. Prove that there are at least $n$ ubiquitous finite nonempty words.
-/
theorem imosl_2011_c6 (W : ℤ → Fin 2) (n : ℕ+) (N : ℕ) (hN : 2 ^ n.1 < N)
    (hW : Function.Periodic W N) (hW' : ∀ N', 0 < N' ∧ N' < N → ¬ Function.Periodic W N') :
    ∃ (x : Fin n ↪ (Σ k, Fin k → Fin 2)), (∀ i, (x i).1 ≠ 0) ∧ (∀ i, ubiquitous W (x i)) := by
  have hNpos : 0 < N := by
    have : 0 < 2 ^ n.1 := Nat.pos_of_ne_zero (by positivity)
    omega
  let emptyW : Σ k, Fin k → Fin 2 := ⟨0, Fin.elim0⟩
  have hempty : (occ W N emptyW).card = N := by
    have h1 : occ W N emptyW = Finset.univ := by
      ext s
      simp [occ, emptyW]
    rw [h1, Finset.card_univ, Fintype.card_fin]
  have hsum0 := occ_snoc_card_add W N emptyW
  rw [hempty] at hsum0
  change (occ W N ⟨1, Fin.snoc emptyW.2 0⟩).card + (occ W N ⟨1, Fin.snoc emptyW.2 1⟩).card = N at hsum0
  let m : ℕ := n.1 - 1
  have hm : m + 1 = n.1 := by have hn : 0 < n.1 := n.2; omega
  have hsplit : 2 ^ m < (occ W N ⟨1, Fin.snoc emptyW.2 0⟩).card ∨
      2 ^ m < (occ W N ⟨1, Fin.snoc emptyW.2 1⟩).card := by
    have hpow : 2 ^ n.1 = 2 ^ m * 2 := by rw [← hm, pow_succ]
    omega
  obtain ⟨U0, hU0len, hU0card⟩ :
      ∃ U0 : Σ k, Fin k → Fin 2, U0.1 = 1 ∧ 2 ^ m < (occ W N U0).card := by
    rcases hsplit with h0 | h1
    · exact ⟨⟨1, Fin.snoc emptyW.2 0⟩, rfl, h0⟩
    · exact ⟨⟨1, Fin.snoc emptyW.2 1⟩, rfl, h1⟩
  obtain ⟨f, hflen, hfmono, hfub⟩ := build_ubiq_chain W N hNpos hW hW' m U0 (by omega) hU0card
  let g : Fin n → (Σ k, Fin k → Fin 2) := fun i => f (Fin.cast hm.symm i)
  have hg_inj : Function.Injective g := by
    intro i j heq
    by_contra hne
    have hval : (g i).1 = (g j).1 := congrArg Sigma.fst heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hfmono (Fin.cast hm.symm i) (Fin.cast hm.symm j) hlt
      exact absurd hval (ne_of_lt this)
    · have := hfmono (Fin.cast hm.symm j) (Fin.cast hm.symm i) hgt
      exact absurd hval.symm (ne_of_lt this)
  refine ⟨⟨g, hg_inj⟩, fun i => ?_, fun i => hfub (Fin.cast hm.symm i)⟩
  have := hflen (Fin.cast hm.symm i)
  change (f (Fin.cast hm.symm i)).1 ≠ 0
  omega
