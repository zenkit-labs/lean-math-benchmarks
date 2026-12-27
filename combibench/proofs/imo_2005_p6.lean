import Mathlib

/--
In a mathematical competition, in which 6 problems were posed to the participants, every two of these problems were solved by more than 2/5 of the contestants. Moreover, no contestant solved all the 6 problems. Show that there are at least 2 contestants who solved exactly 5 problems each.
-/
theorem imo_2005_p6 {participants : Type} [Fintype participants] [DecidableEq participants]
    (solved : Fin 6 → Finset participants)
    (h : ∀ i j, i ≠ j → (solved i ∩ solved j).card > (2 * Fintype.card participants : ℝ) / 5)
    (h' : ∀ i : participants, ∃ p : Fin 6, i ∉ solved p) :
    ∃ s : Finset participants, s.card ≥ 2 ∧
    (∀ i ∈ s, ∃ p : Finset (Fin 6), p.card = 5 ∧ ∀ j, j ∈ p ↔ i ∈ solved j) := by
  let probSet : participants → Finset (Fin 6) :=
    fun u => Finset.univ.filter (fun j : Fin 6 => u ∈ solved j)
  let d : participants → ℕ := fun u => (probSet u).card
  let s : Finset participants := Finset.univ.filter (fun u => d u = 5)
  refine ⟨s, ?_, ?_⟩
  · -- Prove s.card ≥ 2 by contradiction
    by_contra hs_lt
    push_neg at hs_lt
    let N : ℕ := Fintype.card participants
    let m : ℕ := (2 * N) / 5 + 1
    -- Lower bound on each pairwise intersection
    have hpair_ge : ∀ i j : Fin 6, i ≠ j → m ≤ (solved i ∩ solved j).card := by
      intro i j hij
      have hreal := h i j hij
      have h5 : (2 * N : ℝ) < 5 * ((solved i ∩ solved j).card : ℝ) := by linarith
      have h5nat : 2 * N < 5 * (solved i ∩ solved j).card := by exact_mod_cast h5
      omega
    -- Every contestant solved at most 5 problems
    have hd_le : ∀ u : participants, d u ≤ 5 := by
      intro u
      obtain ⟨p, hp⟩ := h' u
      have hsub : probSet u ⊆ Finset.univ.erase p := by
        intro j hj
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ j⟩
        intro hjp
        subst hjp
        rw [Finset.mem_filter] at hj
        exact hp hj.2
      have hcard := Finset.card_le_card hsub
      simpa [d] using hcard
    -- Double counting identity for fixed problem i
    have hrow : ∀ i : Fin 6,
        ∑ j ∈ Finset.univ.erase i, (solved i ∩ solved j).card =
        ∑ u ∈ solved i, (d u - 1) := by
      intro i
      calc ∑ j ∈ Finset.univ.erase i, (solved i ∩ solved j).card
          = ∑ j ∈ Finset.univ.erase i, ∑ u ∈ solved i, (if u ∈ solved j then 1 else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
        _ = ∑ u ∈ solved i, ∑ j ∈ Finset.univ.erase i, (if u ∈ solved j then 1 else 0) := by
              rw [Finset.sum_comm]
        _ = ∑ u ∈ solved i, (d u - 1) := by
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              have heq : (Finset.univ.erase i).filter (fun j => u ∈ solved j) = (probSet u).erase i := by
                ext j
                simp [probSet, Finset.mem_erase, Finset.mem_filter, and_comm]
              rw [heq, Finset.card_erase_of_mem]
              simp [probSet, hu]
    -- Global double counting identity
    have htotal :
        ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, (solved i ∩ solved j).card =
        ∑ u : participants, d u * (d u - 1) := by
      calc ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, (solved i ∩ solved j).card
          = ∑ i : Fin 6, ∑ u ∈ solved i, (d u - 1) := by
              refine Finset.sum_congr rfl fun i _ => hrow i
        _ = ∑ i : Fin 6, ∑ u : participants, (if u ∈ solved i then d u - 1 else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ u : participants, ∑ i : Fin 6, (if u ∈ solved i then d u - 1 else 0) := by
              rw [Finset.sum_comm]
        _ = ∑ u : participants, d u * (d u - 1) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    -- Lower bound on total sum
    have htotal_ge : 30 * m ≤ ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, (solved i ∩ solved j).card := by
      have h1 : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, m ≤
          ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, (solved i ∩ solved j).card := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        exact hpair_ge i j (Finset.ne_of_mem_erase hj).symm
      have h2 : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, m = 30 * m := by
        simp [Finset.sum_const, Finset.card_erase_of_mem]
        ring
      omega
    -- Case split on s.card = 0 vs s.card = 1
    have hs_cases : s.card = 0 ∨ s.card = 1 := by omega
    rcases hs_cases with hs0 | hs1
    · -- Case s.card = 0: every u has d u ≤ 4
      have htotal_le : ∑ u : participants, d u * (d u - 1) ≤ 12 * N := by
        have h1 : ∑ u : participants, d u * (d u - 1) ≤ ∑ _u : participants, 12 := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hdu5 : d u ≠ 5 := by
            intro h5
            have hmem : u ∈ s := by simp [s, h5]
            have hpos : 0 < s.card := Finset.card_pos.mpr ⟨u, hmem⟩
            omega
          have hdu4 : d u ≤ 4 := by have := hd_le u; omega
          interval_cases d u <;> norm_num
        simp at h1
        omega
      omega
    · -- Case s.card = 1: unique u0 with d u0 = 5
      obtain ⟨u0, hu0_eq⟩ := Finset.card_eq_one.mp hs1
      have hu0_mem : u0 ∈ s := by rw [hu0_eq]; simp
      have hdu0 : d u0 = 5 := (Finset.mem_filter.mp hu0_mem).2
      have hdu_ne : ∀ u : participants, u ≠ u0 → d u ≤ 4 := by
        intro u hu
        have hnotmem : u ∉ s := by rw [hu0_eq]; simp [hu]
        have hne5 : d u ≠ 5 := by
          intro h5; exact hnotmem (by simp [s, h5])
        have := hd_le u
        omega
      -- Every u ≠ u0 actually has d u = 4
      have hall4 : ∀ u : participants, u ≠ u0 → d u = 4 := by
        intro u hu
        by_contra hne4
        have hle3 : d u ≤ 3 := by have := hdu_ne u hu; omega
        have hsum_le : ∑ v : participants, d v * (d v - 1) ≤ 12 * N + 2 := by
          have hsplit : ∑ v : participants, d v * (d v - 1) =
              d u0 * (d u0 - 1) + d u * (d u - 1) +
              ∑ v ∈ (Finset.univ.erase u0).erase u, d v * (d v - 1) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
            have hu_in : u ∈ Finset.univ.erase u0 := Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
            rw [← Finset.add_sum_erase _ _ hu_in]
            ring
          have hrest : ∑ v ∈ (Finset.univ.erase u0).erase u, d v * (d v - 1) ≤
              ∑ _v ∈ (Finset.univ.erase u0).erase u, 12 := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hv0 : v ≠ u0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
            have hv4 : d v ≤ 4 := hdu_ne v hv0
            interval_cases d v <;> norm_num
          have hcard_rest : ((Finset.univ.erase u0).erase u).card = N - 2 := by
            have hu_in : u ∈ Finset.univ.erase u0 := Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
            rw [Finset.card_erase_of_mem hu_in, Finset.card_erase_of_mem (Finset.mem_univ u0)]
            simp [N]
            omega
          have hN_ge2 : 2 ≤ N := by
            have hcard : ({u0, u} : Finset participants).card ≤ Fintype.card participants :=
              Finset.card_le_univ _
            rw [Finset.card_pair hu.symm] at hcard
            exact hcard
          have hdu_val : d u * (d u - 1) ≤ 6 := by interval_cases d u <;> norm_num
          rw [Finset.sum_const, smul_eq_mul, hcard_rest] at hrest
          rw [hsplit, hdu0]
          omega
        omega
      -- Compute exact total sum = 12 * N + 8
      have htotal_eq : ∑ u : participants, d u * (d u - 1) = 12 * N + 8 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
        have hrest : ∑ v ∈ Finset.univ.erase u0, d v * (d v - 1) =
            ∑ _v ∈ Finset.univ.erase u0, 12 := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [hall4 v (Finset.ne_of_mem_erase hv)]
        have hN_pos : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨u0⟩
        rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ u0)]
        simp only [Finset.card_univ, hdu0]
        change 5 * (5 - 1) + (N - 1) * 12 = 12 * N + 8
        omega
      -- Therefore 30 * m = 12 * N + 6
      have h30m : 30 * m = 12 * N + 6 := by omega
      -- Define excess e i j = (solved i ∩ solved j).card - m
      let e : Fin 6 → Fin 6 → ℕ := fun i j => (solved i ∩ solved j).card - m
      have he_symm : ∀ i j, e i j = e j i := by
        intro i j
        simp only [e, Finset.inter_comm]
      have he_sum : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, e i j = 2 := by
        have h1 : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, (e i j + m) =
            ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, (solved i ∩ solved j).card := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
          have hge := hpair_ge i j (Finset.ne_of_mem_erase hj).symm
          simp only [e]
          omega
        have h2 : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, (e i j + m) =
            (∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, e i j) + 30 * m := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          simp [Finset.sum_const, Finset.card_erase_of_mem]
          ring
        omega
      -- There exists (a, b) with a ≠ b and e a b ≥ 1
      have hexists_pos : ∃ a : Fin 6, ∃ b ∈ Finset.univ.erase a, 1 ≤ e a b := by
        by_contra hnone
        push_neg at hnone
        have hzero : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, e i j = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
          have := hnone i j hj
          omega
        omega
      obtain ⟨a, b, hb_erase, heab_ge⟩ := hexists_pos
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb_erase).symm
      -- Show e a b + e b a ≤ 2 and all other terms are 0
      have he_row_sum_eq : ∀ i : Fin 6,
          ∑ j ∈ Finset.univ.erase i, (solved i ∩ solved j).card =
          5 * m + ∑ j ∈ Finset.univ.erase i, e i j := by
        intro i
        have h1 : ∑ j ∈ Finset.univ.erase i, (solved i ∩ solved j).card =
            ∑ j ∈ Finset.univ.erase i, (e i j + m) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hge := hpair_ge i j (Finset.ne_of_mem_erase hj).symm
          simp only [e]
          omega
        rw [h1, Finset.sum_add_distrib]
        simp [Finset.sum_const, Finset.card_erase_of_mem]
        ring
      -- Compute row sums of e: row a = 1, row b = 1, every other row = 0
      let R : Fin 6 → ℕ := fun i => ∑ j ∈ Finset.univ.erase i, e i j
      have hRa_ge : 1 ≤ R a := by
        calc 1 ≤ e a b := heab_ge
          _ ≤ ∑ j ∈ Finset.univ.erase a, e a j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb_erase
      have hRb_ge : 1 ≤ R b := by
        have ha_erase : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
        calc 1 ≤ e a b := heab_ge
          _ = e b a := he_symm a b
          _ ≤ ∑ j ∈ Finset.univ.erase b, e b j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha_erase
      have hR_sum : ∑ i : Fin 6, R i = 2 := he_sum
      have hR_split : R a + R b + ∑ i ∈ (Finset.univ.erase a).erase b, R i = 2 := by
        have h1 : ∑ i : Fin 6, R i = R a + R b + ∑ i ∈ (Finset.univ.erase a).erase b, R i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          rw [← Finset.add_sum_erase _ _ hb_erase]
          ring
        omega
      have hRa : R a = 1 := by omega
      have hRb : R b = 1 := by omega
      have hR_other : ∀ y : Fin 6, y ≠ a → y ≠ b → R y = 0 := by
        intro y hya hyb
        have hy_mem : y ∈ (Finset.univ.erase a).erase b := by
          simp [Finset.mem_erase, hya, hyb]
        have hle : R y ≤ ∑ i ∈ (Finset.univ.erase a).erase b, R i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy_mem
        omega
      -- Let p0 be a problem not solved by u0
      obtain ⟨p0, hp0⟩ := h' u0
      -- For every i ≠ p0, u0 ∈ solved i
      have hu0_in : ∀ i : Fin 6, i ≠ p0 → u0 ∈ solved i := by
        intro i hi
        have hsub : probSet u0 ⊆ Finset.univ.erase p0 := by
          intro j hj
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ j⟩
          intro hjp; subst hjp
          exact hp0 (Finset.mem_filter.mp hj).2
        have hcard_eq : (probSet u0).card = (Finset.univ.erase p0).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p0)]
          simpa [d] using hdu0
        have heq : probSet u0 = Finset.univ.erase p0 :=
          Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
        have himem : i ∈ probSet u0 := by
          rw [heq]
          exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        exact (Finset.mem_filter.mp himem).2
      -- For every i ≠ p0, ∑_{j ≠ i} |S_i ∩ S_j| ≡ 1 (mod 3)
      have hmod3 : ∀ i : Fin 6, i ≠ p0 →
          (∑ j ∈ Finset.univ.erase i, (solved i ∩ solved j).card) % 3 = 1 := by
        intro i hi
        rw [hrow i]
        have hu0i : u0 ∈ solved i := hu0_in i hi
        rw [← Finset.add_sum_erase _ _ hu0i]
        have hrest : ∑ u ∈ (solved i).erase u0, (d u - 1) =
            ∑ _u ∈ (solved i).erase u0, 3 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [hall4 u (Finset.ne_of_mem_erase hu)]
        rw [hrest, Finset.sum_const, smul_eq_mul, hdu0]
        omega
      -- Pick x ∈ {a, b} \ {p0}
      have hx_mod : (5 * m + 1) % 3 = 1 := by
        by_cases hap : a = p0
        · have hbp : b ≠ p0 := by intro h; exact hab (hap.trans h.symm)
          have h1 := hmod3 b hbp
          rw [he_row_sum_eq b] at h1
          change (5 * m + R b) % 3 = 1 at h1
          rw [hRb] at h1
          exact h1
        · have h1 := hmod3 a hap
          rw [he_row_sum_eq a] at h1
          change (5 * m + R a) % 3 = 1 at h1
          rw [hRa] at h1
          exact h1
      -- Pick y ∉ {a, b, p0}
      have hy_exists : ∃ y : Fin 6, y ≠ a ∧ y ≠ b ∧ y ≠ p0 := by
        have hcard : ({a, b, p0} : Finset (Fin 6)).card ≤ 3 := by
          calc ({a, b, p0} : Finset (Fin 6)).card
              ≤ ({b, p0} : Finset (Fin 6)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({p0} : Finset (Fin 6)).card + 1 + 1 := by
                have := Finset.card_insert_le b ({p0} : Finset (Fin 6))
                omega
            _ = 3 := by simp
        have hne : (Finset.univ \ ({a, b, p0} : Finset (Fin 6))).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : (Finset.univ : Finset (Fin 6)) ⊆ {a, b, p0} := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have hle := Finset.card_le_card hsub
          simp at hle
          omega
        obtain ⟨y, hy⟩ := hne
        rw [Finset.mem_sdiff] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        exact ⟨y, hy.2.1, hy.2.2.1, hy.2.2.2⟩
      obtain ⟨y, hya, hyb, hyp⟩ := hy_exists
      have hy_mod : (5 * m) % 3 = 1 := by
        have h1 := hmod3 y hyp
        rw [he_row_sum_eq y] at h1
        change (5 * m + R y) % 3 = 1 at h1
        rw [hR_other y hya hyb] at h1
        simpa using h1
      omega
  · -- Prove every i ∈ s solved exactly 5 problems
    intro i hi
    refine ⟨probSet i, (Finset.mem_filter.mp hi).2, ?_⟩
    intro j
    simp [probSet]
