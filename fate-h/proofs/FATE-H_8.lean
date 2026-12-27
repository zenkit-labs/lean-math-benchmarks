import Mathlib

/-- Show that if a Sylow $2$-subgroup of $G$ is nontrivial and cyclic, then $G$ has a subgroup $H$
with $[G:H] =2$. -/
theorem exists_index_two_of_sylow_two_isCyclic {G : Type} [Group G] [Finite G] (P : Sylow 2 G)
    (h1 : P.toSubgroup ≠ ⊥) [IsCyclic P] : ∃ H : Subgroup G, H.index = 2 := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcardP : Nat.card P = 2 ^ Nat.factorization (Nat.card G) 2 := P.card_eq_multiplicity
  have hP_ne_one : Nat.card P ≠ 1 := by
    intro hcard1
    apply h1
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hcard1' : Fintype.card P = 1 := by simpa [Nat.card_eq_fintype_card] using hcard1
    haveI : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp hcard1'.le
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : P) 1)
  have hk_ne_zero : Nat.factorization (Nat.card G) 2 ≠ 0 := by
    intro hk0
    rw [hk0, pow_zero] at hcardP
    exact hP_ne_one hcardP
  have hd_even : 2 ∣ Nat.card P := by
    rw [hcardP]
    exact dvd_pow_self 2 hk_ne_zero
  have hlag : Nat.card P * P.toSubgroup.index = Nat.card G := P.toSubgroup.card_mul_index
  have hm_odd : ¬ 2 ∣ P.toSubgroup.index := by
    rintro ⟨t, ht⟩
    have hdvd : 2 ^ (Nat.factorization (Nat.card G) 2 + 1) ∣ Nat.card G := by
      refine ⟨t, ?_⟩
      calc Nat.card G = Nat.card P * P.toSubgroup.index := hlag.symm
        _ = 2 ^ Nat.factorization (Nat.card G) 2 * (2 * t) := by rw [hcardP, ht]
        _ = 2 ^ (Nat.factorization (Nat.card G) 2 + 1) * t := by rw [pow_succ]; ring
    exact Nat.pow_succ_factorization_not_dvd (Nat.card_pos (α := G)).ne' Nat.prime_two hdvd
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := P)
  let g : G := x.1
  have hord_x : orderOf x = Nat.card P := orderOf_eq_card_of_forall_mem_zpowers hx
  have hord_g : orderOf g = Nat.card P := by
    rw [← hord_x]
    exact orderOf_injective P.toSubgroup.subtype Subtype.val_injective x
  let φ : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
  let σ : Equiv.Perm G := MulAction.toPermHom G G g
  have hσ_pow : ∀ n : ℕ, σ ^ n = MulAction.toPermHom G G (g ^ n) := fun n =>
    (map_pow (MulAction.toPermHom G G) g n).symm
  have hperm_inj : Function.Injective (MulAction.toPermHom G G) := by
    intro a b hab
    have h := congrArg (fun p : Equiv.Perm G => p 1) hab
    simpa [MulAction.toPermHom_apply] using h
  have hord_σ : orderOf σ = orderOf g :=
    orderOf_injective (MulAction.toPermHom G G) hperm_inj g
  have hg_ne_one : g ≠ 1 := by
    intro hg1
    rw [hg1, orderOf_one] at hord_g
    exact hP_ne_one hord_g.symm
  have hsupp : σ.support = Finset.univ := by
    ext y
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    change g * y ≠ y
    intro hy
    exact hg_ne_one (mul_left_eq_self.mp hy)
  have hsum : σ.cycleType.sum = Fintype.card G := by
    rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ]
  have hmem_ct : ∀ c ∈ σ.cycleType, c = orderOf g := by
    intro c hc
    rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hc
    obtain ⟨f, hf_val, rfl⟩ := hc
    have hf : f ∈ σ.cycleFactorsFinset := hf_val
    have hf_cyc : f.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hf).1
    obtain ⟨y, hy⟩ := hf_cyc.nonempty_support
    have hf_eq : f = σ.cycleOf y :=
      (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ f hf y).mpr hy
    dsimp only [Function.comp_apply]
    rw [← hf_cyc.orderOf]
    refine Nat.dvd_antisymm ?_ ?_
    · rw [hf_eq, ← hord_σ]
      exact Equiv.Perm.orderOf_cycleOf_dvd_orderOf σ y
    · rw [orderOf_dvd_iff_pow_eq_one]
      have hfix : (σ ^ orderOf f) y = y := by
        rw [← Equiv.Perm.cycleOf_pow_apply_self σ y, ← hf_eq, pow_orderOf_eq_one]
        rfl
      rw [hσ_pow] at hfix
      change g ^ orderOf f * y = y at hfix
      exact mul_left_eq_self.mp hfix
  have hcard_ct : Multiset.card σ.cycleType = P.toSubgroup.index := by
    have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) (orderOf g) :=
      Multiset.eq_replicate.mpr ⟨rfl, hmem_ct⟩
    have hsum2 : σ.cycleType.sum = Multiset.card σ.cycleType * orderOf g := by
      conv_lhs => rw [hrep]
      rw [Multiset.sum_replicate, smul_eq_mul]
    have heq : Multiset.card σ.cycleType * Nat.card P = P.toSubgroup.index * Nat.card P := by
      rw [← hord_g, ← hsum2, hsum, ← Nat.card_eq_fintype_card, ← hlag, mul_comm, hord_g]
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P)) heq
  have hφg : φ g = -1 := by
    change Equiv.Perm.sign σ = -1
    rw [Equiv.Perm.sign_of_cycleType, hsum, hcard_ct, ← Nat.card_eq_fintype_card, ← hlag]
    have hodd : Odd (Nat.card P * P.toSubgroup.index + P.toSubgroup.index) := by
      have heven : Even (Nat.card P * P.toSubgroup.index) :=
        (even_iff_two_dvd.mpr hd_even).mul_right _
      have hidx_odd : Odd P.toSubgroup.index := by
        rw [Nat.odd_iff]
        have hne : P.toSubgroup.index % 2 ≠ 0 := fun h0 => hm_odd (Nat.dvd_of_mod_eq_zero h0)
        omega
      exact heven.add_odd hidx_odd
    exact Odd.neg_one_pow hodd
  refine ⟨φ.ker, ?_⟩
  rw [Subgroup.index_ker]
  have hsurj : Function.Surjective φ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact ⟨g, hφg⟩
  rw [MonoidHom.range_eq_top.mpr hsurj]
  have heq : Nat.card (⊤ : Subgroup ℤˣ) = Nat.card ℤˣ :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [heq, Nat.card_eq_fintype_card]
  decide
