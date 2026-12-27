import Mathlib

private lemma f4_sylow_card (p : ℕ) (G : Type) (hp : p.Prime) [Finite G]
    [Group G] (h_card : Nat.card G = p * (p + 1)) (P : Sylow p G) : Nat.card P = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_not_dvd_add_one : ¬ p ∣ p + 1 := by
    intro hd
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hd)
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp P.isPGroup'
  have hmul : Nat.card P * P.index = p * (p + 1) := by
    rw [Subgroup.card_mul_index, h_card]
  have hndvd : ¬ p ∣ P.index := Sylow.not_dvd_index P
  have hdvd_prod : p ∣ Nat.card P * P.index := hmul ▸ dvd_mul_right p (p + 1)
  have hdvd_P : p ∣ p ^ k := hk ▸ (hp.dvd_mul.mp hdvd_prod).resolve_right hndvd
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    rw [hk0, pow_zero] at hdvd_P
    exact hp.not_dvd_one hdvd_P
  have hk_le1 : k ≤ 1 := by
    by_contra hgt
    have hk2 : 2 ≤ k := by omega
    have hsq : p * p ∣ p ^ k := by
      rw [← pow_two]
      exact pow_dvd_pow p hk2
    have hsq_G : p * p ∣ p * (p + 1) := by
      rw [← hmul, hk]
      exact dvd_mul_of_dvd_left hsq _
    exact hp_not_dvd_add_one ((Nat.mul_dvd_mul_iff_left hp.pos).mp hsq_G)
  have hk1 : k = 1 := by omega
  rw [hk, hk1, pow_one]

private lemma f4_card_sylow (p : ℕ) (h_odd : Odd p) (G : Type) (hp : p.Prime) [Finite G]
    [Group G] (h_card : Nat.card G = p * (p + 1))
    (h_sylow : ∀ (H : Sylow p G), ¬ H.Normal) : Nat.card (Sylow p G) = p + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_ge3 : 3 ≤ p := by
    rcases h_odd with ⟨k, rfl⟩
    have := hp.two_le
    omega
  let P0 : Sylow p G := default
  have hP0_card : Nat.card P0 = p := f4_sylow_card p G hp h_card P0
  have hP0_idx : P0.index = p + 1 := by
    have hmul : Nat.card P0 * P0.index = Nat.card G := Subgroup.card_mul_index (P0 : Subgroup G)
    rw [hP0_card, h_card] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  have hdvd : Nat.card (Sylow p G) ∣ p + 1 := hP0_idx ▸ Sylow.card_dvd_index P0
  have hmod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
  have hne1 : Nat.card (Sylow p G) ≠ 1 := by
    intro h1
    have hind1 : P0.normalizer.index = 1 := by
      rw [← Sylow.card_eq_index_normalizer P0, h1]
    have hntop : P0.normalizer = ⊤ := Subgroup.index_eq_one.mp hind1
    exact h_sylow P0 (Subgroup.normalizer_eq_top_iff.mp hntop)
  have hle : Nat.card (Sylow p G) ≤ p + 1 := Nat.le_of_dvd (by omega) hdvd
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
  set n := Nat.card (Sylow p G)
  have hdiv : n = p * (n / p) + 1 := by
    have h := Nat.div_add_mod n p
    rw [hmod] at h
    exact h.symm
  have hq_ge1 : 1 ≤ n / p := by
    rcases Nat.eq_zero_or_pos (n / p) with hq0 | hpos
    · rw [hq0, mul_zero, zero_add] at hdiv
      exact absurd hdiv hne1
    · exact hpos
  have hq_le1 : n / p ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ n / p := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hmul2 : p * 2 ≤ p * (n / p) := Nat.mul_le_mul_left p h2
    omega
  have hq1 : n / p = 1 := le_antisymm hq_le1 hq_ge1
  rw [hq1, mul_one] at hdiv
  exact hdiv

private lemma f4_eq_of_le_of_card_eq {G : Type} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  ext g
  constructor
  · exact fun hg => hle hg
  · intro hg
    let sH : Finset G := Finset.univ.filter (· ∈ H)
    let sK : Finset G := Finset.univ.filter (· ∈ K)
    have hsub : sH ⊆ sK := fun x hx => by
      simp only [sH, sK, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hle hx
    have hcardH : sH.card = Nat.card H := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcardK : sK.card = Nat.card K := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : sH = sK := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hgK : g ∈ sK := by simp [sK, hg]
    rw [← heq] at hgK
    simpa [sH] using hgK

private lemma f4_smul_iff (p : ℕ) (h_odd : Odd p) (G : Type) (hp : p.Prime) [Finite G]
    [Group G] (h_card : Nat.card G = p * (p + 1))
    (h_sylow : ∀ (H : Sylow p G), ¬ H.Normal) (g : G) (P : Sylow p G) :
    g • P = P ↔ g ∈ (P : Subgroup G) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnsyl : Nat.card (Sylow p G) = p + 1 := f4_card_sylow p h_odd G hp h_card h_sylow
  have hP_card : Nat.card P = p := f4_sylow_card p G hp h_card P
  have hcard_norm : Nat.card P.normalizer = p := by
    have hmul : Nat.card P.normalizer * P.normalizer.index = p * (p + 1) := by
      rw [Subgroup.card_mul_index, h_card]
    rw [← Sylow.card_eq_index_normalizer P, hnsyl] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos p) hmul
  have hnorm : (P : Subgroup G) = P.normalizer :=
    f4_eq_of_le_of_card_eq Subgroup.le_normalizer (by rw [hP_card, hcard_norm])
  rw [Sylow.smul_eq_iff_mem_normalizer, ← hnorm]

private lemma f4_disj (p : ℕ) (h_odd : Odd p) (G : Type) (hp : p.Prime) [Finite G]
    [Group G] (h_card : Nat.card G = p * (p + 1))
    {P Q : Sylow p G} (hPQ : P ≠ Q) {g : G}
    (hgP : g ∈ (P : Subgroup G)) (hgQ : g ∈ (Q : Subgroup G)) : g = 1 := by
  have hP_card : Nat.card P = p := f4_sylow_card p G hp h_card P
  have hQ_card : Nat.card Q = p := f4_sylow_card p G hp h_card Q
  have hdvd : Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) ∣ p := by
    have h := Subgroup.card_dvd_of_le (inf_le_left : ((P : Subgroup G) ⊓ (Q : Subgroup G)) ≤ P)
    rwa [hP_card] at h
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · have hbot : ((P : Subgroup G) ⊓ (Q : Subgroup G)) = ⊥ := (Subgroup.card_eq_one).mp h1
    have hmem : g ∈ (⊥ : Subgroup G) :=
      hbot ▸ (⟨hgP, hgQ⟩ : g ∈ (P : Subgroup G) ⊓ (Q : Subgroup G))
    exact Subgroup.mem_bot.mp hmem
  · exfalso
    have heqP : ((P : Subgroup G) ⊓ (Q : Subgroup G)) = P :=
      f4_eq_of_le_of_card_eq inf_le_left (by rw [hp_eq, hP_card])
    have heqQ : ((P : Subgroup G) ⊓ (Q : Subgroup G)) = Q :=
      f4_eq_of_le_of_card_eq inf_le_right (by rw [hp_eq, hQ_card])
    exact hPQ (Sylow.ext (heqP.symm.trans heqQ))

private lemma f4_uniq (p : ℕ) (h_odd : Odd p) (G : Type) (hp : p.Prime) [Finite G]
    [Group G] (h_card : Nat.card G = p * (p + 1))
    (h_sylow : ∀ (H : Sylow p G), ¬ H.Normal)
    {P Q : Sylow p G} (hPQ : P ≠ Q) {g h : G}
    (h1 : g • P = h • P) (h2 : g • Q = h • Q) : g = h := by
  have h1' : (h⁻¹ * g) • P = P := by rw [mul_smul, h1, inv_smul_smul]
  have h2' : (h⁻¹ * g) • Q = Q := by rw [mul_smul, h2, inv_smul_smul]
  have hmemP := (f4_smul_iff p h_odd G hp h_card h_sylow _ P).mp h1'
  have hmemQ := (f4_smul_iff p h_odd G hp h_card h_sylow _ Q).mp h2'
  exact (eq_of_inv_mul_eq_one (f4_disj p h_odd G hp h_card hPQ hmemP hmemQ)).symm

private lemma f4_two_trans (p : ℕ) (h_odd : Odd p) (G : Type) (hp : p.Prime) [Finite G]
    [Group G] (h_card : Nat.card G = p * (p + 1))
    (h_sylow : ∀ (H : Sylow p G), ¬ H.Normal)
    (P Q P' Q' : Sylow p G) (hPQ : P ≠ Q) (hP'Q' : P' ≠ Q') :
    ∃ g : G, g • P = P' ∧ g • Q = Q' := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
  let Pairs := {x : Sylow p G × Sylow p G // x.1 ≠ x.2}
  let φ : G → Pairs := fun g =>
    ⟨(g • P, g • Q), fun h => hPQ (by simpa using congrArg (g⁻¹ • ·) h)⟩
  have hinj : Function.Injective φ := fun g h hgh =>
    f4_uniq p h_odd G hp h_card h_sylow hPQ
      (congrArg (fun x => x.1.1) hgh) (congrArg (fun x => x.1.2) hgh)
  have hnsyl : Fintype.card (Sylow p G) = p + 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact f4_card_sylow p h_odd G hp h_card h_sylow
  have hcardG : Fintype.card G = p * (p + 1) := by
    rw [← Nat.card_eq_fintype_card, h_card]
  have hcardPairs : Fintype.card Pairs = p * (p + 1) := by
    have heq : Fintype.card Pairs = (Finset.univ.offDiag : Finset (Sylow p G × Sylow p G)).card := by
      rw [Fintype.card_subtype]
      apply congrArg Finset.card
      ext ⟨a, b⟩
      simp [Finset.mem_offDiag]
    rw [heq, Finset.offDiag_card, Finset.card_univ, hnsyl]
    have h1 : (p + 1) * (p + 1) = p * (p + 1) + (p + 1) := by ring
    omega
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by rw [hcardG, hcardPairs]⟩
  obtain ⟨g, hg⟩ := hbij.2 ⟨(P', Q'), hP'Q'⟩
  exact ⟨g, congrArg (fun x => x.1.1) hg, congrArg (fun x => x.1.2) hg⟩

/--
Let $p$ be an odd prime number, and let $G$ be a finite group of order $p(p + 1)$. Assume that $G$
does not have a normal Sylow $p$-subgroup. Prove that $p + 1$ is a power of $2$.
-/
theorem add_one_eq_two_pow_of_sylow_subgroup_not_normal (p : ℕ) (h_odd : Odd p) (G : Type)
    (hp : p.Prime) [Finite G] [Group G] (h_card : Nat.card G = p * (p + 1))
    (h_sylow : ∀ (H : Sylow p G), ¬ H.Normal) : ∃ (n : ℕ), p + 1 = 2 ^ n := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
  have hnsyl : Nat.card (Sylow p G) = p + 1 := f4_card_sylow p h_odd G hp h_card h_sylow
  let Nfin : Finset G := Finset.univ.filter (fun g => g = 1 ∨ ∀ P : Sylow p G, g • P ≠ P)
  have hcard_N : Nfin.card = p + 1 := by
    let B : Sylow p G → Finset G := fun P =>
      (Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G))).erase 1
    have hdisjB : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Sylow p G)) : Set (Sylow p G)) B := by
      intro P _ Q _ hPQ
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hgP hgQ
      simp only [B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hgP hgQ
      exact hgP.1 (f4_disj p h_odd G hp h_card hPQ hgP.2 hgQ.2)
    have hcompl_eq : Nfinᶜ = Finset.univ.biUnion B := by
      ext g
      simp only [Nfin, B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_erase, not_or, not_forall, not_not]
      constructor
      · rintro ⟨hg1, P, hP⟩
        exact ⟨P, hg1, (f4_smul_iff p h_odd G hp h_card h_sylow g P).mp hP⟩
      · rintro ⟨P, hg1, hP⟩
        exact ⟨hg1, P, (f4_smul_iff p h_odd G hp h_card h_sylow g P).mpr hP⟩
    have hB_card : ∀ P : Sylow p G, (B P).card = p - 1 := by
      intro P
      have h1mem : (1 : G) ∈ Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G)) := by
        simp [Subgroup.one_mem]
      rw [Finset.card_erase_of_mem h1mem]
      have hfilt : (Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G))).card = p := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact f4_sylow_card p G hp h_card P
      rw [hfilt]
    have hcompl_card : Nfinᶜ.card = (p + 1) * (p - 1) := by
      rw [hcompl_eq, Finset.card_biUnion hdisjB]
      simp only [hB_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [← Nat.card_eq_fintype_card, hnsyl]
    have htot : Nfin.card + Nfinᶜ.card = p * (p + 1) := by
      rw [Finset.card_add_card_compl, ← Nat.card_eq_fintype_card, h_card]
    have hcalc : (p + 1) * (p - 1) + (p + 1) = p * (p + 1) := by
      cases p with
      | zero => exact absurd hp.ne_zero (by simp)
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega
  have hsq : ∀ g ∈ Nfin, g * g = 1 := by
    let P0 : Sylow p G := default
    have hex_inv : ∀ Q : Sylow p G, Q ≠ P0 →
        ∃ s : G, s • P0 = Q ∧ s • Q = P0 ∧ s * s = 1 ∧ s ∈ Nfin := by
      intro Q hQP0
      obtain ⟨s, hs1, hs2⟩ := f4_two_trans p h_odd G hp h_card h_sylow P0 Q Q P0 hQP0.symm hQP0
      have hss : s * s = 1 := by
        apply f4_uniq p h_odd G hp h_card h_sylow hQP0.symm
        · rw [mul_smul, hs1, hs2, one_smul]
        · rw [mul_smul, hs2, hs1, one_smul]
      have hs_ne1 : s ≠ 1 := by
        intro hs1'
        rw [hs1', one_smul] at hs1
        exact hQP0 hs1.symm
      have hs_mem : s ∈ Nfin := by
        simp only [Nfin, Finset.mem_filter, Finset.mem_univ, true_and]
        right
        intro R hR
        have hsR : s ∈ (R : Subgroup G) := (f4_smul_iff p h_odd G hp h_card h_sylow s R).mp hR
        have hord_dvd_p : orderOf (⟨s, hsR⟩ : (R : Subgroup G)) ∣ p := by
          have h := orderOf_dvd_natCard (⟨s, hsR⟩ : (R : Subgroup G))
          rwa [f4_sylow_card p G hp h_card R] at h
        have hord_eq2 : orderOf (⟨s, hsR⟩ : (R : Subgroup G)) = 2 := by
          have hpow2 : (⟨s, hsR⟩ : (R : Subgroup G)) ^ 2 = 1 := by
            ext
            simpa [pow_two] using hss
          have hdvd2 : orderOf (⟨s, hsR⟩ : (R : Subgroup G)) ∣ 2 := orderOf_dvd_of_pow_eq_one hpow2
          have hne1 : orderOf (⟨s, hsR⟩ : (R : Subgroup G)) ≠ 1 := by
            intro h1
            exact hs_ne1 (congrArg Subtype.val (orderOf_eq_one_iff.mp h1))
          have hpos : 0 < orderOf (⟨s, hsR⟩ : (R : Subgroup G)) :=
            orderOf_pos_iff.mpr (isOfFinOrder_of_finite (⟨s, hsR⟩ : (R : Subgroup G)))
          have hle2 : orderOf (⟨s, hsR⟩ : (R : Subgroup G)) ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
          omega
        rw [hord_eq2] at hord_dvd_p
        rcases h_odd with ⟨k, rfl⟩
        omega
      exact ⟨s, hs1, hs2, hss, hs_mem⟩
    let sMap : Sylow p G → G := fun Q =>
      if h : Q ≠ P0 then Classical.choose (hex_inv Q h) else 1
    let S : Finset G := insert 1 ((Finset.univ.erase P0).image sMap)
    have hS_sub : S ⊆ Nfin := by
      intro g hg
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true] at hg
      rcases hg with rfl | ⟨Q, hQP0, rfl⟩
      · simp [Nfin]
      · simp only [sMap, dif_pos hQP0]
        exact (Classical.choose_spec (hex_inv Q hQP0)).2.2.2
    have h1_nmem : (1 : G) ∉ (Finset.univ.erase P0).image sMap := by
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists]
      intro Q ⟨hQP0, hQ1⟩
      simp only [sMap, dif_pos hQP0] at hQ1
      have hspec := (Classical.choose_spec (hex_inv Q hQP0)).1
      rw [hQ1, one_smul] at hspec
      exact hQP0 hspec.symm
    have hs_inj : Set.InjOn sMap (Finset.univ.erase P0 : Set (Sylow p G)) := by
      intro Q1 hQ1 Q2 hQ2 heq
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hQ1 hQ2
      have hs1 := (Classical.choose_spec (hex_inv Q1 hQ1)).1
      have hs2 := (Classical.choose_spec (hex_inv Q2 hQ2)).1
      simp only [sMap, dif_pos hQ1, dif_pos hQ2] at heq
      rw [← hs1, heq, hs2]
    have hS_card : S.card = p + 1 := by
      rw [Finset.card_insert_of_not_mem h1_nmem, Finset.card_image_of_injOn hs_inj,
        Finset.card_erase_of_mem (Finset.mem_univ P0), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hnsyl]
      omega
    have hS_eq : S = Nfin := Finset.eq_of_subset_of_card_le hS_sub (by omega)
    intro g hg
    rw [← hS_eq] at hg
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true] at hg
    rcases hg with rfl | ⟨Q, hQP0, rfl⟩
    · simp
    · simp only [sMap, dif_pos hQP0]
      exact (Classical.choose_spec (hex_inv Q hQP0)).2.2.1
  let Nsub : Subgroup G :=
    { carrier := (Nfin : Set G)
      one_mem' := by simp [Nfin]
      inv_mem' := by
        intro g hg
        have hgg : g * g = 1 := hsq g hg
        have hinv : g⁻¹ = g := eq_comm.mp (eq_inv_of_mul_eq_one_left hgg)
        rwa [hinv]
      mul_mem' := by
        intro g h hg hh
        by_cases hg1 : g = 1
        · simpa [hg1] using hh
        by_cases hh1 : h = 1
        · simpa [hh1] using hg
        by_cases hgh : g = h
        · rw [hgh, hsq h hh]
          simp [Nfin]
        simp only [Finset.mem_coe, Nfin, Finset.mem_filter, Finset.mem_univ, true_and]
        right
        intro P hfix
        have hgg : g * g = 1 := hsq g hg
        have hhh : h * h = 1 := hsq h hh
        have hghP : g • (h • P) = P := by rwa [← mul_smul]
        have hhP_eq_gP : h • P = g • P := by
          have := congrArg (g • ·) hghP
          simpa [← mul_smul, ← mul_assoc, hgg] using this
        let Q := g • P
        have hPQ : P ≠ Q := by
          intro hEq
          have hg' := (Finset.mem_filter.mp hg).2.resolve_left hg1
          exact hg' P hEq.symm
        have hgQ : g • Q = P := by
          dsimp [Q]
          rw [← mul_smul, hgg, one_smul]
        have hhQ : h • Q = P := by
          dsimp [Q]
          rw [← hhP_eq_gP, ← mul_smul, hhh, one_smul]
        exact hgh (f4_uniq p h_odd G hp h_card h_sylow hPQ hhP_eq_gP.symm (hgQ.trans hhQ.symm)) }
  have h2group : IsPGroup 2 Nsub := by
    intro x
    refine ⟨1, ?_⟩
    ext
    simpa [pow_two] using hsq x.1 x.2
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).mp h2group
  have hcard_Nsub : Nat.card Nsub = p + 1 := by
    rw [Nat.card_eq_fintype_card]
    have : Fintype.card Nsub = Nfin.card := by
      convert Fintype.card_coe Nfin
    rw [this, hcard_N]
  exact ⟨n, by omega⟩
