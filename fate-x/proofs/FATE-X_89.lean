import Mathlib

private lemma normal_of_card_sylow_eq_one {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) (h : Nat.card (Sylow p G) = 1) :
    (P : Subgroup G).Normal := by
  have hi : (P : Subgroup G).normalizer.index = 1 := by
    rw [← Sylow.card_eq_index_normalizer P, h]
  rw [← Subgroup.normalizer_eq_top_iff]
  exact Subgroup.index_eq_one.mp hi

private lemma card_sylow_and_index {G : Type*} [Group G] [Finite G] {p k m : ℕ}
    [hp : Fact p.Prime] (P : Sylow p G) (hcard : Nat.card G = p ^ k * m) (hndvd : ¬ p ∣ m) :
    Nat.card (P : Subgroup G) = p ^ k ∧ (P : Subgroup G).index = m := by
  have hdvd : p ^ k ∣ Nat.card (P : Subgroup G) :=
    P.pow_dvd_card_of_pow_dvd_card ⟨m, hcard⟩
  have hmul : Nat.card (P : Subgroup G) * (P : Subgroup G).index = p ^ k * m := by
    rw [Subgroup.card_mul_index, hcard]
  have hcop : Nat.Coprime (Nat.card (P : Subgroup G)) m := by
    obtain ⟨r, hr⟩ := P.isPGroup'.exists_card_eq
    rw [hr]
    exact (hp.out.coprime_iff_not_dvd.mpr hndvd).pow_left r
  have hle : Nat.card (P : Subgroup G) ∣ p ^ k :=
    hcop.dvd_of_dvd_mul_right ⟨(P : Subgroup G).index, hmul.symm⟩
  have hP : Nat.card (P : Subgroup G) = p ^ k := Nat.dvd_antisymm hle hdvd
  have hidx : (P : Subgroup G).index = m := by
    rw [hP] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos k) hmul
  exact ⟨hP, hidx⟩

/-- An involution on a finite type of odd cardinality has a fixed point. -/
private lemma exists_fixed_point_of_involution_odd {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hsq : σ * σ = 1) (hodd : Fintype.card α % 2 = 1) :
    ∃ x : α, σ x = x := by
  by_contra h
  push_neg at h
  have hinv : ∀ x, σ (σ x) = x := fun x => by
    have := Equiv.Perm.ext_iff.mp hsq x
    simpa using this
  let s : Finset (Finset α) := Finset.univ.image (fun x => ({x, σ x} : Finset α))
  have hdisj : (s : Set (Finset α)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    simp only [Finset.mem_coe, s, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    rcases hA with ⟨x, rfl⟩
    rcases hB with ⟨y, rfl⟩
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro z hzx hzy
    apply hAB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzx hzy
    rcases hzx with rfl | rfl <;> rcases hzy with rfl | hzy
    · rfl
    · rw [hzy, hinv]; exact Finset.pair_comm _ _
    · rw [hinv]; exact Finset.pair_comm _ _
    · have hxy : x = y := σ.injective hzy
      subst hxy; rfl
  have hunion : s.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, s, Finset.mem_image,
      true_and]
    exact ⟨{x, σ x}, ⟨x, rfl⟩, Finset.mem_insert_self _ _⟩
  have hcard : Fintype.card α = ∑ A ∈ s, A.card := by
    have h1 := Finset.card_biUnion hdisj
    rw [hunion, Finset.card_univ] at h1
    simpa using h1
  have hcard2 : ∀ A ∈ s, A.card = 2 := by
    intro A hA
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and] at hA
    rcases hA with ⟨x, rfl⟩
    exact Finset.card_pair (Ne.symm (h x))
  rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul] at hcard
  omega

/--
Prove that if $\#G = 336$ then $G$ is not simple.
-/
theorem not_isSimpleGroup_of_card_eq_336 (G : Type) [Group G]
    [Finite G] (h_card : Nat.card G = 336) : ¬ IsSimpleGroup G := by
  classical
  intro hS
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype (Sylow 7 G) := Fintype.ofFinite (Sylow 7 G)
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  -- Step 1: n_7 = 8, |P| = 7, |N_G(P)| = 42
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 7 G))
  obtain ⟨hP_card, hP_idx⟩ := card_sylow_and_index (p := 7) (k := 1) (m := 48) P
    (by omega) (by norm_num)
  simp only [pow_one] at hP_card
  have hn7_dvd : Nat.card (Sylow 7 G) ∣ 48 := by
    rw [← hP_idx]
    exact P.card_dvd_index
  have hn7_mod : Nat.card (Sylow 7 G) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 G
  have hn7_ne_one : Nat.card (Sylow 7 G) ≠ 1 := by
    intro h1
    have hnorm : (P : Subgroup G).Normal := normal_of_card_sylow_eq_one P h1
    rcases Subgroup.Normal.eq_bot_or_eq_top hnorm with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hP_card; omega
    · rw [htop, Subgroup.card_top, h_card] at hP_card; omega
  have hn7_eq : Nat.card (Sylow 7 G) = 8 := by
    have hle : Nat.card (Sylow 7 G) ≤ 48 := Nat.le_of_dvd (by norm_num) hn7_dvd
    have hmod : Nat.card (Sylow 7 G) % 7 = 1 := hn7_mod
    have hpos : 0 < Nat.card (Sylow 7 G) := Nat.pos_of_dvd_of_pos hn7_dvd (by norm_num)
    interval_cases h : Nat.card (Sylow 7 G) <;> omega
  let N : Subgroup G := (P : Subgroup G).normalizer
  have hN_idx : N.index = 8 := by
    rw [← Sylow.card_eq_index_normalizer P, hn7_eq]
  have hN_card : Nat.card N = 42 := by
    have hmul := Subgroup.card_mul_index N
    rw [hN_idx, h_card] at hmul
    omega
  -- Step 2: Action φ : G →* Perm (Sylow 7 G) is injective
  let φ : G →* Equiv.Perm (Sylow 7 G) := MulAction.toPermHom G (Sylow 7 G)
  have hφ_inj : Function.Injective φ := by
    have hker_ne_top : φ.ker ≠ ⊤ := by
      intro htop
      have hN_top : N = ⊤ := by
        rw [eq_top_iff]
        intro g _
        rw [← Sylow.smul_eq_iff_mem_normalizer]
        have hg : g ∈ φ.ker := htop.symm ▸ Subgroup.mem_top g
        have h1 : φ g = 1 := hg
        exact congrArg (fun π : Equiv.Perm (Sylow 7 G) => π P) h1
      rw [hN_top, Subgroup.index_top] at hN_idx
      omega
    have hker_bot : φ.ker = ⊥ :=
      (Subgroup.Normal.eq_bot_or_eq_top (MonoidHom.normal_ker φ)).resolve_right hker_ne_top
    exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  -- Step 3: P acts freely on {Q : Sylow 7 G | Q ≠ P}
  have hP_free : ∀ x ∈ (P : Subgroup G), ∀ Q : Sylow 7 G, Q ≠ P → x • Q = Q → x = 1 := by
    intro x hx Q hQP hxQ
    by_contra hx1
    have hx_ord : orderOf x = 7 := by
      haveI : Fintype (P : Subgroup G) := Fintype.ofFinite _
      have hdvd : orderOf x ∣ 7 := by
        have hord_eq : orderOf x = orderOf (⟨x, hx⟩ : (P : Subgroup G)) :=
          orderOf_injective (P : Subgroup G).subtype (Subgroup.subtype_injective (P : Subgroup G)) ⟨x, hx⟩
        have h1 : orderOf (⟨x, hx⟩ : (P : Subgroup G)) ∣ Fintype.card (P : Subgroup G) :=
          orderOf_dvd_card
        rw [← Nat.card_eq_fintype_card, hP_card] at h1
        rwa [hord_eq]
      rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd _ hdvd with h1 | h7
      · exact absurd (orderOf_eq_one_iff.mp h1) hx1
      · exact h7
    have hP_eq_zpow : (P : Subgroup G) = Subgroup.zpowers x := by
      have hle : Subgroup.zpowers x ≤ (P : Subgroup G) := Subgroup.zpowers_le.mpr hx
      have hcard_z : Nat.card (Subgroup.zpowers x) = 7 := by
        rw [Nat.card_zpowers, hx_ord]
      exact (Subgroup.eq_of_le_of_card_ge hle (by omega)).symm
    have hP_le_NQ : (P : Subgroup G) ≤ (Q : Subgroup G).normalizer := by
      rw [hP_eq_zpow, Subgroup.zpowers_le]
      exact Sylow.smul_eq_iff_mem_normalizer.mp hxQ
    let NQ : Subgroup G := (Q : Subgroup G).normalizer
    have hNQ_card : Nat.card NQ = 42 := by
      have hmul := Subgroup.card_mul_index NQ
      rw [← Sylow.card_eq_index_normalizer Q, hn7_eq, h_card] at hmul
      omega
    have hQ_card : Nat.card (Q : Subgroup G) = 7 := by
      obtain ⟨hc, _⟩ := card_sylow_and_index (p := 7) (k := 1) (m := 48) Q
        (by omega) (by norm_num)
      simpa using hc
    have hPQ_inf : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := by
      have hdvd : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∣ 7 := by
        have h := Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup G) ⊓ (Q : Subgroup G) ≤ (P : Subgroup G))
        rwa [hP_card] at h
      rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd _ hdvd with h1 | h7
      · exact Subgroup.card_eq_one.mp h1
      · exfalso; apply hQP; apply Sylow.ext
        have h1 : (P : Subgroup G) ⊓ (Q : Subgroup G) = (P : Subgroup G) :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
        have h2 : (P : Subgroup G) ⊓ (Q : Subgroup G) = (Q : Subgroup G) :=
          Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
        exact h2.symm.trans h1
    let mulPQ : ↥(P : Subgroup G) × ↥(Q : Subgroup G) → ↥NQ :=
      fun pq => ⟨pq.1.1 * pq.2.1, NQ.mul_mem (hP_le_NQ pq.1.2) (Subgroup.le_normalizer pq.2.2)⟩
    have hinj : Function.Injective mulPQ := by
      rintro ⟨⟨p1, hp1⟩, ⟨q1, hq1⟩⟩ ⟨⟨p2, hp2⟩, ⟨q2, hq2⟩⟩ heq
      have hval : p1 * q1 = p2 * q2 := congrArg Subtype.val heq
      have heq' : p2⁻¹ * p1 = q2 * q1⁻¹ := by
        calc p2⁻¹ * p1 = p2⁻¹ * (p1 * q1) * q1⁻¹ := by group
          _ = p2⁻¹ * (p2 * q2) * q1⁻¹ := by rw [hval]
          _ = q2 * q1⁻¹ := by group
      have hmem : p2⁻¹ * p1 ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) :=
        ⟨P.mul_mem (P.inv_mem hp2) hp1, heq' ▸ Q.mul_mem hq2 (Q.inv_mem hq1)⟩
      rw [hPQ_inf, Subgroup.mem_bot] at hmem
      have hp12 : p1 = p2 := by
        calc p1 = p2 * (p2⁻¹ * p1) := by group
          _ = p2 := by rw [hmem, mul_one]
      have hq12 : q1 = q2 := by
        have h' : q2 * q1⁻¹ = 1 := heq'.symm.trans hmem
        calc q1 = (q2 * q1⁻¹)⁻¹ * q2 := by group
          _ = q2 := by rw [h', inv_one, one_mul]
      exact Prod.ext (Subtype.ext hp12) (Subtype.ext hq12)
    have h49 : Nat.card (↥(P : Subgroup G) × ↥(Q : Subgroup G)) ≤ Nat.card NQ :=
      Nat.card_le_card_of_injective mulPQ hinj
    rw [Nat.card_prod, hP_card, hQ_card, hNQ_card] at h49
    omega
  -- Step 4: Pick t ∈ N of order 2
  have h2_dvd_N : 2 ∣ Nat.card N := by rw [hN_card]; norm_num
  obtain ⟨tN, htN_ord⟩ := exists_prime_orderOf_dvd_card' 2 h2_dvd_N
  let t : G := tN.1
  have htN : t ∈ N := tN.2
  have ht_ord : orderOf t = 2 := by
    have h : orderOf t = orderOf tN :=
      orderOf_injective N.subtype (Subgroup.subtype_injective N) tN
    exact h.trans htN_ord
  have ht_sq : t * t = 1 := by
    have h := pow_orderOf_eq_one t
    rw [ht_ord, sq] at h
    exact h
  have ht_ne_one : t ≠ 1 := by
    intro h; rw [h, orderOf_one] at ht_ord; omega
  have htP : t • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr htN
  -- Step 5: t fixes some Q0 ≠ P (involution on 7-element set {Q | Q ≠ P})
  let S_ne := {Q : Sylow 7 G // Q ≠ P}
  have hSne_card : Fintype.card S_ne = 7 := by
    have h1 : Fintype.card S_ne = Fintype.card (Sylow 7 G) - 1 := by
      simp [S_ne, Fintype.card_subtype_compl]
    have h2 : Fintype.card (Sylow 7 G) = 8 := by
      rw [← Nat.card_eq_fintype_card]; exact hn7_eq
    omega
  let σ : Equiv.Perm S_ne :=
    { toFun := fun Q => ⟨t • Q.1, fun h => Q.2 (by
        have h1 : t • (t • Q.1) = t • P := congrArg (t • ·) h
        rw [← mul_smul, ht_sq, one_smul, htP] at h1
        exact h1)⟩
      invFun := fun Q => ⟨t • Q.1, fun h => Q.2 (by
        have h1 : t • (t • Q.1) = t • P := congrArg (t • ·) h
        rw [← mul_smul, ht_sq, one_smul, htP] at h1
        exact h1)⟩
      left_inv := fun Q => Subtype.ext (by dsimp only; rw [← mul_smul, ht_sq, one_smul])
      right_inv := fun Q => Subtype.ext (by dsimp only; rw [← mul_smul, ht_sq, one_smul]) }
  have hσ_sq : σ * σ = 1 := by
    refine Equiv.Perm.ext fun Q => Subtype.ext ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, σ, Equiv.coe_fn_mk]
    rw [← mul_smul, ht_sq, one_smul]
  obtain ⟨⟨Q0, hQ0_ne⟩, hQ0_fix⟩ :=
    exists_fixed_point_of_involution_odd σ hσ_sq (by rw [hSne_card])
  have htQ0 : t • Q0 = Q0 := congrArg Subtype.val hQ0_fix
  -- Step 6: P is cyclic of order 7; pick generator g of order 7
  haveI : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hP_card
  obtain ⟨gP, hgP_gen⟩ := IsCyclic.exists_generator (α := (P : Subgroup G))
  let g : G := gP.1
  have hgP : g ∈ (P : Subgroup G) := gP.2
  have hg_ord : orderOf g = 7 := by
    have h1 : orderOf gP = Nat.card (P : Subgroup G) := orderOf_eq_card_of_forall_mem_zpowers hgP_gen
    rw [hP_card] at h1
    have h2 : orderOf g = orderOf gP :=
      orderOf_injective (P : Subgroup G).subtype (Subgroup.subtype_injective (P : Subgroup G)) gP
    exact h2.trans h1
  have hg7 : g ^ 7 = 1 := by rw [← hg_ord]; exact pow_orderOf_eq_one g
  -- Step 7: Since t ∈ N_G(P), t * g * t⁻¹ ∈ P = ⟨g⟩, so t * g * t⁻¹ = g^k with k^2 ≡ 1 [MOD 7]
  have htgP : t * g * t⁻¹ ∈ (P : Subgroup G) :=
    (Subgroup.mem_normalizer_iff.mp htN g).mp hgP
  have htg_in : (⟨t * g * t⁻¹, htgP⟩ : (P : Subgroup G)) ∈ Subgroup.zpowers gP := hgP_gen _
  obtain ⟨m, hm⟩ := htg_in
  have htg_zpow : t * g * t⁻¹ = g ^ m := by
    have hval := congrArg Subtype.val hm.symm
    simpa [g] using hval
  have hgm2 : g ^ (m * m) = g := by
    calc g ^ (m * m) = (g ^ m) ^ m := by rw [zpow_mul]
      _ = (t * g * t⁻¹) ^ m := by rw [← htg_zpow]
      _ = t * g ^ m * t⁻¹ := by rw [conj_zpow]
      _ = t * (t * g * t⁻¹) * t⁻¹ := by rw [← htg_zpow]
      _ = (t * t) * g * (t * t)⁻¹ := by group
      _ = g := by rw [ht_sq]; simp
  have hmod7 : (7 : ℤ) ∣ (m * m - 1) := by
    have h1 : g ^ (m * m - 1) = 1 := by
      rw [zpow_sub, zpow_one, hgm2, mul_inv_cancel]
    have h2 : (orderOf g : ℤ) ∣ (m * m - 1) := orderOf_dvd_iff_zpow_eq_one.mpr h1
    simpa [hg_ord] using h2
  have hcase : t * g * t⁻¹ = g ∨ t * g * t⁻¹ = g⁻¹ := by
    have hfac : (7 : ℤ) ∣ (m - 1) * (m + 1) := by
      have : (m - 1) * (m + 1) = m * m - 1 := by ring
      rwa [this]
    have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    rcases hp7.dvd_or_dvd hfac with h1 | h2
    · left
      rw [htg_zpow]
      rcases h1 with ⟨c, hc⟩
      have hm_eq : m = 1 + 7 * c := by linarith
      rw [hm_eq, zpow_add, zpow_one, zpow_mul, show g ^ (7 : ℤ) = 1 by exact_mod_cast hg7,
        one_zpow, mul_one]
    · right
      rw [htg_zpow]
      rcases h2 with ⟨c, hc⟩
      have hm_eq : m = -1 + 7 * c := by linarith
      rw [hm_eq, zpow_add, zpow_neg_one, zpow_mul, show g ^ (7 : ℤ) = 1 by exact_mod_cast hg7,
        one_zpow, mul_one]
  -- Step 8: Build the bijection e : Fin 8 ≃ Sylow 7 G: 0 ↦ P, (k+1) ↦ g^k • Q0
  let eFun : Fin 8 → Sylow 7 G := fun i =>
    if h : i.val = 0 then P else g ^ (i.val - 1) • Q0
  have he_inj : Function.Injective eFun := by
    intro i j hij
    dsimp only [eFun] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (hi.trans hj.symm)
    · exfalso
      have h1 : g ^ (j.val - 1) • P = P :=
        Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer (P.pow_mem hgP _))
      have h2 : g ^ (j.val - 1) • Q0 = g ^ (j.val - 1) • P := hij.symm.trans h1.symm
      exact hQ0_ne (MulAction.injective (g ^ (j.val - 1)) h2)
    · exfalso
      have h1 : g ^ (i.val - 1) • P = P :=
        Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer (P.pow_mem hgP _))
      have h2 : g ^ (i.val - 1) • Q0 = g ^ (i.val - 1) • P := hij.trans h1.symm
      exact hQ0_ne (MulAction.injective (g ^ (i.val - 1)) h2)
    · have h1 : ((g ^ (j.val - 1))⁻¹ * g ^ (i.val - 1)) • Q0 = Q0 := by
        rw [mul_smul, hij, inv_smul_smul]
      have hmem : (g ^ (j.val - 1))⁻¹ * g ^ (i.val - 1) ∈ (P : Subgroup G) :=
        P.mul_mem (P.inv_mem (P.pow_mem hgP _)) (P.pow_mem hgP _)
      have heq1 := hP_free _ hmem Q0 hQ0_ne h1
      have hpow_eq : g ^ (i.val - 1) = g ^ (j.val - 1) := by
        calc g ^ (i.val - 1) = g ^ (j.val - 1) * ((g ^ (j.val - 1))⁻¹ * g ^ (i.val - 1)) := by group
          _ = g ^ (j.val - 1) := by rw [heq1, mul_one]
      have hmod := pow_eq_pow_iff_modEq.mp hpow_eq
      rw [hg_ord] at hmod
      have hlti : i.val - 1 < 7 := by omega
      have hltj : j.val - 1 < 7 := by omega
      have hval_eq : i.val - 1 = j.val - 1 := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlti, Nat.mod_eq_of_lt hltj] at hmod
        exact hmod
      exact Fin.ext (by omega)
  have he_bij : Function.Bijective eFun :=
    (Fintype.bijective_iff_injective_and_card eFun).mpr ⟨he_inj, by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hn7_eq]⟩
  let e : Fin 8 ≃ Sylow 7 G := Equiv.ofBijective eFun he_bij
  -- Step 9: Analyze the two cases for t * g * t⁻¹
  rcases hcase with hcomm | hinv_g
  · -- Case 1: t commutes with g, so t fixes every e i, contradicting φ injective & t ≠ 1
    have hfix_all : φ t = 1 := by
      refine Equiv.Perm.ext fun Q => ?_
      obtain ⟨i, rfl⟩ := e.surjective Q
      simp only [φ, MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply,
        e, Equiv.ofBijective_apply, eFun]
      split_ifs with hi
      · exact htP
      · have hcomm_pow : t * g ^ (i.val - 1) = g ^ (i.val - 1) * t := by
          have hc : t * g = g * t := by
            calc t * g = (t * g * t⁻¹) * t := by group
              _ = g * t := by rw [hcomm]
          exact Commute.pow_right hc _
        calc t • (g ^ (i.val - 1) • Q0) = (t * g ^ (i.val - 1)) • Q0 := (mul_smul _ _ _).symm
          _ = (g ^ (i.val - 1) * t) • Q0 := by rw [hcomm_pow]
          _ = g ^ (i.val - 1) • (t • Q0) := mul_smul _ _ _
          _ = g ^ (i.val - 1) • Q0 := by rw [htQ0]
    exact ht_ne_one (hφ_inj (hfix_all.trans (map_one φ).symm))
  · -- Case 2: t inverts g, so sign (φ t) = -1, giving an index-2 normal subgroup!
    let τ : Equiv.Perm (Fin 8) :=
      Equiv.swap (2 : Fin 8) 7 * Equiv.swap (3 : Fin 8) 6 * Equiv.swap (4 : Fin 8) 5
    have hconj : e.symm.permCongr (φ t) = τ := by
      refine Equiv.Perm.ext fun i => ?_
      apply e.injective
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      change t • eFun i = eFun (τ i)
      have htgk : ∀ k : ℕ, t • (g ^ k • Q0) = g ^ ((7 - k % 7) % 7) • Q0 := by
        intro k
        have h1 : t * g ^ k * t⁻¹ = (g ^ k)⁻¹ := by
          rw [← conj_pow, hinv_g, inv_pow]
        have h2 : t * g ^ k = (g ^ k)⁻¹ * t := by
          calc t * g ^ k = (t * g ^ k * t⁻¹) * t := by group
            _ = (g ^ k)⁻¹ * t := by rw [h1]
        have h3 : (g ^ k)⁻¹ = g ^ ((7 - k % 7) % 7) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_add]
          have h7dvd : 7 ∣ k + (7 - k % 7) % 7 := by omega
          rcases h7dvd with ⟨q, hq⟩
          rw [hq, pow_mul, hg7, one_pow]
        calc t • (g ^ k • Q0) = (t * g ^ k) • Q0 := (mul_smul _ _ _).symm
          _ = ((g ^ k)⁻¹ * t) • Q0 := by rw [h2]
          _ = (g ^ k)⁻¹ • (t • Q0) := mul_smul _ _ _
          _ = g ^ ((7 - k % 7) % 7) • Q0 := by rw [htQ0, h3]
      have hτ0 : τ 0 = 0 := by decide
      have hτ1 : τ 1 = 1 := by decide
      have hτ2 : τ 2 = 7 := by decide
      have hτ3 : τ 3 = 6 := by decide
      have hτ4 : τ 4 = 5 := by decide
      have hτ5 : τ 5 = 4 := by decide
      have hτ6 : τ 6 = 3 := by decide
      have hτ7 : τ 7 = 2 := by decide
      fin_cases i
      · change t • eFun 0 = eFun (τ 0); rw [hτ0]; simp [eFun, htP]
      · change t • eFun 1 = eFun (τ 1); rw [hτ1]; simp [eFun, htQ0]
      · change t • eFun 2 = eFun (τ 2); rw [hτ2]; simpa [eFun] using htgk 1
      · change t • eFun 3 = eFun (τ 3); rw [hτ3]; simpa [eFun] using htgk 2
      · change t • eFun 4 = eFun (τ 4); rw [hτ4]; simpa [eFun] using htgk 3
      · change t • eFun 5 = eFun (τ 5); rw [hτ5]; simpa [eFun] using htgk 4
      · change t • eFun 6 = eFun (τ 6); rw [hτ6]; simpa [eFun] using htgk 5
      · change t • eFun 7 = eFun (τ 7); rw [hτ7]; simpa [eFun] using htgk 6
    have hsign_τ : Equiv.Perm.sign τ = -1 := by
      simp only [τ, map_mul, Equiv.Perm.sign_swap (by decide : (2 : Fin 8) ≠ 7),
        Equiv.Perm.sign_swap (by decide : (3 : Fin 8) ≠ 6),
        Equiv.Perm.sign_swap (by decide : (4 : Fin 8) ≠ 5)]
      decide
    have hsign_t : Equiv.Perm.sign (φ t) = -1 := by
      rw [← Equiv.Perm.sign_permCongr e.symm (φ t), hconj, hsign_τ]
    let ψ : G →* ℤˣ := Equiv.Perm.sign.comp φ
    have hker_ne_top : ψ.ker ≠ ⊤ := by
      intro htop
      have htker : t ∈ ψ.ker := htop.symm ▸ Subgroup.mem_top t
      have h1 : Equiv.Perm.sign (φ t) = 1 := htker
      rw [hsign_t] at h1
      exact absurd h1 (by decide)
    have hker_bot : ψ.ker = ⊥ :=
      (Subgroup.Normal.eq_bot_or_eq_top (MonoidHom.normal_ker ψ)).resolve_right hker_ne_top
    have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
    have hle : Nat.card G ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective ψ hψ_inj
    have hZ : Nat.card ℤˣ = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    omega
