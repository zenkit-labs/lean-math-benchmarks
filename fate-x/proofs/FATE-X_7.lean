import Mathlib

private lemma normal_of_card_sylow_eq_one {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) (h : Nat.card (Sylow p G) = 1) :
    (P : Subgroup G).Normal := by
  have hi : (P : Subgroup G).normalizer.index = 1 := by
    rw [← Sylow.card_eq_index_normalizer P, h]
  rw [← Subgroup.normalizer_eq_top_iff]
  exact Subgroup.index_eq_one.mp hi

private lemma card_dvd_index_factorial_of_simple {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (H : Subgroup G) (hH : H ≠ ⊤) :
    Nat.card G ∣ (H.index).factorial := by
  classical
  let φ := MulAction.toPermHom G (G ⧸ H)
  have hker_le : φ.ker ≤ H := by
    rw [← Subgroup.normalCore_eq_ker]
    exact Subgroup.normalCore_le H
  have hker_ne_top : φ.ker ≠ ⊤ := fun h => hH (top_le_iff.mp (h ▸ hker_le))
  have hker_bot : φ.ker = ⊥ :=
    (Subgroup.Normal.eq_bot_or_eq_top (MonoidHom.normal_ker φ)).resolve_right hker_ne_top
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  have hcard_eq : Nat.card G = Nat.card φ.range :=
    Nat.card_congr (Equiv.ofInjective φ hinj)
  have hdvd : Nat.card φ.range ∣ Nat.card (Equiv.Perm (G ⧸ H)) :=
    Subgroup.card_subgroup_dvd_card φ.range
  rw [← hcard_eq] at hdvd
  have hperm : Nat.card (Equiv.Perm (G ⧸ H)) = (H.index).factorial := by
    haveI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
    rfl
  rwa [hperm] at hdvd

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

private lemma pow_card_eq_one_of_mem {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} {n : ℕ} (hcard : Nat.card H = n) {x : G} (hx : x ∈ H) :
    x ^ n = 1 := by
  haveI : Fintype H := Fintype.ofFinite H
  have h := pow_card_eq_one (x := (⟨x, hx⟩ : H))
  rw [← Nat.card_eq_fintype_card, hcard] at h
  exact congrArg Subtype.val h

private lemma inf_eq_bot_of_prime_card {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {H K : Subgroup G} (hH : Nat.card H = p) (hK : Nat.card K = p) (hne : H ≠ K) :
    H ⊓ K = ⊥ := by
  have hdvd : Nat.card (H ⊓ K : Subgroup G) ∣ p := by
    have h := Subgroup.card_dvd_of_le (inf_le_left : H ⊓ K ≤ H)
    rwa [hH] at h
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exact Subgroup.card_eq_one.mp h1
  · exfalso
    apply hne
    have hleH : H ⊓ K = H := Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
    have hleK : H ⊓ K = K := Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
    exact hleH.symm.trans hleK

private lemma sylow_num_17_3 {n : ℕ} (hdvd : n ∣ 17) (hmod : n ≡ 1 [MOD 3]) : n = 1 := by
  have hm : n % 3 = 1 := hmod
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
  have hle : 3 * k + 1 ≤ 17 := Nat.le_of_dvd (by norm_num) hdvd
  have hk : k ≤ 5 := by omega
  interval_cases k <;> omega

private lemma sylow_num_105_17 {n : ℕ} (hdvd : n ∣ 105) (hmod : n ≡ 1 [MOD 17]) (hne1 : n ≠ 1) :
    n = 35 := by
  have hm : n % 17 = 1 := hmod
  obtain ⟨k, rfl⟩ : ∃ k, n = 17 * k + 1 := ⟨n / 17, by omega⟩
  have hle : 17 * k + 1 ≤ 105 := Nat.le_of_dvd (by norm_num) hdvd
  have hk : k ≤ 6 := by omega
  interval_cases k <;> omega

private lemma sylow_num_255_7 {n : ℕ} (hdvd : n ∣ 255) (hmod : n ≡ 1 [MOD 7])
    (hne1 : n ≠ 1) (hne15 : n ≠ 15) : n = 85 := by
  have hm : n % 7 = 1 := hmod
  obtain ⟨k, rfl⟩ : ∃ k, n = 7 * k + 1 := ⟨n / 7, by omega⟩
  have hle : 7 * k + 1 ≤ 255 := Nat.le_of_dvd (by norm_num) hdvd
  have hk : k ≤ 36 := by omega
  interval_cases k <;> omega

/-- In a group G, for a Sylow 17-subgroup P whose normalizer N has order 51,
the set A = {x ∈ N | x^3 ≠ 1} has size 48, and every x ∈ A satisfies x^3 ∈ P and x^51 = 1. -/
private lemma normalizer_51_structure {G : Type*} [Group G] [Finite G]
    [Fintype G]
    (P : Sylow 17 G) (hP_card : Nat.card (P : Subgroup G) = 17)
    (hN_card : Nat.card (P : Subgroup G).normalizer = 51)
    [DecidablePred (fun x : G => x ∈ (P : Subgroup G).normalizer ∧ x ^ 3 ≠ 1)] :
    let A : Finset G := Finset.univ.filter (fun x => x ∈ (P : Subgroup G).normalizer ∧ x ^ 3 ≠ 1)
    A.card = 48 ∧ ∀ x ∈ A, x ^ 3 ∈ (P : Subgroup G) ∧ x ^ 51 = 1 := by
  classical
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let N : Subgroup G := (P : Subgroup G).normalizer
  have hN_card' : Nat.card N = 51 := hN_card
  haveI : Fintype N := Fintype.ofFinite N
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow 3 N))
  obtain ⟨hS_card, hS_idx⟩ := card_sylow_and_index (p := 3) (k := 1) (m := 17) S
    (by rw [hN_card']; norm_num) (by norm_num)
  simp only [pow_one] at hS_card
  have hn3N_dvd : Nat.card (Sylow 3 N) ∣ 17 := by
    rw [← hS_idx]
    exact S.card_dvd_index
  have hn3N_eq : Nat.card (Sylow 3 N) = 1 :=
    sylow_num_17_3 hn3N_dvd (card_sylow_modEq_one 3 N)
  have hS_norm : (S : Subgroup N).Normal := normal_of_card_sylow_eq_one S hn3N_eq
  let PN : Subgroup N := (P : Subgroup G).subgroupOf N
  have hPN_card : Nat.card PN = 17 := by
    rw [← hP_card]
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, Subgroup.le_normalizer x.2⟩, x.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hcomm : ∀ s ∈ (S : Subgroup N), ∀ p ∈ PN, s * p = p * s := by
    intro s hs p hp
    have h_in_S : s * p * s⁻¹ * p⁻¹ ∈ (S : Subgroup N) := by
      have h1 : p * s⁻¹ * p⁻¹ ∈ (S : Subgroup N) := hS_norm.conj_mem s⁻¹ (S.inv_mem hs) p
      simpa [mul_assoc] using S.mul_mem hs h1
    have h_in_PN : s * p * s⁻¹ * p⁻¹ ∈ PN := by
      have h1 : s.1 * p.1 * s.1⁻¹ ∈ (P : Subgroup G) :=
        (Subgroup.mem_normalizer_iff.mp s.2 p.1).mp hp
      have h2 : s.1 * p.1 * s.1⁻¹ * p.1⁻¹ ∈ (P : Subgroup G) := P.mul_mem h1 (P.inv_mem hp)
      simpa [PN, mul_assoc] using h2
    let c : N := s * p * s⁻¹ * p⁻¹
    have hc3 : c ^ 3 = 1 := pow_card_eq_one_of_mem hS_card h_in_S
    have hc17 : c ^ 17 = 1 := pow_card_eq_one_of_mem hPN_card h_in_PN
    have hc1 : c = 1 := by
      calc c = (c ^ 3) ^ 6 * (c ^ 17)⁻¹ := by rw [← pow_mul]; group
        _ = 1 := by rw [hc3, hc17]; simp
    calc s * p = c * (p * s) := by simp only [c]; group
      _ = p * s := by rw [hc1, one_mul]
  haveI : Fintype PN := Fintype.ofFinite PN
  haveI : Fintype (S : Subgroup N) := Fintype.ofFinite _
  let f : PN × (S : Subgroup N) → N := fun q => q.1.1 * q.2.1
  have hfinj : Function.Injective f := by
    rintro ⟨⟨p1, hp1⟩, ⟨s1, hs1⟩⟩ ⟨⟨p2, hp2⟩, ⟨s2, hs2⟩⟩ heq
    dsimp only [f] at heq
    have hpeq : p2⁻¹ * p1 = s2 * s1⁻¹ := by
      calc p2⁻¹ * p1 = p2⁻¹ * (p1 * s1) * s1⁻¹ := by group
        _ = p2⁻¹ * (p2 * s2) * s1⁻¹ := by rw [heq]
        _ = s2 * s1⁻¹ := by group
    let d : N := p2⁻¹ * p1
    have hdP : d ∈ PN := PN.mul_mem (PN.inv_mem hp2) hp1
    have hdS : d ∈ (S : Subgroup N) := by
      change p2⁻¹ * p1 ∈ (S : Subgroup N)
      rw [hpeq]
      exact S.mul_mem hs2 (S.inv_mem hs1)
    have hd3 : d ^ 3 = 1 := pow_card_eq_one_of_mem hS_card hdS
    have hd17 : d ^ 17 = 1 := pow_card_eq_one_of_mem hPN_card hdP
    have hd1 : d = 1 := by
      calc d = (d ^ 3) ^ 6 * (d ^ 17)⁻¹ := by rw [← pow_mul]; group
        _ = 1 := by rw [hd3, hd17]; simp
    have hp12 : p1 = p2 := by
      calc p1 = p2 * d := by simp [d]
        _ = p2 := by rw [hd1, mul_one]
    have hs12 : s1 = s2 := by
      have h' : s2 * s1⁻¹ = 1 := hpeq.symm.trans hd1
      calc s1 = (s2 * s1⁻¹)⁻¹ * s2 := by group
        _ = s2 := by rw [h', inv_one, one_mul]
    exact Prod.ext (Subtype.ext hp12) (Subtype.ext hs12)
  have hfsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, hPN_card, hS_card, hN_card']⟩).2
  have hcube_mem : ∀ x : N, x ^ 3 ∈ PN ∧ (x ^ 3 = 1 ↔ x ∈ (S : Subgroup N)) := by
    intro x
    obtain ⟨⟨⟨p, hp⟩, ⟨s, hs⟩⟩, rfl⟩ := hfsurj x
    dsimp only [f]
    have hps : Commute p s := (hcomm s hs p hp).symm
    have hs3 : s ^ 3 = 1 := pow_card_eq_one_of_mem hS_card hs
    have hpow : (p * s) ^ 3 = p ^ 3 := by
      rw [hps.mul_pow, hs3, mul_one]
    refine ⟨by rw [hpow]; exact PN.pow_mem hp 3, ?_⟩
    rw [hpow]
    constructor
    · intro hp3
      have hp17 : p ^ 17 = 1 := pow_card_eq_one_of_mem hPN_card hp
      have hp1 : p = 1 := by
        calc p = (p ^ 3) ^ 6 * (p ^ 17)⁻¹ := by rw [← pow_mul]; group
          _ = 1 := by rw [hp3, hp17]; simp
      rw [hp1, one_mul]
      exact hs
    · intro hpsS
      have hpS : p ∈ (S : Subgroup N) := by
        have := S.mul_mem hpsS (S.inv_mem hs)
        simpa using this
      exact pow_card_eq_one_of_mem hS_card hpS
  dsimp only
  let A : Finset G := Finset.univ.filter (fun x => x ∈ (P : Subgroup G).normalizer ∧ x ^ 3 ≠ 1)
  have hA_card : A.card = 48 := by
    let Nf : Finset G := Finset.univ.filter (fun x => x ∈ N)
    let Sf : Finset G := Finset.univ.filter (fun x => x ∈ N ∧ x ^ 3 = 1)
    have hNf_card : Nf.card = 51 := by
      have h1 : Nf.card = @Fintype.card {x : G // x ∈ N} (Subtype.fintype (fun x : G => x ∈ N)) :=
        (Fintype.card_subtype (fun x : G => x ∈ N)).symm
      rw [h1, ← @Nat.card_eq_fintype_card _ (Subtype.fintype (fun x : G => x ∈ N))]
      exact hN_card'
    have hSf_card : Sf.card = 3 := by
      have hcard_eq : Fintype.card {x : G // x ∈ N ∧ x ^ 3 = 1} = Fintype.card (S : Subgroup N) := by
        refine Fintype.card_congr
          { toFun := fun ⟨x, hxN, hx3⟩ => ⟨⟨x, hxN⟩, (hcube_mem ⟨x, hxN⟩).2.mp (Subtype.ext hx3)⟩
            invFun := fun ⟨y, hyS⟩ => ⟨y.1, y.2, congrArg Subtype.val ((hcube_mem y).2.mpr hyS)⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      have h1 : Sf.card = @Fintype.card {x : G // x ∈ N ∧ x ^ 3 = 1} (Subtype.fintype _) :=
        (Fintype.card_subtype (fun x : G => x ∈ N ∧ x ^ 3 = 1)).symm
      rw [h1, ← Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_eq, ← Nat.card_eq_fintype_card]
      exact hS_card
    have hdisj : Disjoint A Sf := by
      rw [Finset.disjoint_left]
      intro x hxA hxS
      simp only [A, Sf, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxS
      exact hxA.2 hxS.2
    have hunion : A ∪ Sf = Nf := by
      ext x
      simp only [A, Sf, Nf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h3 : x ^ 3 = 1
        · exact Or.inr ⟨hx, h3⟩
        · exact Or.inl ⟨hx, h3⟩
    have hsum : A.card + Sf.card = Nf.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  refine ⟨hA_card, ?_⟩
  intro x hx
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨hxN, _⟩
  exact ⟨(hcube_mem ⟨x, hxN⟩).1, pow_card_eq_one_of_mem hN_card' hxN⟩

/-- Prove that if $\#G = 1785$ then $G$ is not simple. -/
theorem not_isSimpleGroup_of_card_eq_1785 (G : Type) [Group G]
    [Finite G] (h_card : Nat.card G = 1785) : ¬ IsSimpleGroup G := by
  classical
  intro hS
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype (Sylow 17 G) := Fintype.ofFinite _
  haveI : Fintype (Sylow 7 G) := Fintype.ofFinite _
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  -- Step 1: n_17 = 35
  obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow 17 G))
  obtain ⟨hP0_card, hP0_idx⟩ := card_sylow_and_index (p := 17) (k := 1) (m := 105) P0
    (by omega) (by norm_num)
  simp only [pow_one] at hP0_card
  have hn17_dvd : Nat.card (Sylow 17 G) ∣ 105 := hP0_idx ▸ P0.card_dvd_index
  have hn17_ne_one : Nat.card (Sylow 17 G) ≠ 1 := by
    intro h1
    have hnorm := normal_of_card_sylow_eq_one P0 h1
    rcases Subgroup.Normal.eq_bot_or_eq_top hnorm with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hP0_card; omega
    · rw [htop, Subgroup.card_top, h_card] at hP0_card; omega
  have hn17_eq : Nat.card (Sylow 17 G) = 35 :=
    sylow_num_105_17 hn17_dvd (card_sylow_modEq_one 17 G) hn17_ne_one
  -- Step 2: n_7 = 85
  obtain ⟨Q0⟩ := (inferInstance : Nonempty (Sylow 7 G))
  obtain ⟨hQ0_card, hQ0_idx⟩ := card_sylow_and_index (p := 7) (k := 1) (m := 255) Q0
    (by omega) (by norm_num)
  simp only [pow_one] at hQ0_card
  have hn7_dvd : Nat.card (Sylow 7 G) ∣ 255 := hQ0_idx ▸ Q0.card_dvd_index
  have hn7_ne_one : Nat.card (Sylow 7 G) ≠ 1 := by
    intro h1
    have hnorm := normal_of_card_sylow_eq_one Q0 h1
    rcases Subgroup.Normal.eq_bot_or_eq_top hnorm with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hQ0_card; omega
    · rw [htop, Subgroup.card_top, h_card] at hQ0_card; omega
  have hn7_ne_15 : Nat.card (Sylow 7 G) ≠ 15 := by
    intro h15
    have hN_ne_top : (Q0 : Subgroup G).normalizer ≠ ⊤ := by
      intro htop
      have hi := Sylow.card_eq_index_normalizer Q0
      rw [htop, Subgroup.index_top] at hi
      omega
    have hdvd : 1785 ∣ (15 : ℕ).factorial := by
      have h := card_dvd_index_factorial_of_simple (Q0 : Subgroup G).normalizer hN_ne_top
      rw [← Sylow.card_eq_index_normalizer Q0, h15, h_card] at h
      exact h
    have h17 : 17 ∣ (15 : ℕ).factorial := dvd_trans (by norm_num : 17 ∣ 1785) hdvd
    have hle := (Nat.Prime.dvd_factorial (by norm_num : Nat.Prime 17)).mp h17
    omega
  have hn7_eq : Nat.card (Sylow 7 G) = 85 :=
    sylow_num_255_7 hn7_dvd (card_sylow_modEq_one 7 G) hn7_ne_one hn7_ne_15
  -- Step 3: Count U1 = ⋃_{P : Sylow 17 G} {x ∈ N_G(P) | x^3 ≠ 1} (size 35 * 48 = 1680)
  let A : Sylow 17 G → Finset G := fun P =>
    Finset.univ.filter (fun x => x ∈ (P : Subgroup G).normalizer ∧ x ^ 3 ≠ 1)
  have hP_all : ∀ P : Sylow 17 G, Nat.card (P : Subgroup G) = 17 ∧
      Nat.card (P : Subgroup G).normalizer = 51 := by
    intro P
    obtain ⟨hPc, _⟩ := card_sylow_and_index (p := 17) (k := 1) (m := 105) P
      (by omega) (by norm_num)
    simp only [pow_one] at hPc
    have hmul := Subgroup.card_mul_index (P : Subgroup G).normalizer
    rw [← Sylow.card_eq_index_normalizer P, hn17_eq, h_card] at hmul
    exact ⟨hPc, by omega⟩
  have hA_props : ∀ P : Sylow 17 G, (A P).card = 48 ∧
      ∀ x ∈ A P, x ^ 3 ∈ (P : Subgroup G) ∧ x ^ 51 = 1 := fun P =>
    normalizer_51_structure P (hP_all P).1 (hP_all P).2
  have hA_disj : (Finset.univ : Finset (Sylow 17 G)).toSet.PairwiseDisjoint A := by
    intro P _ Q _ hPQ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    have hx3_ne : x ^ 3 ≠ 1 := (Finset.mem_filter.mp hxP).2.2
    have hx3P : x ^ 3 ∈ (P : Subgroup G) := ((hA_props P).2 x hxP).1
    have hx3Q : x ^ 3 ∈ (Q : Subgroup G) := ((hA_props Q).2 x hxQ).1
    have hinf := inf_eq_bot_of_prime_card (by norm_num : Nat.Prime 17)
      (hP_all P).1 (hP_all Q).1 (fun h => hPQ (Sylow.ext h))
    have hmem : x ^ 3 ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := ⟨hx3P, hx3Q⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    exact hx3_ne hmem
  let U1 : Finset G := Finset.univ.biUnion A
  have hU1_card : U1.card = 1680 := by
    rw [Finset.card_biUnion hA_disj]
    rw [Finset.sum_congr rfl (fun P _ => (hA_props P).1), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hn17_eq]
    norm_num
  -- Step 4: Count U2 = ⋃_{Q : Sylow 7 G} {x ∈ Q | x ≠ 1} (size 85 * 6 = 510)
  let B : Sylow 7 G → Finset G := fun Q =>
    Finset.univ.filter (fun x => x ∈ (Q : Subgroup G) ∧ x ≠ 1)
  have hQ_all : ∀ Q : Sylow 7 G, Nat.card (Q : Subgroup G) = 7 := by
    intro Q
    obtain ⟨hQc, _⟩ := card_sylow_and_index (p := 7) (k := 1) (m := 255) Q
      (by omega) (by norm_num)
    simpa using hQc
  have hB_card : ∀ Q : Sylow 7 G, (B Q).card = 6 := by
    intro Q
    let Qf : Finset G := Finset.univ.filter (fun x => x ∈ (Q : Subgroup G))
    have hQf_card : Qf.card = 7 := by
      have h1 : Qf.card = Fintype.card {x : G // x ∈ (Q : Subgroup G)} := by
        simpa [Qf] using (Fintype.card_subtype (fun x : G => x ∈ (Q : Subgroup G))).symm
      rw [h1, ← Nat.card_eq_fintype_card]
      exact hQ_all Q
    have hBeq : B Q = Qf.erase 1 := by
      ext x
      simp [B, Qf, and_comm]
    rw [hBeq, Finset.card_erase_of_mem (by simp [Qf, Q.one_mem]), hQf_card]
  have hB_disj : (Finset.univ : Finset (Sylow 7 G)).toSet.PairwiseDisjoint B := by
    intro Q1 _ Q2 _ hQ12
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    have hinf := inf_eq_bot_of_prime_card (by norm_num : Nat.Prime 7)
      (hQ_all Q1) (hQ_all Q2) (fun h => hQ12 (Sylow.ext h))
    have hmem : x ∈ (Q1 : Subgroup G) ⊓ (Q2 : Subgroup G) := ⟨hx1.1, hx2.1⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    exact hx1.2 hmem
  let U2 : Finset G := Finset.univ.biUnion B
  have hU2_card : U2.card = 510 := by
    rw [Finset.card_biUnion hB_disj]
    rw [Finset.sum_congr rfl (fun Q _ => hB_card Q), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hn7_eq]
    norm_num
  -- Step 5: U1 and U2 are disjoint
  have hU12_disj : Disjoint U1 U2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [U1, U2, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with ⟨P, hxP⟩
    rcases hx2 with ⟨Q, hxQ⟩
    have hx51 : x ^ 51 = 1 := ((hA_props P).2 x hxP).2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hxQ
    have hx7 : x ^ 7 = 1 := pow_card_eq_one_of_mem (hQ_all Q) hxQ.1
    have hx1' : x = 1 := by
      calc x = (x ^ 51) ^ 11 * ((x ^ 7) ^ 80)⁻¹ := by rw [← pow_mul, ← pow_mul]; group
        _ = 1 := by rw [hx51, hx7]; simp
    exact hxQ.2 hx1'
  -- Step 6: 1680 + 510 = 2190 ≤ 1785, contradiction!
  have hle : (U1 ∪ U2).card ≤ Fintype.card G := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hU12_disj, hU1_card, hU2_card,
    ← Nat.card_eq_fintype_card, h_card] at hle
  omega
