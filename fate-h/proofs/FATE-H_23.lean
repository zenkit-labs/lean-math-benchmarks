import Mathlib

private lemma factorization_eq_of_pow_dvd {n p k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h1 : p ^ k ∣ n) (h2 : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  have hle : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp h1
  have hlt : ¬ k + 1 ≤ n.factorization p := fun h =>
    h2 ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

private lemma eq_27_of_dvd_81 {n : ℕ} (hdvd : n ∣ 3 ^ 4) (hmod : n ≡ 1 [MOD 13]) (hne1 : n ≠ 1) :
    n = 27 := by
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdvd
  rw [Nat.ModEq] at hmod
  match j with
  | 0 => exact (hne1 rfl).elim
  | 1 => norm_num at hmod
  | 2 => norm_num at hmod
  | 3 => norm_num
  | 4 => norm_num at hmod
  | _ + 5 => omega

private lemma mem_117_351_1053 {n : ℕ} (h9 : 9 ∣ n) (h13 : 13 ∣ n) (hdvd : n ∣ 1053) :
    n = 117 ∨ n = 351 ∨ n = 1053 := by
  have h117 : 117 ∣ n := by
    simpa using Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 13) h9 h13
  obtain ⟨m, rfl⟩ := h117
  have hm : m ∣ 3 ^ 2 := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 117)).mp hdvd
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hm
  match k with
  | 0 => left; norm_num
  | 1 => right; left; norm_num
  | 2 => right; right; norm_num
  | _ + 3 => omega

private lemma nine_dvd_of_pow_three_lt {d m : ℕ} (hd1 : 1 < d) (hdm : d < m)
    (hd : d ∣ 3 ^ 4) (hm : m ∣ 3 ^ 4) : 9 ∣ m := by
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hm
  have ha1 : 1 ≤ a := by
    by_contra h0
    have : a = 0 := by omega
    subst this; norm_num at hd1
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have hle : b ≤ a := by omega
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) hle
    omega
  have : 3 ^ 2 ∣ 3 ^ b := Nat.pow_dvd_pow 3 hb2
  simpa using this

private lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H ≤ K) (hc : Nat.card H = Nat.card K) : H = K := by
  haveI := Fintype.ofFinite G
  classical
  have hsub : (H : Set G).toFinset ⊆ (K : Set G).toFinset := by
    intro x hx
    simp only [Set.mem_toFinset, SetLike.mem_coe] at hx ⊢
    exact hHK hx
  have hcard : (H : Set G).toFinset.card = (K : Set G).toFinset.card := by
    simpa [Set.toFinset_card, Nat.card_eq_fintype_card] using hc
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  ext x
  simpa using Finset.ext_iff.mp heq x

private lemma subgroup_card_lt_of_lt {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H < K) : Nat.card H < Nat.card K := by
  have hdvd : Nat.card H ∣ Nat.card K := Subgroup.card_dvd_of_le hHK.le
  have hle : Nat.card H ≤ Nat.card K := Nat.le_of_dvd Nat.card_pos hdvd
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact hHK.ne (subgroup_eq_of_le_of_card_eq hHK.le heq)

private lemma subgroup_eq_bot_of_card_eq_one {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hc : Nat.card H = 1) : H = ⊥ :=
  (subgroup_eq_of_le_of_card_eq bot_le (by rw [Subgroup.card_bot, hc])).symm

private lemma lt_normalizer_inf_of_lt_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) {D : Subgroup G} (hDP : D < P.1) :
    D < D.normalizer ⊓ P.1 := by
  haveI : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  have hnc : NormalizerCondition P := normalizerCondition_of_isNilpotent
  let DP : Subgroup P := D.subgroupOf P.1
  have hDP_lt : DP < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [Subgroup.subgroupOf_eq_top] at htop
    exact hDP.not_le htop
  have hlt : DP < DP.normalizer := hnc DP hDP_lt
  have ⟨x, hxN, hxNot⟩ : ∃ x : P, x ∈ DP.normalizer ∧ x ∉ DP := by
    by_contra h
    push_neg at h
    exact hlt.not_le (fun x hx => h x hx)
  have hxG : (x : G) ∈ D.normalizer ⊓ P.1 := by
    refine ⟨?_, x.2⟩
    change (x : G) ∈ D.normalizer
    rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · intro hg
      have hgP : g ∈ P.1 := hDP.le hg
      exact (Subgroup.mem_normalizer_iff.mp hxN ⟨g, hgP⟩).mp hg
    · intro hg
      have hgP : (x : G) * g * (x : G)⁻¹ ∈ P.1 := hDP.le hg
      have hgP' : g ∈ P.1 := by
        have := P.1.mul_mem (P.1.mul_mem (P.1.inv_mem x.2) hgP) x.2
        simpa [mul_assoc] using this
      exact (Subgroup.mem_normalizer_iff.mp hxN ⟨g, hgP'⟩).mpr hg
  have hle : D ≤ D.normalizer ⊓ P.1 := le_inf Subgroup.le_normalizer hDP.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply hxNot
  change (x : G) ∈ D
  rw [heq]
  exact hxG

private lemma sylow3_card_1053 {G : Type} [Group G] [Finite G]
    (h_card : Nat.card G = 1053) [Fact (Nat.Prime 3)] (P : Sylow 3 G) :
    Nat.card (P : Subgroup G) = 81 ∧ (P : Subgroup G).index = 13 := by
  have h1053_3 : (1053 : ℕ).factorization 3 = 4 :=
    factorization_eq_of_pow_dvd (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hc : Nat.card (P : Subgroup G) = 81 := by
    rw [P.card_eq_multiplicity, h_card, h1053_3]; norm_num
  have hi : (P : Subgroup G).index = 13 := by
    have hm := (P : Subgroup G).card_mul_index
    rw [hc, h_card] at hm; omega
  exact ⟨hc, hi⟩

private lemma sylow13_card_1053 {G : Type} [Group G] [Finite G]
    (h_card : Nat.card G = 1053) [Fact (Nat.Prime 13)] (Q : Sylow 13 G) :
    Nat.card (Q : Subgroup G) = 13 ∧ (Q : Subgroup G).index = 81 := by
  have h1053_13 : (1053 : ℕ).factorization 13 = 1 :=
    factorization_eq_of_pow_dvd (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hc : Nat.card (Q : Subgroup G) = 13 := by
    rw [Q.card_eq_multiplicity, h_card, h1053_13]; norm_num
  have hi : (Q : Subgroup G).index = 81 := by
    have hm := (Q : Subgroup G).card_mul_index
    rw [hc, h_card] at hm; omega
  exact ⟨hc, hi⟩

private lemma not_normal_of_card_1053 {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (h_card : Nat.card G = 1053) {H : Subgroup G} (hN : H.Normal)
    (h1 : Nat.card H ≠ 1) (htop : Nat.card H ≠ 1053) : False := by
  rcases hN.eq_bot_or_eq_top with rfl | rfl
  · exact h1 Subgroup.card_bot
  · exact htop (by rw [Subgroup.card_top, h_card])

private lemma sylow_counts_of_simple_1053 {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (h_card : Nat.card G = 1053) [Fact (Nat.Prime 3)] [Fact (Nat.Prime 13)] :
    Nat.card (Sylow 3 G) = 13 ∧ Nat.card (Sylow 13 G) = 27 := by
  constructor
  · let P₀ : Sylow 3 G := default
    have ⟨hc, hi⟩ := sylow3_card_1053 h_card P₀
    have hdvd : Nat.card (Sylow 3 G) ∣ 13 := hi ▸ P₀.card_dvd_index
    have hne1 : Nat.card (Sylow 3 G) ≠ 1 := by
      intro h1
      have hni : (P₀ : Subgroup G).normalizer.index = 1 := by
        rw [← P₀.card_eq_index_normalizer, h1]
      have hN : (P₀ : Subgroup G).Normal :=
        Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp hni)
      exact not_normal_of_card_1053 h_card hN (by omega) (by omega)
    exact (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hdvd).resolve_left hne1
  · let Q₀ : Sylow 13 G := default
    have ⟨hc, hi⟩ := sylow13_card_1053 h_card Q₀
    have hdvd : Nat.card (Sylow 13 G) ∣ 3 ^ 4 := by
      have h81 : 3 ^ 4 = (Q₀ : Subgroup G).index := by rw [hi]; norm_num
      rw [h81]; exact Q₀.card_dvd_index
    have hmod : Nat.card (Sylow 13 G) ≡ 1 [MOD 13] := card_sylow_modEq_one 13 G
    have hne1 : Nat.card (Sylow 13 G) ≠ 1 := by
      intro h1
      have hni : (Q₀ : Subgroup G).normalizer.index = 1 := by
        rw [← Q₀.card_eq_index_normalizer, h1]
      have hN : (Q₀ : Subgroup G).Normal :=
        Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp hni)
      exact not_normal_of_card_1053 h_card hN (by omega) (by omega)
    exact eq_27_of_dvd_81 hdvd hmod hne1

private lemma exists_nontriv_inter_sylow3_1053 {G : Type} [Group G] [Finite G]
    (h_card : Nat.card G = 1053) [Fact (Nat.Prime 3)] [Fact (Nat.Prime 13)]
    (hn3 : Nat.card (Sylow 3 G) = 13) (hn13 : Nat.card (Sylow 13 G) = 27) :
    ∃ P Q : Sylow 3 G, P ≠ Q ∧ (P : Subgroup G) ⊓ Q ≠ ⊥ := by
  by_contra hall
  push_neg at hall
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype (Sylow 3 G) := Fintype.ofFinite (Sylow 3 G)
  haveI : Fintype (Sylow 13 G) := Fintype.ofFinite (Sylow 13 G)
  classical
  have hQ_gt : 1 < Fintype.card (Sylow 13 G) := by
    rw [← Nat.card_eq_fintype_card, hn13]; norm_num
  obtain ⟨Q₁, Q₂, hQ12⟩ := Fintype.one_lt_card_iff.mp hQ_gt
  have hQ1c := (sylow13_card_1053 h_card Q₁).1
  have hQ2c := (sylow13_card_1053 h_card Q₂).1
  have hQ12_inf : (Q₁ : Subgroup G) ⊓ Q₂ = ⊥ := by
    have hdvd : Nat.card ((Q₁ : Subgroup G) ⊓ Q₂ : Subgroup G) ∣ 13 := by
      have h0 := Subgroup.card_dvd_of_le (inf_le_left : (Q₁ : Subgroup G) ⊓ Q₂ ≤ Q₁)
      rw [hQ1c] at h0
      exact h0
    rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hdvd) with h1 | h13
    · exact subgroup_eq_bot_of_card_eq_one h1
    · exfalso
      have hle1 : (Q₁ : Subgroup G) ⊓ Q₂ = Q₁ :=
        subgroup_eq_of_le_of_card_eq inf_le_left (by omega)
      have h12 : (Q₁ : Subgroup G) ≤ Q₂ := hle1 ▸ inf_le_right
      exact hQ12 (Sylow.ext (subgroup_eq_of_le_of_card_eq h12 (by omega)))
  have hPQ_inf : ∀ (P : Sylow 3 G) (Q : Sylow 13 G), (P : Subgroup G) ⊓ Q = ⊥ := fun P Q =>
    disjoint_iff.mp (IsPGroup.disjoint_of_ne 3 13 (by decide) P.1 Q.1 P.isPGroup' Q.isPGroup')
  let sP : Sylow 3 G → Finset G := fun P => ((P : Subgroup G) : Set G).toFinset.erase 1
  let sQ₁ : Finset G := ((Q₁ : Subgroup G) : Set G).toFinset.erase 1
  let sQ₂ : Finset G := ((Q₂ : Subgroup G) : Set G).toFinset.erase 1
  have hsP_card : ∀ P : Sylow 3 G, (sP P).card = 80 := by
    intro P
    have h1 : (1 : G) ∈ ((P : Subgroup G) : Set G).toFinset := Set.mem_toFinset.mpr P.1.one_mem
    rw [Finset.card_erase_of_mem h1, Set.toFinset_card]
    change Fintype.card (P : Subgroup G) - 1 = 80
    rw [← Nat.card_eq_fintype_card, (sylow3_card_1053 h_card P).1]
  have hsQ1_card : sQ₁.card = 12 := by
    have h1 : (1 : G) ∈ ((Q₁ : Subgroup G) : Set G).toFinset := Set.mem_toFinset.mpr Q₁.1.one_mem
    rw [Finset.card_erase_of_mem h1, Set.toFinset_card]
    change Fintype.card (Q₁ : Subgroup G) - 1 = 12
    rw [← Nat.card_eq_fintype_card, hQ1c]
  have hsQ2_card : sQ₂.card = 12 := by
    have h1 : (1 : G) ∈ ((Q₂ : Subgroup G) : Set G).toFinset := Set.mem_toFinset.mpr Q₂.1.one_mem
    rw [Finset.card_erase_of_mem h1, Set.toFinset_card]
    change Fintype.card (Q₂ : Subgroup G) - 1 = 12
    rw [← Nat.card_eq_fintype_card, hQ2c]
  let U₃ : Finset G := Finset.univ.biUnion sP
  have hU3_card : U₃.card = 1040 := by
    rw [Finset.card_biUnion]
    · simp [hsP_card, ← Nat.card_eq_fintype_card, hn3]
    · intro P₁ _ P₂ _ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [sP, Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe] at hx1 hx2
      have hmem : x ∈ (P₁ : Subgroup G) ⊓ P₂ := ⟨hx1.2, hx2.2⟩
      rw [hall P₁ P₂ hne, Subgroup.mem_bot] at hmem
      exact hx1.1 hmem
  have hdisj_U3_Q1 : Disjoint U₃ sQ₁ := by
    rw [Finset.disjoint_left]
    intro x hxU hxQ
    simp only [U₃, Finset.mem_biUnion, Finset.mem_univ, true_and, sP, sQ₁,
      Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe] at hxU hxQ
    obtain ⟨P, hne1, hxP⟩ := hxU
    have hmem : x ∈ (P : Subgroup G) ⊓ Q₁ := ⟨hxP, hxQ.2⟩
    rw [hPQ_inf P Q₁, Subgroup.mem_bot] at hmem
    exact hne1 hmem
  have hdisj_U3_Q2 : Disjoint U₃ sQ₂ := by
    rw [Finset.disjoint_left]
    intro x hxU hxQ
    simp only [U₃, Finset.mem_biUnion, Finset.mem_univ, true_and, sP, sQ₂,
      Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe] at hxU hxQ
    obtain ⟨P, hne1, hxP⟩ := hxU
    have hmem : x ∈ (P : Subgroup G) ⊓ Q₂ := ⟨hxP, hxQ.2⟩
    rw [hPQ_inf P Q₂, Subgroup.mem_bot] at hmem
    exact hne1 hmem
  have hdisj_Q1_Q2 : Disjoint sQ₁ sQ₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [sQ₁, sQ₂, Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe] at hx1 hx2
    have hmem : x ∈ (Q₁ : Subgroup G) ⊓ Q₂ := ⟨hx1.2, hx2.2⟩
    rw [hQ12_inf, Subgroup.mem_bot] at hmem
    exact hx1.1 hmem
  have htot : (U₃ ∪ sQ₁ ∪ sQ₂).card = 1064 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_U3_Q2, hdisj_Q1_Q2⟩),
      Finset.card_union_of_disjoint hdisj_U3_Q1, hU3_card, hsQ1_card, hsQ2_card]
  have hle : (U₃ ∪ sQ₁ ∪ sQ₂).card ≤ Fintype.card G := Finset.card_le_univ _
  rw [htot, ← Nat.card_eq_fintype_card, h_card] at hle
  omega

private lemma case_card_117 {G : Type} [Group G] [Finite G]
    (h_card : Nat.card G = 1053) [Fact (Nat.Prime 13)]
    (hn13 : Nat.card (Sylow 13 G) = 27) (N : Subgroup G) (hN117 : Nat.card N = 117) : False := by
  have h117_13 : (117 : ℕ).factorization 13 = 1 :=
    factorization_eq_of_pow_dvd (by decide) (by norm_num) (by norm_num) (by norm_num)
  let T₀ : Sylow 13 N := default
  have hT0_card : Nat.card (T₀ : Subgroup N) = 13 := by
    rw [T₀.card_eq_multiplicity, hN117, h117_13]; norm_num
  have hT0_idx : (T₀ : Subgroup N).index = 9 := by
    have := (T₀ : Subgroup N).card_mul_index
    rw [hT0_card, hN117] at this; omega
  have hn13N_dvd : Nat.card (Sylow 13 N) ∣ 9 := hT0_idx ▸ T₀.card_dvd_index
  have hn13N_mod : Nat.card (Sylow 13 N) ≡ 1 [MOD 13] := card_sylow_modEq_one 13 N
  have hn13N_le : Nat.card (Sylow 13 N) ≤ 9 := Nat.le_of_dvd (by norm_num) hn13N_dvd
  have hn13N_eq1 : Nat.card (Sylow 13 N) = 1 := by
    rw [Nat.ModEq] at hn13N_mod; omega
  have hT0_norm : (T₀ : Subgroup N).Normal := by
    have hi : (T₀ : Subgroup N).normalizer.index = 1 := by
      rw [← T₀.card_eq_index_normalizer, hn13N_eq1]
    exact Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp hi)
  let T : Subgroup G := T₀.1.map N.subtype
  have hT_card : Nat.card T = 13 := by
    rw [← hT0_card]
    exact Nat.card_congr (Subgroup.equivMapOfInjective T₀.1 N.subtype N.subtype_injective).toEquiv.symm
  have hT_idx : T.index = 81 := by
    have := T.card_mul_index
    rw [hT_card, h_card] at this; omega
  have hTp : IsPGroup 13 T := T₀.isPGroup'.map N.subtype
  let Q_T : Sylow 13 G := hTp.toSylow (by rw [hT_idx]; decide)
  have hN_le_norm : N ≤ (Q_T : Subgroup G).normalizer := by
    intro n hn
    rw [Subgroup.mem_normalizer_iff]
    intro g
    change g ∈ T ↔ n * g * n⁻¹ ∈ T
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨n, hn⟩ * t * ⟨n, hn⟩⁻¹, hT0_norm.conj_mem t ht ⟨n, hn⟩, rfl⟩
    · rintro ⟨t, ht, htg⟩
      refine ⟨⟨n, hn⟩⁻¹ * t * ⟨n, hn⟩, ?_, ?_⟩
      · have := hT0_norm.conj_mem t ht ⟨n, hn⟩⁻¹
        simpa using this
      · change (t : G) = n * g * n⁻¹ at htg
        change n⁻¹ * (t : G) * n = g
        rw [htg]
        simp [mul_assoc]
  have hN_le_card : Nat.card N ≤ Nat.card (Q_T : Subgroup G).normalizer :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hN_le_norm)
  have hQT_norm_card : Nat.card (Q_T : Subgroup G).normalizer = 39 := by
    have hidx : (Q_T : Subgroup G).normalizer.index = 27 := by
      rw [← Q_T.card_eq_index_normalizer, hn13]
    have hm2 := (Q_T : Subgroup G).normalizer.card_mul_index
    rw [hidx, h_card] at hm2; omega
  omega

private lemma case_card_351 {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (h_card : Nat.card G = 1053) (N : Subgroup G) (hN351 : Nat.card N = 351) : False := by
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  classical
  have hN_idx : N.index = 3 := by
    have := N.card_mul_index
    rw [hN351, h_card] at this; omega
  let φ : G →* Equiv.Perm (G ⧸ N) := MulAction.toPermHom G (G ⧸ N)
  rcases (MonoidHom.normal_ker φ).eq_bot_or_eq_top with hbot | htop
  · have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
    have hle : Fintype.card G ≤ Fintype.card (Equiv.Perm (G ⧸ N)) :=
      Fintype.card_le_of_injective φ hinj
    rw [Fintype.card_perm, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h_card] at hle
    change 1053 ≤ N.index.factorial at hle
    rw [hN_idx] at hle
    exact absurd hle (by decide)
  · have hle : (⊤ : Subgroup G) ≤ N := by
      rw [← htop, ← Subgroup.normalCore_eq_ker]
      exact N.normalCore_le
    have htopN : N = ⊤ := top_unique hle
    rw [htopN, Subgroup.card_top, h_card] at hN351
    omega

/-- Prove that if $\#G = 1053$ then $G$ is not simple. -/
theorem not_isSimpleGroup_of_card_eq_1053 (G : Type) [Group G]
    [Finite G] (h_card : Nat.card G = 1053) : ¬ IsSimpleGroup G := by
  intro hsimple
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  haveI : Fintype (Sylow 3 G) := Fintype.ofFinite (Sylow 3 G)
  classical
  obtain ⟨hn3, hn13⟩ := sylow_counts_of_simple_1053 h_card
  obtain ⟨P₀, Q₀, hP0Q0, hP0Q0_ne⟩ := exists_nontriv_inter_sylow3_1053 h_card hn3 hn13
  let pairs : Finset (Sylow 3 G × Sylow 3 G) := Finset.univ.filter (fun pq => pq.1 ≠ pq.2)
  have hpairs_ne : pairs.Nonempty := ⟨(P₀, Q₀), by simp [pairs, hP0Q0]⟩
  obtain ⟨⟨P, Q⟩, hPQ_mem, hmax⟩ :=
    Finset.exists_max_image pairs (fun pq => Nat.card ((pq.1 : Subgroup G) ⊓ pq.2 : Subgroup G)) hpairs_ne
  have hPQ : P ≠ Q := (Finset.mem_filter.mp hPQ_mem).2
  set D : Subgroup G := (P : Subgroup G) ⊓ Q
  have hD_gt1 : 1 < Nat.card D := by
    have h0 : (P₀, Q₀) ∈ pairs := by simp [pairs, hP0Q0]
    have hle := hmax (P₀, Q₀) h0
    dsimp only at hle
    have hpos : 0 < Nat.card ((P₀ : Subgroup G) ⊓ Q₀ : Subgroup G) := Nat.card_pos
    have hne1 : Nat.card ((P₀ : Subgroup G) ⊓ Q₀ : Subgroup G) ≠ 1 := fun h1 =>
      hP0Q0_ne (subgroup_eq_bot_of_card_eq_one h1)
    omega
  have hPc := (sylow3_card_1053 h_card P).1
  have hQc := (sylow3_card_1053 h_card Q).1
  have hD_lt_P : D < P.1 := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hle : (P : Subgroup G) ≤ Q := heq ▸ inf_le_right
    exact hPQ (Sylow.ext (subgroup_eq_of_le_of_card_eq hle (by omega)))
  have hD_lt_Q : D < Q.1 := by
    refine lt_of_le_of_ne inf_le_right ?_
    intro heq
    have hle : (Q : Subgroup G) ≤ P := heq ▸ inf_le_left
    exact hPQ.symm (Sylow.ext (subgroup_eq_of_le_of_card_eq hle (by omega)))
  set N : Subgroup G := D.normalizer
  have hD_lt_NP : D < N ⊓ P.1 := lt_normalizer_inf_of_lt_sylow P hD_lt_P
  have hD_lt_NQ : D < N ⊓ Q.1 := lt_normalizer_inf_of_lt_sylow Q hD_lt_Q
  have hcard_D_lt_NP : Nat.card D < Nat.card (N ⊓ P.1 : Subgroup G) :=
    subgroup_card_lt_of_lt hD_lt_NP
  have hcard_D_lt_NQ : Nat.card D < Nat.card (N ⊓ Q.1 : Subgroup G) :=
    subgroup_card_lt_of_lt hD_lt_NQ
  have h9_dvd_N : 9 ∣ Nat.card N := by
    have hD_dvd : Nat.card D ∣ 3 ^ 4 := by
      have h81 : 3 ^ 4 = Nat.card (P : Subgroup G) := by rw [hPc]; norm_num
      rw [h81]; exact Subgroup.card_dvd_of_le inf_le_left
    have hNP_dvd : Nat.card (N ⊓ P.1 : Subgroup G) ∣ 3 ^ 4 := by
      have h81 : 3 ^ 4 = Nat.card (P : Subgroup G) := by rw [hPc]; norm_num
      rw [h81]; exact Subgroup.card_dvd_of_le inf_le_right
    exact dvd_trans (nine_dvd_of_pow_three_lt hD_gt1 hcard_D_lt_NP hD_dvd hNP_dvd)
      (Subgroup.card_dvd_of_le inf_le_left)
  have hn3N_ne1 : Nat.card (Sylow 3 N) ≠ 1 := by
    intro h1
    haveI : Subsingleton (Sylow 3 N) := (Nat.card_eq_one_iff_unique.mp h1).1
    let NP_N : Subgroup N := (N ⊓ P.1).subgroupOf N
    let NQ_N : Subgroup N := (N ⊓ Q.1).subgroupOf N
    have hNP_p : IsPGroup 3 NP_N :=
      P.isPGroup'.of_injective
        (MonoidHom.mk' (fun x : NP_N => (⟨(x.1 : G), x.2.2⟩ : P)) (fun _ _ => rfl))
        (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : P => (z : G)) h)))
    have hNQ_p : IsPGroup 3 NQ_N :=
      Q.isPGroup'.of_injective
        (MonoidHom.mk' (fun x : NQ_N => (⟨(x.1 : G), x.2.2⟩ : Q)) (fun _ _ => rfl))
        (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : Q => (z : G)) h)))
    obtain ⟨S₁, hS1⟩ := hNP_p.exists_le_sylow
    obtain ⟨S₂, hS2⟩ := hNQ_p.exists_le_sylow
    have hS12 : S₁ = S₂ := Subsingleton.elim S₁ S₂
    rw [← hS12] at hS2
    let S : Subgroup G := S₁.1.map N.subtype
    obtain ⟨R, hSR⟩ := (S₁.isPGroup'.map N.subtype).exists_le_sylow
    have hNP_le_R : N ⊓ P.1 ≤ R.1 := fun x hx => hSR ⟨⟨x, hx.1⟩, hS1 hx, rfl⟩
    have hNQ_le_R : N ⊓ Q.1 ≤ R.1 := fun x hx => hSR ⟨⟨x, hx.1⟩, hS2 hx, rfl⟩
    have hPR : P = R := by
      by_contra hne
      have hle := hmax (P, R) (by simp [pairs, hne])
      dsimp only at hle
      have hle2 : Nat.card (N ⊓ P.1 : Subgroup G) ≤ Nat.card ((P : Subgroup G) ⊓ R : Subgroup G) :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le (le_inf inf_le_right hNP_le_R))
      omega
    have hQR : Q = R := by
      by_contra hne
      have hle := hmax (Q, R) (by simp [pairs, hne])
      dsimp only at hle
      have hle2 : Nat.card (N ⊓ Q.1 : Subgroup G) ≤ Nat.card ((Q : Subgroup G) ⊓ R : Subgroup G) :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le (le_inf inf_le_right hNQ_le_R))
      omega
    exact hPQ (hPR.trans hQR.symm)
  have h13_dvd_N : 13 ∣ Nat.card N := by
    let S₀ : Sylow 3 N := default
    have hdvd_idx : Nat.card (Sylow 3 N) ∣ S₀.1.index := S₀.card_dvd_index
    have hdvd_N : Nat.card (Sylow 3 N) ∣ Nat.card N :=
      dvd_trans hdvd_idx (Dvd.intro_left (Nat.card S₀.1) S₀.1.card_mul_index)
    have hdvd_1053 : Nat.card (Sylow 3 N) ∣ 3 ^ 4 * 13 := by
      have h1053 : 3 ^ 4 * 13 = Nat.card G := by rw [h_card]; norm_num
      rw [h1053]; exact dvd_trans hdvd_N N.card_subgroup_dvd_card
    have hnot3 : ¬ 3 ∣ Nat.card (Sylow 3 N) := not_dvd_card_sylow 3 N
    have hcop : Nat.Coprime (Nat.card (Sylow 3 N)) (3 ^ 4) :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnot3).symm.pow_right 4
    have hdvd_13 : Nat.card (Sylow 3 N) ∣ 13 := hcop.dvd_of_dvd_mul_left hdvd_1053
    have h13 : Nat.card (Sylow 3 N) = 13 :=
      (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hdvd_13).resolve_left hn3N_ne1
    rw [← h13]; exact hdvd_N
  have hN_dvd : Nat.card N ∣ 1053 := h_card ▸ N.card_subgroup_dvd_card
  rcases mem_117_351_1053 h9_dvd_N h13_dvd_N hN_dvd with h117 | h351 | h1053
  · exact case_card_117 h_card hn13 N h117
  · exact case_card_351 h_card N h351
  · have hN_idx : N.index = 1 := by
      have := N.card_mul_index
      rw [h1053, h_card] at this; omega
    have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp hN_idx)
    have hD_lt_81 : Nat.card D < 81 := hPc ▸ subgroup_card_lt_of_lt hD_lt_P
    exact not_normal_of_card_1053 h_card hD_norm (by omega) (by omega)
