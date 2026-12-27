import Mathlib

namespace FateH2

private lemma normal_of_card_sylow_eq_one {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h1 : Nat.card (Sylow p G) = 1) (P : Sylow p G) : (P : Subgroup G).Normal := by
  have hidx : (P : Subgroup G).normalizer.index = 1 := by
    rw [← Sylow.card_eq_index_normalizer P, h1]
  exact Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp hidx)

private lemma card_sylow_ne_one_of_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (h1 : Nat.card P ≠ 1) (hG : Nat.card P ≠ Nat.card G) :
    Nat.card (Sylow p G) ≠ 1 := by
  intro hcard
  have hnorm : (P : Subgroup G).Normal := normal_of_card_sylow_eq_one hcard P
  rcases hnorm.eq_bot_or_eq_top with hbot | htop
  · apply h1
    have : Nat.card (P : Subgroup G) = Nat.card (⊥ : Subgroup G) := congrArg (fun H : Subgroup G => Nat.card H) hbot
    simpa using this
  · apply hG
    have h1 : Nat.card (P : Subgroup G) = Nat.card (⊤ : Subgroup G) :=
      congrArg (fun H : Subgroup G => Nat.card H) htop
    rw [h1]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv

private lemma card_sylow7 {G : Type} [Group G] [Finite G] (hG : Nat.card G = 56)
    (P : Sylow 7 G) : Nat.card P = 7 ∧ (P : Subgroup G).index = 8 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hmul : Nat.card P * (P : Subgroup G).index = 56 := by
    rw [Subgroup.card_mul_index, hG]
  have hndvd : ¬ 7 ∣ (P : Subgroup G).index := Sylow.not_dvd_index P
  match k with
  | 0 =>
    simp only [pow_zero] at hk
    rw [hk, one_mul] at hmul
    exact absurd ⟨8, by omega⟩ hndvd
  | 1 =>
    simp only [pow_one] at hk
    rw [hk] at hmul
    exact ⟨hk, by omega⟩
  | m + 2 =>
    have hdvd1 : 7 ^ 2 ∣ 7 ^ (m + 2) := pow_dvd_pow 7 (by omega)
    have hdvd2 : 7 ^ (m + 2) ∣ 56 := ⟨(P : Subgroup G).index, by rw [← hk, hmul]⟩
    have hdvd : 7 ^ 2 ∣ 56 := dvd_trans hdvd1 hdvd2
    norm_num at hdvd

private lemma card_sylow2 {G : Type} [Group G] [Finite G] (hG : Nat.card G = 56)
    (S : Sylow 2 G) : Nat.card S = 8 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp S.isPGroup'
  have hmul : Nat.card S * (S : Subgroup G).index = 56 := by
    rw [Subgroup.card_mul_index, hG]
  have hndvd : ¬ 2 ∣ (S : Subgroup G).index := Sylow.not_dvd_index S
  match k with
  | 0 =>
    simp only [pow_zero] at hk
    rw [hk, one_mul] at hmul
    exact absurd ⟨28, by omega⟩ hndvd
  | 1 =>
    simp only [pow_one] at hk
    rw [hk] at hmul
    exact absurd ⟨14, by omega⟩ hndvd
  | 2 =>
    rw [hk] at hmul
    exact absurd ⟨7, by omega⟩ hndvd
  | 3 =>
    simpa using hk
  | m + 4 =>
    have hdvd1 : 2 ^ 4 ∣ 2 ^ (m + 4) := pow_dvd_pow 2 (by omega)
    have hdvd2 : 2 ^ (m + 4) ∣ 56 := ⟨(S : Subgroup G).index, by rw [← hk, hmul]⟩
    have hdvd : 2 ^ 4 ∣ 56 := dvd_trans hdvd1 hdvd2
    norm_num at hdvd

private lemma card_orderOf_eq_prime_ge {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (p : ℕ) [Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card P = p) :
    Nat.card (Sylow p G) * (p - 1) ≤ (Finset.univ.filter (fun g : G => orderOf g = p)).card := by
  classical
  haveI : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
  let f : Sylow p G → Finset G := fun P =>
    (Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G))).erase 1
  have hf_card : ∀ P : Sylow p G, (f P).card = p - 1 := by
    intro P
    have h1 : (1 : G) ∈ Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G)) := by
      simp [Subgroup.one_mem]
    rw [Finset.card_erase_of_mem h1]
    have hcard : (Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G))).card = p := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hP P
    rw [hcard]
  have hf_sub : ∀ P : Sylow p G, ∀ g ∈ f P, orderOf g = p := by
    intro P g hg
    rw [Finset.mem_erase, Finset.mem_filter] at hg
    rcases hg with ⟨hg1, _, hgP⟩
    apply orderOf_eq_prime _ hg1
    have hpow : (⟨g, hgP⟩ : P) ^ Fintype.card P = 1 := pow_card_eq_one
    have hval : g ^ Fintype.card P = 1 := by
      have := congrArg Subtype.val hpow
      simpa using this
    rw [← Nat.card_eq_fintype_card, hP P] at hval
    exact hval
  have hf_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Sylow p G))) f := by
    intro P _ Q _ hPQ
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hgP hgQ
    have hord : orderOf g = p := hf_sub P g hgP
    rw [Finset.mem_erase, Finset.mem_filter] at hgP hgQ
    have hleP : Subgroup.zpowers g ≤ (P : Subgroup G) := Subgroup.zpowers_le.mpr hgP.2.2
    have hleQ : Subgroup.zpowers g ≤ (Q : Subgroup G) := Subgroup.zpowers_le.mpr hgQ.2.2
    have heqP : Subgroup.zpowers g = (P : Subgroup G) := by
      apply Subgroup.eq_of_le_of_card_ge hleP
      rw [hP P, Nat.card_zpowers, hord]
    have heqQ : Subgroup.zpowers g = (Q : Subgroup G) := by
      apply Subgroup.eq_of_le_of_card_ge hleQ
      rw [hP Q, Nat.card_zpowers, hord]
    exact hPQ (Sylow.ext (heqP.symm.trans heqQ))
  have hbi : (Finset.univ.biUnion f).card = Nat.card (Sylow p G) * (p - 1) := by
    rw [Finset.card_biUnion hf_disj]
    simp [hf_card, Nat.card_eq_fintype_card]
  rw [← hbi]
  apply Finset.card_le_card
  intro g hg
  rw [Finset.mem_biUnion] at hg
  rcases hg with ⟨P, _, hgP⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, hf_sub P g hgP⟩

end FateH2

/- Prove that if $\#G = 56$ then $G$ is not simple.-/
theorem not_isSimpleGroup_of_card_eq_56 {G : Type} [Group G] (hG : Nat.card G = 56) :
    ¬ IsSimpleGroup G := by
  classical
  intro hSimple
  haveI : Finite G := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hcardG : Fintype.card G = 56 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow 7 G))
  have hP₀ := FateH2.card_sylow7 hG P₀
  have hn7_dvd : Nat.card (Sylow 7 G) ∣ 8 := by
    rw [← hP₀.2]
    exact Sylow.card_dvd_index P₀
  have hn7_mod : Nat.card (Sylow 7 G) % 7 = 1 := by
    have hm := card_sylow_modEq_one (G := G) (p := 7)
    simpa [Nat.ModEq] using hm
  have hn7_ne1 : Nat.card (Sylow 7 G) ≠ 1 :=
    FateH2.card_sylow_ne_one_of_simple P₀ (by omega) (by omega)
  have hn7_le : Nat.card (Sylow 7 G) ≤ 8 := Nat.le_of_dvd (by norm_num) hn7_dvd
  have hn7_eq : Nat.card (Sylow 7 G) = 8 := by omega
  have hE7 : 48 ≤ (Finset.univ.filter (fun g : G => orderOf g = 7)).card := by
    have hge := FateH2.card_orderOf_eq_prime_ge (G := G) 7 (fun P => (FateH2.card_sylow7 hG P).1)
    rw [hn7_eq] at hge
    omega
  have hcompl : (Finset.univ.filter (fun g : G => orderOf g ≠ 7)).card ≤ 8 := by
    have hsum := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset G))
      (p := fun g : G => orderOf g = 7)
    rw [Finset.card_univ, hcardG] at hsum
    change (Finset.univ.filter (fun g : G => orderOf g = 7)).card +
      (Finset.univ.filter (fun g : G => orderOf g ≠ 7)).card = 56 at hsum
    omega
  have hS_eq : ∀ S : Sylow 2 G,
      Finset.univ.filter (fun g : G => g ∈ (S : Subgroup G)) =
        Finset.univ.filter (fun g : G => orderOf g ≠ 7) := by
    intro S
    have hsub : Finset.univ.filter (fun g : G => g ∈ (S : Subgroup G)) ⊆
        Finset.univ.filter (fun g : G => orderOf g ≠ 7) := by
      intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ g, ?_⟩
      intro hord
      have hpow : (⟨g, hg.2⟩ : S) ^ Fintype.card S = 1 := pow_card_eq_one
      have hval : g ^ 8 = 1 := by
        have h1 : g ^ Fintype.card S = 1 := by
          have := congrArg Subtype.val hpow
          simpa using this
        rw [← Nat.card_eq_fintype_card, FateH2.card_sylow2 hG S] at h1
        exact h1
      have hdvd : orderOf g ∣ 8 := orderOf_dvd_of_pow_eq_one hval
      rw [hord] at hdvd
      norm_num at hdvd
    have hScard : (Finset.univ.filter (fun g : G => g ∈ (S : Subgroup G))).card = 8 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact FateH2.card_sylow2 hG S
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hsubsing : Subsingleton (Sylow 2 G) := by
    refine ⟨fun S₁ S₂ => Sylow.ext (Subgroup.ext fun g => ?_)⟩
    have h12 : Finset.univ.filter (fun x : G => x ∈ (S₁ : Subgroup G)) =
        Finset.univ.filter (fun x : G => x ∈ (S₂ : Subgroup G)) :=
      (hS_eq S₁).trans (hS_eq S₂).symm
    have := Finset.ext_iff.mp h12 g
    simpa using this
  obtain ⟨S₀⟩ := (inferInstance : Nonempty (Sylow 2 G))
  have hn2_eq1 : Nat.card (Sylow 2 G) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsubsing, ⟨S₀⟩⟩
  have hS₀_card := FateH2.card_sylow2 hG S₀
  exact FateH2.card_sylow_ne_one_of_simple S₀ (by omega) (by omega) hn2_eq1
