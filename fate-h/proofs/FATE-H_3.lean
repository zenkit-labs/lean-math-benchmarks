import Mathlib

namespace FateH3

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

private lemma card_sylow_of_prime_exact {G : Type} [Group G] [Finite G]
    {p N : ℕ} [Fact p.Prime] (hG : Nat.card G = N)
    (hdvd : p ∣ N) (hndvd2 : ¬ p ^ 2 ∣ N) (P : Sylow p G) :
    Nat.card P = p ∧ (P : Subgroup G).index = N / p := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hmul : Nat.card P * (P : Subgroup G).index = N := by
    rw [Subgroup.card_mul_index, hG]
  have hndvd : ¬ p ∣ (P : Subgroup G).index := Sylow.not_dvd_index P
  match k with
  | 0 =>
    simp only [pow_zero] at hk
    rw [hk, one_mul] at hmul
    rw [hmul] at hndvd
    exact absurd hdvd hndvd
  | 1 =>
    simp only [pow_one] at hk
    refine ⟨hk, ?_⟩
    rw [hk] at hmul
    have hp : 0 < p := (Fact.out : p.Prime).pos
    exact Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hp) hmul
  | m + 2 =>
    have hdvd1 : p ^ 2 ∣ p ^ (m + 2) := pow_dvd_pow p (by omega)
    have hdvd2 : p ^ (m + 2) ∣ N := ⟨(P : Subgroup G).index, by rw [← hk, hmul]⟩
    exact absurd (dvd_trans hdvd1 hdvd2) hndvd2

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

end FateH3

/- Prove that if $\#G = 3393$ then $G$ is not simple. -/
theorem not_isSimpleGroup_of_card_eq_3393 {G : Type} [Group G] (h : Nat.card G = 3393) : ¬ IsSimpleGroup G := by
  classical
  intro hSimple
  haveI : Finite G := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hcardG : Fintype.card G = 3393 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨P29⟩ := (inferInstance : Nonempty (Sylow 29 G))
  obtain ⟨P13⟩ := (inferInstance : Nonempty (Sylow 13 G))
  have h29 := FateH3.card_sylow_of_prime_exact h (by norm_num) (by norm_num) P29
  have h13 := FateH3.card_sylow_of_prime_exact h (by norm_num) (by norm_num) P13
  have hn29_dvd : Nat.card (Sylow 29 G) ∣ 117 := by
    have hidx : (P29 : Subgroup G).index = 117 := by simpa using h29.2
    rw [← hidx]
    exact Sylow.card_dvd_index P29
  have hn29_mod : Nat.card (Sylow 29 G) % 29 = 1 := by
    have hm := card_sylow_modEq_one (G := G) (p := 29)
    simpa [Nat.ModEq] using hm
  have hn29_ne1 : Nat.card (Sylow 29 G) ≠ 1 :=
    FateH3.card_sylow_ne_one_of_simple P29 (by omega) (by omega)
  have hn29_le : Nat.card (Sylow 29 G) ≤ 117 := Nat.le_of_dvd (by norm_num) hn29_dvd
  have hn29_eq : Nat.card (Sylow 29 G) = 117 := by
    have hcases : Nat.card (Sylow 29 G) = 30 ∨ Nat.card (Sylow 29 G) = 59 ∨
        Nat.card (Sylow 29 G) = 88 ∨ Nat.card (Sylow 29 G) = 117 := by omega
    rcases hcases with h30 | h59 | h88 | h117
    · rw [h30] at hn29_dvd; norm_num at hn29_dvd
    · rw [h59] at hn29_dvd; norm_num at hn29_dvd
    · rw [h88] at hn29_dvd; norm_num at hn29_dvd
    · exact h117
  have hn13_mod : Nat.card (Sylow 13 G) % 13 = 1 := by
    have hm := card_sylow_modEq_one (G := G) (p := 13)
    simpa [Nat.ModEq] using hm
  have hn13_ne1 : Nat.card (Sylow 13 G) ≠ 1 :=
    FateH3.card_sylow_ne_one_of_simple P13 (by omega) (by omega)
  have hn13_ge : 14 ≤ Nat.card (Sylow 13 G) := by omega
  let E29 := Finset.univ.filter (fun g : G => orderOf g = 29)
  let E13 := Finset.univ.filter (fun g : G => orderOf g = 13)
  have hE29 : 3276 ≤ E29.card := by
    have hge := FateH3.card_orderOf_eq_prime_ge (G := G) 29
      (fun P => (FateH3.card_sylow_of_prime_exact h (by norm_num) (by norm_num) P).1)
    rw [hn29_eq] at hge
    simpa [E29] using hge
  have hE13 : 168 ≤ E13.card := by
    have hge := FateH3.card_orderOf_eq_prime_ge (G := G) 13
      (fun P => (FateH3.card_sylow_of_prime_exact h (by norm_num) (by norm_num) P).1)
    have : 168 ≤ Nat.card (Sylow 13 G) * (13 - 1) := by omega
    exact le_trans this hge
  have hdisj : Disjoint E29 E13 := by
    rw [Finset.disjoint_left]
    intro g hg29 hg13
    rw [Finset.mem_filter] at hg29 hg13
    omega
  have hunion : (E29 ∪ E13).card ≤ 3393 := by
    calc
      (E29 ∪ E13).card ≤ (Finset.univ : Finset G).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 3393 := by rw [Finset.card_univ, hcardG]
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  omega
