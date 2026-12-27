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

/-- Prove that if $\#G = 396$ then $G$ is not simple. -/
theorem not_isSimpleGroup_of_card_eq_396 (G : Type) [Group G]
    [Finite G] (h_card : Nat.card G = 396) : ¬ IsSimpleGroup G := by
  classical
  intro hS
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  -- Step 1: Sylow 11-subgroup P has |P| = 11 and n_11 = 12
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 11 G))
  obtain ⟨hP_card, hP_idx⟩ := card_sylow_and_index (p := 11) (k := 1) (m := 36) P
    (by omega) (by norm_num)
  simp only [pow_one] at hP_card
  have hn11_dvd : Nat.card (Sylow 11 G) ∣ 36 := by
    rw [← hP_idx]
    exact P.card_dvd_index
  have hn11_mod : Nat.card (Sylow 11 G) ≡ 1 [MOD 11] := card_sylow_modEq_one 11 G
  have hn11_ne_one : Nat.card (Sylow 11 G) ≠ 1 := by
    intro h1
    have hnorm : (P : Subgroup G).Normal := normal_of_card_sylow_eq_one P h1
    rcases Subgroup.Normal.eq_bot_or_eq_top hnorm with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hP_card; omega
    · rw [htop, Subgroup.card_top, h_card] at hP_card; omega
  have hn11_eq : Nat.card (Sylow 11 G) = 12 := by
    have hle : Nat.card (Sylow 11 G) ≤ 36 := Nat.le_of_dvd (by norm_num) hn11_dvd
    have hmod : Nat.card (Sylow 11 G) % 11 = 1 := hn11_mod
    have hpos : 0 < Nat.card (Sylow 11 G) := Nat.pos_of_dvd_of_pos hn11_dvd (by norm_num)
    interval_cases h : Nat.card (Sylow 11 G) <;> omega
  -- Step 2: Normalizer N = N_G(P) has order 33
  let N : Subgroup G := (P : Subgroup G).normalizer
  have hN_idx : N.index = 12 := by
    rw [← Sylow.card_eq_index_normalizer P, hn11_eq]
  have hN_card : Nat.card N = 33 := by
    have hmul := Subgroup.card_mul_index N
    rw [hN_idx, h_card] at hmul
    omega
  -- Step 3: Inside N (order 33), Sylow 3-subgroup S is unique hence normal
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow 3 N))
  obtain ⟨hS_card, hS_idx⟩ := card_sylow_and_index (p := 3) (k := 1) (m := 11) S
    (by omega) (by norm_num)
  simp only [pow_one] at hS_card
  have hn3N_dvd : Nat.card (Sylow 3 N) ∣ 11 := by
    rw [← hS_idx]
    exact S.card_dvd_index
  have hn3N_mod : Nat.card (Sylow 3 N) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 N
  have hn3N_eq : Nat.card (Sylow 3 N) = 1 := by
    have hle : Nat.card (Sylow 3 N) ≤ 11 := Nat.le_of_dvd (by norm_num) hn3N_dvd
    have hmod : Nat.card (Sylow 3 N) % 3 = 1 := hn3N_mod
    have hpos : 0 < Nat.card (Sylow 3 N) := Nat.pos_of_dvd_of_pos hn3N_dvd (by norm_num)
    interval_cases h : Nat.card (Sylow 3 N) <;> omega
  have hS_norm : (S : Subgroup N).Normal := normal_of_card_sylow_eq_one S hn3N_eq
  -- Map S into G; it is a 3-subgroup of G of order 3
  let SG : Subgroup G := (S : Subgroup N).map N.subtype
  have hSG_card : Nat.card SG = 3 := by
    rw [← hS_card]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun a : (S : Subgroup N) => (⟨a.1.1, a.1, a.2, rfl⟩ : SG))
      ⟨fun ⟨⟨a, haN⟩, haS⟩ ⟨⟨b, hbN⟩, hbS⟩ h => by
         simp only [Subtype.mk.injEq] at h
         subst h; rfl,
       fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩)).symm
  -- Step 4: Every element of SG commutes with every element of P
  haveI : Fintype (S : Subgroup N) := Fintype.ofFinite _
  haveI : Fintype (P : Subgroup G) := Fintype.ofFinite _
  have hcomm : ∀ x ∈ SG, ∀ y ∈ (P : Subgroup G), x * y = y * x := by
    intro x hx y hy
    rcases hx with ⟨sx, hsx, rfl⟩
    have hyN : y ∈ N := Subgroup.le_normalizer hy
    let sy : N := ⟨y, hyN⟩
    have hcomm_N : sx * sy * sx⁻¹ * sy⁻¹ = 1 := by
      have h_in_S : sx * sy * sx⁻¹ * sy⁻¹ ∈ (S : Subgroup N) := by
        have h1 : sy * sx⁻¹ * sy⁻¹ ∈ (S : Subgroup N) := hS_norm.conj_mem sx⁻¹ (S.inv_mem hsx) sy
        have h2 : sx * (sy * sx⁻¹ * sy⁻¹) ∈ (S : Subgroup N) := S.mul_mem hsx h1
        simpa [mul_assoc] using h2
      have h_in_P : (sx * sy * sx⁻¹ * sy⁻¹ : N).1 ∈ (P : Subgroup G) := by
        have h1 : sx.1 * y * sx.1⁻¹ ∈ (P : Subgroup G) :=
          (Subgroup.mem_normalizer_iff.mp sx.2 y).mp hy
        have h2 : (sx.1 * y * sx.1⁻¹) * y⁻¹ ∈ (P : Subgroup G) := P.mul_mem h1 (P.inv_mem hy)
        simpa [sy, mul_assoc] using h2
      let c : N := sx * sy * sx⁻¹ * sy⁻¹
      have hc3 : c ^ 3 = 1 := by
        have h := pow_card_eq_one (x := (⟨c, h_in_S⟩ : (S : Subgroup N)))
        rw [← Nat.card_eq_fintype_card, hS_card] at h
        exact congrArg Subtype.val h
      have hc11 : c.1 ^ 11 = 1 := by
        have h := pow_card_eq_one (x := (⟨c.1, h_in_P⟩ : (P : Subgroup G)))
        rw [← Nat.card_eq_fintype_card, hP_card] at h
        exact congrArg Subtype.val h
      have hc3_val : c.1 ^ 3 = 1 := by
        have hval := congrArg Subtype.val hc3
        simpa using hval
      have hc1 : c.1 = 1 := by
        calc c.1 = c.1 ^ 12 * (c.1 ^ 11)⁻¹ := by group
          _ = (c.1 ^ 3) ^ 4 * (c.1 ^ 11)⁻¹ := by rw [← pow_mul]
          _ = 1 := by rw [hc3_val, hc11]; simp
      exact Subtype.ext hc1
    have hval := congrArg Subtype.val hcomm_N
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, OneMemClass.coe_one, sy] at hval
    calc sx.1 * y = (sx.1 * y * sx.1⁻¹ * y⁻¹) * (y * sx.1) := by group
      _ = 1 * (y * sx.1) := by rw [hval]
      _ = y * sx.1 := one_mul _
  -- Step 5: Embed SG (a 3-group) into a Sylow 3-subgroup Q of G (order 9, hence abelian)
  have hSG_p : IsPGroup 3 SG := IsPGroup.of_card (by rw [hSG_card, pow_one])
  obtain ⟨Q, hSG_le_Q⟩ := hSG_p.exists_le_sylow
  obtain ⟨hQ_card, _⟩ := card_sylow_and_index (p := 3) (k := 2) (m := 44) Q
    (by omega) (by norm_num)
  have hQ_comm : ∀ a b : (Q : Subgroup G), a * b = b * a :=
    IsPGroup.commutative_of_card_eq_prime_sq (p := 3) hQ_card
  -- Step 6: Pick a nontrivial x ∈ SG; its centralizer C contains both P and Q
  have hSG_nontriv : ∃ x ∈ SG, x ≠ 1 := by
    by_contra h
    push_neg at h
    have hbot : SG = ⊥ := by
      ext g
      simp only [Subgroup.mem_bot]
      exact ⟨fun hg => h g hg, fun hg => hg ▸ SG.one_mem⟩
    rw [hbot, Subgroup.card_bot] at hSG_card
    omega
  obtain ⟨x, hxSG, hx1⟩ := hSG_nontriv
  let C : Subgroup G := Subgroup.centralizer {x}
  have hP_le_C : (P : Subgroup G) ≤ C := by
    intro y hy
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact hcomm x hxSG y hy
  have hQ_le_C : (Q : Subgroup G) ≤ C := by
    intro y hy
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    have hval := congrArg Subtype.val (hQ_comm ⟨x, hSG_le_Q hxSG⟩ ⟨y, hy⟩)
    simpa using hval
  -- Step 7: 99 ∣ |C|, so C.index ≤ 4
  have h11_dvd_C : 11 ∣ Nat.card C := by
    rw [← hP_card]
    exact Subgroup.card_dvd_of_le hP_le_C
  have h9_dvd_C : 9 ∣ Nat.card C := by
    have hQ9 : Nat.card (Q : Subgroup G) = 9 := by simpa using hQ_card
    rw [← hQ9]
    exact Subgroup.card_dvd_of_le hQ_le_C
  have h99_dvd_C : 99 ∣ Nat.card C :=
    (by norm_num : Nat.Coprime 11 9).mul_dvd_of_dvd_of_dvd h11_dvd_C h9_dvd_C
  have hC_ne_top : C ≠ ⊤ := by
    intro htop
    have hxZ : x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hgC : g ∈ C := htop.symm ▸ Subgroup.mem_top g
      exact ((Subgroup.mem_centralizer_iff.mp hgC) x rfl).symm
    have hZ_ne_bot : Subgroup.center G ≠ ⊥ := by
      intro hbot
      rw [hbot, Subgroup.mem_bot] at hxZ
      exact hx1 hxZ
    have hZ_top : Subgroup.center G = ⊤ :=
      (Subgroup.Normal.eq_bot_or_eq_top (inferInstance : (Subgroup.center G).Normal)).resolve_left hZ_ne_bot
    have hP_norm : (P : Subgroup G).Normal := by
      constructor
      intro n hn g
      have hgZ : g ∈ Subgroup.center G := hZ_top.symm ▸ Subgroup.mem_top g
      have hcg : g * n = n * g := (Subgroup.mem_center_iff.mp hgZ n).symm
      simpa [hcg] using hn
    rcases Subgroup.Normal.eq_bot_or_eq_top hP_norm with hbot | htop'
    · rw [hbot, Subgroup.card_bot] at hP_card; omega
    · rw [htop', Subgroup.card_top, h_card] at hP_card; omega
  have hC_idx_le : C.index ≤ 4 := by
    have hmul := Subgroup.card_mul_index C
    rw [h_card] at hmul
    rcases h99_dvd_C with ⟨k, hk⟩
    rw [hk] at hmul
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero, zero_mul] at hmul
      omega
    nlinarith
  have hdvd_fac : 396 ∣ (C.index).factorial := by
    rw [← h_card]
    exact card_dvd_index_factorial_of_simple C hC_ne_top
  have hfac_le : (C.index).factorial ≤ 24 := by
    have h1 : (C.index).factorial ≤ (4 : ℕ).factorial := Nat.factorial_le hC_idx_le
    have h2 : (4 : ℕ).factorial = 24 := by decide
    omega
  have hle396 : 396 ≤ (C.index).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) hdvd_fac
  omega
