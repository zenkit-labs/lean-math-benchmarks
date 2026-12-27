import Mathlib

/--
Let \(p\) be a prime, let \(G\) be a finite p-group. Let A be a maximal normal abelian subgroup of \(G\).
Prove that A is also a maximal abelian subgroup of \(G\).-/
theorem maximal_abelian_normal_subgroup_of_p_group_is_maximal_abelian_subgroup
    (p : ℕ) (hp : p.Prime) (G : Type) [Group G] [Finite G] (h_pgroup : IsPGroup p G)
    (H : Subgroup G) (h_normal : H.Normal) (h_comm : IsMulCommutative H)
    (h_maximal_normal_abelian : ∀ (K : Subgroup G), K.Normal → IsMulCommutative K → H ≤ K → H = K) :
    ∀ (K : Subgroup G), IsMulCommutative K → H ≤ K → H = K := by
  haveI : Fact p.Prime := ⟨hp⟩
  let C : Subgroup G := Subgroup.centralizer (H : Set G)
  have hHC : H ≤ C := Subgroup.le_centralizer H
  have hC_normal : C.Normal := by
    constructor
    intro x hx g
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    intro h hh
    have hconj : g⁻¹ * h * g ∈ H := by
      simpa using h_normal.conj_mem h hh g⁻¹
    have hcomm := hx (g⁻¹ * h * g) hconj
    calc h * (g * x * g⁻¹)
        = g * ((g⁻¹ * h * g) * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * h * g)) * g⁻¹ := by rw [hcomm]
      _ = g * x * g⁻¹ * h := by group
  have hCeqH : C = H := by
    by_cases hle : C ≤ H
    · exact le_antisymm hle hHC
    exfalso
    have hnotle : ¬ (C ≤ H) := hle
    let Q := G ⧸ H
    let mk := QuotientGroup.mk' H
    let N : Subgroup Q := C.map mk
    have hN_normal : N.Normal := by
      constructor
      rintro _ ⟨c, hc, rfl⟩ q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
      exact ⟨g * c * g⁻¹, hC_normal.conj_mem c hc g, by simp only [mk, map_mul, map_inv]; rfl⟩
    have hQ_pgroup : IsPGroup p Q := h_pgroup.to_quotient H
    have hN_pgroup : IsPGroup p N := hQ_pgroup.to_subgroup N
    have hN_nt : Nontrivial N := by
      rw [Subgroup.nontrivial_iff_ne_bot]
      intro hbot
      apply hnotle
      intro c hc
      have hmk : mk c = 1 := by
        have hmem : mk c ∈ N := Subgroup.mem_map_of_mem mk hc
        rw [hbot, Subgroup.mem_bot] at hmem
        exact hmem
      exact (QuotientGroup.eq_one_iff c).mp hmk
    have hp_dvd : p ∣ Nat.card N := by
      obtain ⟨k, hkpos, hcard⟩ := (IsPGroup.nontrivial_iff_card hN_pgroup).mp hN_nt
      rw [hcard]
      exact dvd_pow_self p (Nat.ne_of_gt hkpos)
    letI : MulAction Q N :=
      { smul := fun q n => ⟨q * n.1 * q⁻¹, hN_normal.conj_mem n.1 n.2 q⟩
        one_smul := fun n => Subtype.ext (by change (1 : Q) * n.1 * 1⁻¹ = n.1; group)
        mul_smul := fun q₁ q₂ n => Subtype.ext (by
          change (q₁ * q₂) * n.1 * (q₁ * q₂)⁻¹ = q₁ * (q₂ * n.1 * q₂⁻¹) * q₁⁻¹; group) }
    have h1_fix : (1 : N) ∈ MulAction.fixedPoints Q N := by
      intro q
      apply Subtype.ext
      change q * (1 : Q) * q⁻¹ = 1
      group
    obtain ⟨y, hy_fix, hy_ne1⟩ :=
      hQ_pgroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hp_dvd h1_fix
    have hy_mem : y.1 ∈ N := y.2
    obtain ⟨c, hcC, hcy⟩ := Subgroup.mem_map.mp hy_mem
    have hy_center : ∀ q : Q, q * y.1 = y.1 * q := by
      intro q
      have hq := congrArg Subtype.val (hy_fix q)
      change q * y.1 * q⁻¹ = y.1 at hq
      calc q * y.1 = (q * y.1 * q⁻¹) * q := by group
        _ = y.1 * q := by rw [hq]
    let K₀ : Subgroup G := (Subgroup.zpowers y.1).comap mk
    have hHK₀ : H ≤ K₀ := by
      intro h hh
      show mk h ∈ Subgroup.zpowers y.1
      have hm : mk h = 1 := (QuotientGroup.eq_one_iff h).mpr hh
      rw [hm]
      exact Subgroup.one_mem _
    have hcK₀ : c ∈ K₀ := by
      show mk c ∈ Subgroup.zpowers y.1
      rw [hcy]
      exact Subgroup.mem_zpowers y.1
    have hc_notH : c ∉ H := by
      intro hcH
      apply hy_ne1
      apply Subtype.ext
      rw [← hcy]
      exact ((QuotientGroup.eq_one_iff c).mpr hcH).symm
    have hK₀_normal : K₀.Normal := by
      have hz_normal : (Subgroup.zpowers y.1).Normal := by
        constructor
        intro z hz q
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        have hcomm : q * y.1 ^ k = y.1 ^ k * q := by
          have : q * y.1 * q⁻¹ = y.1 := by
            calc q * y.1 * q⁻¹ = y.1 * q * q⁻¹ := by rw [hy_center q]
              _ = y.1 := by group
          calc q * y.1 ^ k = (q * y.1 ^ k * q⁻¹) * q := by group
            _ = (q * y.1 * q⁻¹) ^ k * q := by rw [conj_zpow]
            _ = y.1 ^ k * q := by rw [this]
        rw [hcomm, mul_inv_cancel_right]
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
      exact Subgroup.Normal.comap hz_normal mk
    have hK₀_comm : IsMulCommutative K₀ := by
      refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
      obtain ⟨ka, hka⟩ := Subgroup.mem_zpowers_iff.mp a.2
      obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp b.2
      have hma : mk (a.1 * (c ^ ka)⁻¹) = 1 := by
        rw [map_mul, map_inv, map_zpow, hcy, hka, mul_inv_cancel]
      have hmb : mk (b.1 * (c ^ kb)⁻¹) = 1 := by
        rw [map_mul, map_inv, map_zpow, hcy, hkb, mul_inv_cancel]
      have haH : a.1 * (c ^ ka)⁻¹ ∈ H := (QuotientGroup.eq_one_iff _).mp hma
      have hbH : b.1 * (c ^ kb)⁻¹ ∈ H := (QuotientGroup.eq_one_iff _).mp hmb
      set ha : G := a.1 * (c ^ ka)⁻¹
      set hb : G := b.1 * (c ^ kb)⁻¹
      have ha_eq : a.1 = ha * c ^ ka := by dsimp [ha]; group
      have hb_eq : b.1 = hb * c ^ kb := by dsimp [hb]; group
      have h_hab : ha * hb = hb * ha :=
        congrArg Subtype.val (h_comm.is_comm.comm ⟨ha, haH⟩ ⟨hb, hbH⟩)
      have h_c_comm : ∀ (h : G) (hh : h ∈ H) (k : ℤ), h * c ^ k = c ^ k * h := by
        intro h hh k
        have hc_h : h * c = c * h := (Subgroup.mem_centralizer_iff.mp hcC) h hh
        exact Commute.zpow_right hc_h k
      change a.1 * b.1 = b.1 * a.1
      rw [ha_eq, hb_eq]
      calc (ha * c ^ ka) * (hb * c ^ kb)
          = ha * (c ^ ka * hb) * c ^ kb := by group
        _ = ha * (hb * c ^ ka) * c ^ kb := by rw [(h_c_comm hb hbH ka).symm]
        _ = (ha * hb) * (c ^ ka * c ^ kb) := by group
        _ = (hb * ha) * (c ^ kb * c ^ ka) := by rw [h_hab, ← zpow_add, add_comm, zpow_add]
        _ = hb * (ha * c ^ kb) * c ^ ka := by group
        _ = hb * (c ^ kb * ha) * c ^ ka := by rw [h_c_comm ha haH kb]
        _ = (hb * c ^ kb) * (ha * c ^ ka) := by group
    have hHeqK₀ := h_maximal_normal_abelian K₀ hK₀_normal hK₀_comm hHK₀
    exact hc_notH (hHeqK₀ ▸ hcK₀)
  intro K hK_comm hHK
  have hKC : K ≤ C := (Subgroup.le_centralizer K).trans (Subgroup.centralizer_le hHK)
  exact le_antisymm hHK (hCeqH ▸ hKC)
