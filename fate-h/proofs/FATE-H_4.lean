import Mathlib

private lemma comm_of_isCyclic_quotient_center {G : Type*} [Group G]
    (hcyc : IsCyclic (G ⧸ Subgroup.center G)) : ∀ a b : G, a * b = b * a := by
  obtain ⟨g_bar, hg_bar⟩ := hcyc.exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g_bar
  have hrep : ∀ x : G, ∃ (k : ℤ) (z : G), z ∈ Subgroup.center G ∧ x = g ^ k * z := by
    intro x
    obtain ⟨k, hk⟩ := hg_bar (QuotientGroup.mk x)
    have hmk : QuotientGroup.mk (g ^ k) = (QuotientGroup.mk x : G ⧸ Subgroup.center G) := by
      have := map_zpow (QuotientGroup.mk' (Subgroup.center G)) g k
      simpa only [QuotientGroup.mk'_apply] using this.trans hk
    have hmem : (g ^ k)⁻¹ * x ∈ Subgroup.center G := QuotientGroup.eq.mp hmk
    exact ⟨k, (g ^ k)⁻¹ * x, hmem, by group⟩
  intro a b
  obtain ⟨k₁, z₁, hz₁, rfl⟩ := hrep a
  obtain ⟨k₂, z₂, hz₂, rfl⟩ := hrep b
  have hc1 : g ^ k₂ * z₁ = z₁ * g ^ k₂ := Subgroup.mem_center_iff.mp hz₁ (g ^ k₂)
  have hc2 : g ^ k₁ * z₂ = z₂ * g ^ k₁ := Subgroup.mem_center_iff.mp hz₂ (g ^ k₁)
  have hc3 : z₂ * z₁ = z₁ * z₂ := Subgroup.mem_center_iff.mp hz₁ z₂
  calc g ^ k₁ * z₁ * (g ^ k₂ * z₂)
      = g ^ k₁ * (z₁ * g ^ k₂) * z₂ := by group
    _ = g ^ k₁ * (g ^ k₂ * z₁) * z₂ := by rw [← hc1]
    _ = g ^ (k₁ + k₂) * (z₁ * z₂) := by rw [zpow_add]; group
    _ = g ^ (k₂ + k₁) * (z₂ * z₁) := by rw [add_comm, hc3]
    _ = g ^ k₂ * (g ^ k₁ * z₂) * z₁ := by rw [zpow_add]; group
    _ = g ^ k₂ * (z₂ * g ^ k₁) * z₁ := by rw [hc2]
    _ = g ^ k₂ * z₂ * (g ^ k₁ * z₁) := by group

private lemma comm_of_card_eq_prime_sq {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : Nat.card G = p ^ 2) : ∀ a b : G, a * b = b * a := by
  have hp_prime : p.Prime := Fact.out
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero 2 hp_prime.ne_zero)
  have h1lt : 1 < Nat.card G := by
    rw [hG]
    have hp2 : 2 ≤ p := hp_prime.two_le
    nlinarith
  haveI : Nontrivial G := (Finite.one_lt_card_iff_nontrivial).mp h1lt
  have hpg : IsPGroup p G := IsPGroup.of_card hG
  haveI : Nontrivial (Subgroup.center G) := IsPGroup.center_nontrivial hpg
  have hz_gt1 : 1 < Nat.card (Subgroup.center G) :=
    (Finite.one_lt_card_iff_nontrivial).mpr inferInstance
  have hmul : Nat.card (G ⧸ Subgroup.center G) * Nat.card (Subgroup.center G) = p ^ 2 := by
    rw [← hG]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)).symm
  have hdiv : Nat.card (Subgroup.center G) ∣ p ^ 2 := ⟨Nat.card (G ⧸ Subgroup.center G), by linarith⟩
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp_prime).mp hdiv
  have hk_ne0 : k ≠ 0 := by
    rintro rfl; simp only [pow_zero] at hk_eq; omega
  have hcases : k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl
  · simp only [pow_one] at hk_eq
    have hq_card : Nat.card (G ⧸ Subgroup.center G) = p := by
      rw [hk_eq, sq] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp_prime.pos hmul
    have hcyc : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hq_card
    exact comm_of_isCyclic_quotient_center hcyc
  · have hq_card : Nat.card (G ⧸ Subgroup.center G) = 1 := by
      rw [hk_eq] at hmul
      have hpos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
      have hmul' : Nat.card (G ⧸ Subgroup.center G) * p ^ 2 = 1 * p ^ 2 := by linarith
      exact Nat.eq_of_mul_eq_mul_right hpos hmul'
    haveI : Subsingleton (G ⧸ Subgroup.center G) :=
      (Finite.card_le_one_iff_subsingleton).mp (by omega)
    have hcyc : IsCyclic (G ⧸ Subgroup.center G) := ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩
    exact comm_of_isCyclic_quotient_center hcyc

private lemma pow_mod_eq_pow {G : Type*} [Group G] {p : ℕ} {x : G} (hx : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

/- Prove that if $p$ is a prime and $P$ is a non-abelian group of order $p^3$, then $|Z(P)| = p$
and $P/Z(P) \cong \mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$.-/
theorem nonempty_mulEquiv_zMod_prod_zMod {p : ℕ} [Fact p.Prime] {P : Type} [Group P] (hp : Nat.card P = p ^ 3)
    (h : ∃ (a b : P), a * b ≠ b * a) : Nat.card (Subgroup.center P) = p ∧
    Nonempty ((P ⧸ Subgroup.center P) ≃* Multiplicative ((ZMod p) × (ZMod p))) := by
  classical
  have hp_prime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp_prime.ne_zero⟩
  haveI : Fact (1 < p) := ⟨hp_prime.one_lt⟩
  haveI : Finite P := Nat.finite_of_card_ne_zero (by rw [hp]; exact pow_ne_zero 3 hp_prime.ne_zero)
  haveI : Nontrivial P := by
    rcases h with ⟨a, b, hab⟩
    exact ⟨⟨a, b, fun h_eq => hab (by rw [h_eq])⟩⟩
  have hpg : IsPGroup p P := IsPGroup.of_card hp
  haveI : Nontrivial (Subgroup.center P) := IsPGroup.center_nontrivial hpg
  have hz_gt1 : 1 < Nat.card (Subgroup.center P) :=
    (Finite.one_lt_card_iff_nontrivial).mpr inferInstance
  have hmul : Nat.card (P ⧸ Subgroup.center P) * Nat.card (Subgroup.center P) = p ^ 3 := by
    rw [← hp]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center P)).symm
  have hdiv : Nat.card (Subgroup.center P) ∣ p ^ 3 :=
    ⟨Nat.card (P ⧸ Subgroup.center P), by linarith⟩
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp_prime).mp hdiv
  have hnot_cyc : ¬ IsCyclic (P ⧸ Subgroup.center P) := by
    intro hcyc
    rcases h with ⟨a, b, hab⟩
    exact hab (comm_of_isCyclic_quotient_center hcyc a b)
  have hk_eq1 : k = 1 := by
    have hk_ne0 : k ≠ 0 := by rintro rfl; simp only [pow_zero] at hk_eq; omega
    have hk_ne2 : k ≠ 2 := by
      rintro rfl
      have hq_card : Nat.card (P ⧸ Subgroup.center P) = p := by
        rw [hk_eq, show p ^ 3 = p * p ^ 2 by ring] at hmul
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos 2) hmul
      exact hnot_cyc (isCyclic_of_prime_card hq_card)
    have hk_ne3 : k ≠ 3 := by
      rintro rfl
      have hq_card : Nat.card (P ⧸ Subgroup.center P) = 1 := by
        rw [hk_eq] at hmul
        have hmul' : Nat.card (P ⧸ Subgroup.center P) * p ^ 3 = 1 * p ^ 3 := by linarith
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos 3) hmul'
      haveI : Subsingleton (P ⧸ Subgroup.center P) :=
        (Finite.card_le_one_iff_subsingleton).mp (by omega)
      exact hnot_cyc ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩
    omega
  have hz_card : Nat.card (Subgroup.center P) = p := by
    rw [hk_eq, hk_eq1, pow_one]
  refine ⟨hz_card, ?_⟩
  let Q := P ⧸ Subgroup.center P
  have hQ_card : Nat.card Q = p ^ 2 := by
    change Nat.card (P ⧸ Subgroup.center P) = p ^ 2
    rw [hz_card, show p ^ 3 = p ^ 2 * p by ring] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp_prime.pos hmul
  have hQ_comm : ∀ x y : Q, x * y = y * x := comm_of_card_eq_prime_sq hQ_card
  have hQ_pow_p : ∀ x : Q, x ^ p = 1 := by
    intro x
    have hord_dvd : orderOf x ∣ p ^ 2 := by
      rw [← hQ_card]
      exact orderOf_dvd_natCard x
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp_prime).mp hord_dvd
    have hj_ne2 : j ≠ 2 := by
      rintro rfl
      exact hnot_cyc (isCyclic_of_orderOf_eq_card x (by rw [hj_eq, hQ_card]))
    have hord_dvd_p : orderOf x ∣ p := by
      rw [hj_eq]
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp
    exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd_p
  have hQ_gt1 : 1 < Nat.card Q := by
    rw [hQ_card]
    have hp2 : 2 ≤ p := hp_prime.two_le
    nlinarith
  haveI : Nontrivial Q := (Finite.one_lt_card_iff_nontrivial).mp hQ_gt1
  obtain ⟨u, hu_ne1⟩ := exists_ne (1 : Q)
  have hu_ord : orderOf u = p := by
    have hdvd : orderOf u ∣ p := orderOf_dvd_iff_pow_eq_one.mpr (hQ_pow_p u)
    rcases (Nat.dvd_prime hp_prime).mp hdvd with h1 | hp_ord
    · exfalso; exact hu_ne1 (orderOf_eq_one_iff.mp h1)
    · exact hp_ord
  have hzpow_u_card : Nat.card (Subgroup.zpowers u) = p := by
    rw [Nat.card_zpowers, hu_ord]
  have hv_exists : ∃ v : Q, v ∉ Subgroup.zpowers u := by
    by_contra hall
    push_neg at hall
    have htop : Subgroup.zpowers u = ⊤ := by
      ext x; simp [hall x]
    have hcard_eq : Nat.card (Subgroup.zpowers u) = Nat.card Q := by
      rw [htop, Subgroup.card_top]
    rw [hzpow_u_card, hQ_card] at hcard_eq
    have hp2 : 2 ≤ p := hp_prime.two_le
    nlinarith
  obtain ⟨v, hv_not_mem⟩ := hv_exists
  let φ : Multiplicative (ZMod p × ZMod p) →* Q :=
    { toFun := fun x => u ^ (Multiplicative.toAdd x).1.val * v ^ (Multiplicative.toAdd x).2.val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add]
        rw [pow_mod_eq_pow (hQ_pow_p u), pow_mod_eq_pow (hQ_pow_p v), pow_add, pow_add]
        have h1 : u ^ (Multiplicative.toAdd y).1.val * v ^ (Multiplicative.toAdd x).2.val =
            v ^ (Multiplicative.toAdd x).2.val * u ^ (Multiplicative.toAdd y).1.val :=
          hQ_comm _ _
        calc u ^ (Multiplicative.toAdd x).1.val * u ^ (Multiplicative.toAdd y).1.val *
              (v ^ (Multiplicative.toAdd x).2.val * v ^ (Multiplicative.toAdd y).2.val)
            = u ^ (Multiplicative.toAdd x).1.val *
                (u ^ (Multiplicative.toAdd y).1.val * v ^ (Multiplicative.toAdd x).2.val) *
                v ^ (Multiplicative.toAdd y).2.val := by group
          _ = u ^ (Multiplicative.toAdd x).1.val *
                (v ^ (Multiplicative.toAdd x).2.val * u ^ (Multiplicative.toAdd y).1.val) *
                v ^ (Multiplicative.toAdd y).2.val := by rw [h1]
          _ = u ^ (Multiplicative.toAdd x).1.val * v ^ (Multiplicative.toAdd x).2.val *
                (u ^ (Multiplicative.toAdd y).1.val * v ^ (Multiplicative.toAdd y).2.val) := by group }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    rcases hx_eq : Multiplicative.toAdd x with ⟨a, b⟩
    have h_eq : u ^ a.val * v ^ b.val = 1 := by
      simpa [φ, hx_eq] using hx
    have hb0 : b = 0 := by
      by_contra hb_ne
      have hv_pow_mem : v ^ b.val ∈ Subgroup.zpowers u := by
        have hvb : v ^ b.val = (u ^ a.val)⁻¹ := eq_inv_of_mul_eq_one_right h_eq
        rw [hvb]
        exact inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers u) a.val)
      have hv_mem : v ∈ Subgroup.zpowers u := by
        have h1 : (v ^ b.val) ^ (b⁻¹).val = v := by
          rw [← pow_mul, ← pow_mod_eq_pow (hQ_pow_p v), ← ZMod.val_mul,
            mul_inv_cancel₀ hb_ne, ZMod.val_one, pow_one]
        rw [← h1]
        exact Subgroup.pow_mem _ hv_pow_mem _
      exact hv_not_mem hv_mem
    have ha0 : a = 0 := by
      rw [hb0, ZMod.val_zero, pow_zero, mul_one] at h_eq
      have hdvd : orderOf u ∣ a.val := orderOf_dvd_iff_pow_eq_one.mpr h_eq
      rw [hu_ord] at hdvd
      have hlt : a.val < p := a.val_lt
      have hval0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero a).mp hval0
    apply Multiplicative.toAdd.injective
    rw [hx_eq, toAdd_one, ha0, hb0]
    rfl
  haveI : Fintype Q := Fintype.ofFinite Q
  have hcard_eq : Fintype.card (Multiplicative (ZMod p × ZMod p)) = Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card (α := Q), hQ_card,
      Fintype.card_of_bijective Multiplicative.toAdd.bijective,
      Fintype.card_prod, ZMod.card, sq]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩
  exact ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩
