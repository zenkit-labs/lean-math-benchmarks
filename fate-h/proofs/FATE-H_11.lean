import Mathlib

private lemma mulAut_pow_sixteen {K : Type*} [Group K] (hK : Nat.card K = 17)
    (σ : MulAut K) : σ ^ 16 = 1 := by
  haveI : Finite K := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  haveI : IsCyclic K := isCyclic_of_prime_card hK
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
  have hord : orderOf g = 17 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hK]
  have hpow17 : g ^ 17 = 1 := by
    rw [← hord, pow_orderOf_eq_one]
  obtain ⟨z, hz⟩ := hg (σ g)
  have hz_eq : g ^ z = g ^ (z % 17).toNat := by
    have hnn : 0 ≤ z % 17 := Int.emod_nonneg z (by norm_num)
    have h1 : z = 17 * (z / 17) + z % 17 := (Int.ediv_add_emod z 17).symm
    conv_lhs => rw [h1, zpow_add, zpow_mul]
    have hg17z : g ^ (17 : ℤ) = 1 := by exact_mod_cast hpow17
    rw [hg17z, one_zpow, one_mul]
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  set k : ℕ := (z % 17).toNat
  have hσg : σ g = g ^ k := by
    change g ^ z = σ g at hz
    rw [← hz, hz_eq]
  have hσpow : ∀ n : ℕ, (σ ^ n) g = g ^ (k ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_pow, hσg, ← pow_mul, pow_succ']
  have hk_ndvd : ¬ (17 ∣ k) := by
    rintro ⟨m, hm⟩
    have h1 : σ g = 1 := by
      rw [hσg, hm, pow_mul, hpow17, one_pow]
    have hg1 : g = 1 := σ.injective (by rw [h1, map_one])
    rw [hg1, orderOf_one] at hord
    omega
  have hk_ne : (k : ZMod 17) ≠ 0 := by
    intro h0
    exact hk_ndvd ((ZMod.natCast_zmod_eq_zero_iff_dvd k 17).mp h0)
  have hflt : (k : ZMod 17) ^ 16 = 1 := ZMod.pow_card_sub_one_eq_one hk_ne
  have hmod : (k ^ 16 : ℕ) % 17 = 1 := by
    have h1 : ((k ^ 16 : ℕ) : ZMod 17) = ((1 : ℕ) : ZMod 17) := by
      push_cast
      exact hflt
    have h2 := (ZMod.natCast_eq_natCast_iff (k ^ 16) 1 17).mp h1
    simpa [Nat.ModEq] using h2
  have hσ16g : (σ ^ 16) g = g := by
    rw [hσpow 16]
    have hdiv : k ^ 16 = 17 * (k ^ 16 / 17) + (k ^ 16) % 17 := (Nat.div_add_mod _ _).symm
    rw [hdiv, hmod, pow_add, pow_mul, hpow17, one_pow, one_mul, pow_one]
  ext x
  obtain ⟨m, rfl⟩ := hg x
  rw [map_zpow, hσ16g]
  rfl

private lemma conjNormal_pow_sixteen {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
    (hH : Nat.card H = 17) (g : G) : (MulAut.conjNormal (H := H) g) ^ 16 = 1 :=
  mulAut_pow_sixteen hH _

/- Let $G$ be a group of order $3825$. Prove that if $H$ is a normal subgroup of order $17$ in $G$,
then $H \leq Z(G)$.-/
theorem le_center_of_card_eq_17_of_card_eq_3825 {G : Type} [Group G] (h : Nat.card G = 3825)
    (H : Subgroup G) [H.Normal] (hH : Nat.card H = 17) : H ≤ Subgroup.center G := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  have hpow : (MulAut.conjNormal (H := H) g) ^ 16 = 1 := conjNormal_pow_sixteen hH g
  have hdvd16 : orderOf (MulAut.conjNormal (H := H) g) ∣ 16 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact hpow
  have hdvdG : orderOf (MulAut.conjNormal (H := H) g) ∣ 3825 := by
    calc
      orderOf (MulAut.conjNormal (H := H) g) ∣ orderOf g := orderOf_map_dvd _ _
      _ ∣ Nat.card G := orderOf_dvd_natCard g
      _ = 3825 := h
  have hcop : Nat.gcd 16 3825 = 1 := by norm_num
  have hdvd1 : orderOf (MulAut.conjNormal (H := H) g) ∣ 1 := by
    rw [← hcop]
    exact Nat.dvd_gcd hdvd16 hdvdG
  have hφ : MulAut.conjNormal (H := H) g = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)
  have happ := congrArg (fun f : MulAut H => (f ⟨x, hx⟩ : H).val) hφ
  simp only [MulAut.conjNormal_apply] at happ
  have hxconj : g * x * g⁻¹ = x := by simpa using happ
  calc
    g * x = g * x * g⁻¹ * g := by group
    _ = x * g := by rw [hxconj]
