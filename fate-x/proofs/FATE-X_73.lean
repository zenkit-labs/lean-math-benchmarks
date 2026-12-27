import Mathlib

section

open CategoryTheory Abelian

variable {R : Type} [CommRing R]

instance : CategoryTheory.HasExt.{0} (ModuleCat.{0} R) :=
  CategoryTheory.hasExt_of_enoughProjectives (ModuleCat R)

noncomputable def moduleDepth (N M : ModuleCat.{0} R) : ℕ∞ :=
  sSup {n : ℕ∞ | ∀ i : ℕ, i < n → Subsingleton (CategoryTheory.Abelian.Ext.{0} N M i)}

noncomputable def Ideal.depth (I : Ideal R) (M : ModuleCat.{0} R) : ℕ∞ :=
  moduleDepth (ModuleCat.of R (R ⧸ I)) M

noncomputable def IsLocalRing.depth [IsLocalRing R] (M : ModuleCat.{0} R) : ℕ∞ :=
  (IsLocalRing.maximalIdeal R).depth M

variable (R)

class IsCohenMacaulayLocalRing : Prop extends IsLocalRing R where
  depth_eq_dim : ringKrullDim R = IsLocalRing.depth (ModuleCat.of R R)

class IsCohenMacaulayRing : Prop where
  CM_localize : ∀ p : Ideal R, ∀ (_ : p.IsPrime), IsCohenMacaulayLocalRing (Localization.AtPrime p)

end

attribute [local instance] MvPolynomial.gradedAlgebra

open TensorProduct

namespace FATE_X_73_Aux

private noncomputable def supportDim (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] : WithBot ℕ∞ :=
  Order.krullDim (Module.support R M)

private class ModuleCatIsCM {R : Type} [CommRing R] [IsLocalRing R] (M : ModuleCat.{0} R) : Prop where
  depth_eq_dim : Subsingleton M ∨ supportDim R M = IsLocalRing.depth M

private class ModuleIsCM (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop where
  depth_eq_dim : ∀ p : Ideal R, ∀ (_ : p.IsPrime), ModuleCatIsCM (ModuleCat.of (Localization.AtPrime p)
    (LocalizedModule.AtPrime p M))


open CategoryTheory Abelian IsLocalRing

/-! ### Part 1: Krull's Principal Ideal Theorem, Height Theorem, and Polynomial Heights -/

private lemma comap_mk_bot {A : Type*} [CommRing A] (I : Ideal A) :
    Ideal.comap (Ideal.Quotient.mk I) ⊥ = I := Ideal.mk_ker

private lemma exists_minimalPrime_le {A : Type} [CommRing A] {I p : Ideal A}
    [hp : p.IsPrime] (hIp : I ≤ p) : ∃ q ∈ I.minimalPrimes, q ≤ p :=
  Ideal.exists_minimalPrimes_le hIp

private lemma krull_pit_local_domain {A : Type} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] {x : A} (hx : x ∈ maximalIdeal A)
    (hmin : maximalIdeal A ∈ (Ideal.span ({x} : Set A)).minimalPrimes) :
    (maximalIdeal A).primeHeight ≤ 1 := by
  classical
  let m := maximalIdeal A
  have hm_prime : m.IsPrime := (IsLocalRing.maximalIdeal.isMaximal A).isPrime
  change Order.height (⟨m, hm_prime⟩ : PrimeSpectrum A) ≤ 1
  rw [Order.height_le_iff']
  intro l hlast
  apply Classical.byContradiction; intro hgt
  have hlen : 2 ≤ l.length := by
    have : ¬ l.length ≤ 1 := by exact_mod_cast hgt
    omega
  have hlt01 : (l ⟨0, by omega⟩).asIdeal < (l ⟨1, by omega⟩).asIdeal :=
    l.strictMono (by simp [Fin.lt_def])
  have hlt12 : (l ⟨1, by omega⟩).asIdeal < (l ⟨2, by omega⟩).asIdeal :=
    l.strictMono (by simp [Fin.lt_def])
  have hle2 : (l ⟨2, by omega⟩).asIdeal ≤ m := by
    have h2last : l ⟨2, by omega⟩ ≤ l.last := l.monotone (by simp [Fin.le_def]; omega)
    exact h2last.trans (by rw [hlast])
  let q := (l ⟨1, by omega⟩).asIdeal
  haveI hq_prime : q.IsPrime := (l ⟨1, by omega⟩).isPrime
  have hq_ne_bot : q ≠ ⊥ := ne_bot_of_gt hlt01
  have hq_lt_m : q < m := lt_of_lt_of_le hlt12 hle2
  have hx_not_q : x ∉ q := by
    intro hxq
    have hle : Ideal.span ({x} : Set A) ≤ q := (Ideal.span_singleton_le_iff_mem q).mpr hxq
    have hm_le_q : m ≤ q := hmin.2 ⟨hq_prime, hle⟩ hq_lt_m.le
    exact not_le_of_gt hq_lt_m hm_le_q
  -- `A ⧸ (x)` has unique prime `m/(x)`, hence KrullDimLE 0, hence Artinian!
  let Ax := A ⧸ Ideal.span ({x} : Set A)
  haveI : IsNoetherianRing Ax := Ideal.Quotient.isNoetherianRing _
  have hAx_uniq : ∀ P : Ideal Ax, P.IsPrime → P = m.map (Ideal.Quotient.mk _) := by
    intro P hP
    let P0 := P.comap (Ideal.Quotient.mk (Ideal.span ({x} : Set A)))
    haveI : P0.IsPrime := Ideal.IsPrime.comap _
    have hx_le : Ideal.span ({x} : Set A) ≤ P0 := by
      intro a ha
      change Ideal.Quotient.mk _ a ∈ P
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact P.zero_mem
    have hP0_le_m : P0 ≤ m := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
    have hP0_eq_m : P0 = m := le_antisymm hP0_le_m (hmin.2 ⟨inferInstance, hx_le⟩ hP0_le_m)
    rw [← hP0_eq_m, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  haveI hAx_zero : Ring.KrullDimLE 0 Ax := by
    have hex : ∃! I : Ideal Ax, I.IsPrime := by
      refine ⟨m.map (Ideal.Quotient.mk _), ?_, hAx_uniq⟩
      exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hx)
    exact (((Ring.krullDimLE_zero_and_isLocalRing_tfae Ax).out 1 0 rfl rfl).mp hex).1
  haveI : IsArtinianRing Ax := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  -- Symbolic powers `q^{(n)} = (q^n A_q).comap (algebraMap A A_q)`
  let Aq := Localization.AtPrime q
  let toAq := algebraMap A Aq
  let symPow : ℕ → Ideal A := fun n => ((q ^ n).map toAq).comap toAq
  have hsym_anti : Antitone symPow := by
    intro a b hab
    exact Ideal.comap_mono (Ideal.map_mono (Ideal.pow_le_pow_right hab))
  let chainAx : ℕ →o (Ideal Ax)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual ((symPow n).map (Ideal.Quotient.mk (Ideal.span ({x} : Set A)))),
     fun a b hab => Ideal.map_mono (hsym_anti hab)⟩
  obtain ⟨n, hn⟩ := wellFoundedGT_iff_monotone_chain_condition.mp
    (inferInstance : WellFoundedGT (Ideal Ax)ᵒᵈ) chainAx
  have hstab : (symPow n).map (Ideal.Quotient.mk (Ideal.span ({x} : Set A))) =
      (symPow (n + 1)).map (Ideal.Quotient.mk (Ideal.span ({x} : Set A))) :=
    hn (n + 1) (Nat.le_succ n)
  have hsym_le : symPow n ≤ symPow (n + 1) ⊔ Ideal.span ({x} : Set A) := by
    intro a ha
    have ha_map : Ideal.Quotient.mk (Ideal.span ({x} : Set A)) a ∈
        (symPow (n + 1)).map (Ideal.Quotient.mk (Ideal.span ({x} : Set A))) := by
      rw [← hstab]; exact Ideal.mem_map_of_mem _ ha
    have ha_comap : a ∈ ((symPow (n + 1)).map (Ideal.Quotient.mk (Ideal.span ({x} : Set A)))).comap
        (Ideal.Quotient.mk (Ideal.span ({x} : Set A))) := ha_map
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, comap_mk_bot] at ha_comap
    exact ha_comap
  -- Refine `symPow n ≤ symPow (n + 1) + x • symPow n`
  have hsym_nak : symPow n ≤ symPow (n + 1) ⊔ (Ideal.span ({x} : Set A) • symPow n) := by
    intro a ha
    have h1 := hsym_le ha
    rw [Submodule.mem_sup] at h1
    obtain ⟨b, hb, y, hy, rfl⟩ := h1
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    have hxc : x * c ∈ symPow n := by
      have : x * c = (b + x * c) - b := by ring
      rw [this]
      exact Ideal.sub_mem _ ha (hsym_anti (Nat.le_succ n) hb)
    have hc : c ∈ symPow n := by
      change toAq c ∈ (q ^ n).map toAq
      have hxu : IsUnit (toAq x) := IsLocalization.map_units Aq (⟨x, hx_not_q⟩ : q.primeCompl)
      obtain ⟨ux, hux⟩ := hxu
      have hxc' : toAq x * toAq c ∈ (q ^ n).map toAq := by
        rw [← map_mul]; exact hxc
      have : toAq c = ↑(ux⁻¹) * (toAq x * toAq c) := by
        rw [← mul_assoc, ← hux, Units.inv_mul, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ hxc'
    refine Submodule.add_mem_sup hb ?_
    rw [smul_eq_mul]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hc
  -- Nakayama on `symPow n / symPow (n + 1)`
  have hsym_eq : symPow n = symPow (n + 1) := by
    apply le_antisymm _ (hsym_anti (Nat.le_succ n))
    let N : Submodule A (A ⧸ symPow (n + 1)) := Submodule.map (Submodule.mkQ (symPow (n + 1))) (symPow n)
    have hN_fg : N.FG := IsNoetherian.noetherian N
    have hN_le : N ≤ m • N := by
      intro v hv
      rw [Submodule.mem_map] at hv
      obtain ⟨a, ha, rfl⟩ := hv
      have h1 := hsym_nak ha
      rw [Submodule.mem_sup] at h1
      obtain ⟨b, hb, z, hz, rfl⟩ := h1
      rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hb, zero_add]
      have hz' : z ∈ m • symPow n := by
        refine Submodule.smul_mono_left ?_ hz
        rw [Ideal.span_singleton_le_iff_mem]; exact hx
      have hmap_smul : Submodule.map (Submodule.mkQ (symPow (n + 1))) (m • symPow n) = m • N :=
        Submodule.map_smul'' _ _ _
      rw [← hmap_smul]
      exact Submodule.mem_map_of_mem hz'
    have hN_bot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m N hN_fg hN_le
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    intro a ha
    have h0 : Submodule.mkQ (symPow (n + 1)) a ∈ N := Submodule.mem_map_of_mem ha
    rw [hN_bot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  -- Localize `symPow n = symPow (n + 1)` at `q`
  have hpow_eq : (q ^ n).map toAq = (q ^ (n + 1)).map toAq := by
    have hmap_sym : ∀ k : ℕ, (symPow k).map toAq = (q ^ k).map toAq := fun k =>
      IsLocalization.map_comap q.primeCompl Aq ((q ^ k).map toAq)
    rw [← hmap_sym n, ← hmap_sym (n + 1), hsym_eq]
  haveI : IsNoetherianRing Aq :=
    IsLocalization.isNoetherianRing q.primeCompl Aq (inferInstanceAs (IsNoetherianRing A))
  let mq : Ideal Aq := maximalIdeal Aq
  have hmq_eq : mq = q.map toAq := Localization.AtPrime.map_eq_maximalIdeal.symm
  have hmq_pow : mq ^ n = mq • (mq ^ n) := by
    rw [smul_eq_mul, ← pow_succ', hmq_eq, ← Ideal.map_pow, ← Ideal.map_pow, hpow_eq]
  have hmq_bot : mq ^ n = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot mq (mq ^ n)
    (IsNoetherian.noetherian _) hmq_pow.le (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  -- Since `A` is a domain, `Aq` is a domain, so `mq = ⊥`, hence `q = ⊥`, contradiction!
  haveI : IsDomain Aq := IsLocalization.isDomain_localization q.primeCompl_le_nonZeroDivisors
  have hmq0 : mq = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    have hpow0 : a ^ n = 0 := Ideal.mem_bot.mp (hmq_bot ▸ Ideal.pow_mem_pow ha n)
    exact Ideal.mem_bot.mpr (pow_eq_zero hpow0)
  have hq_bot : q = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    have h0 : toAq a = 0 := Ideal.mem_bot.mp (hmq0 ▸ hmq_eq ▸ Ideal.mem_map_of_mem toAq ha)
    have hinj : Function.Injective toAq :=
      IsLocalization.injective Aq q.primeCompl_le_nonZeroDivisors
    exact Ideal.mem_bot.mpr (hinj (by rwa [map_zero]))
  exact hq_ne_bot hq_bot

private lemma krull_pit {A : Type} [CommRing A] [IsNoetherianRing A]
    (x : A) (p : Ideal A) [hp : p.IsPrime]
    (hmin : p ∈ (Ideal.span ({x} : Set A)).minimalPrimes) :
    p.primeHeight ≤ 1 := by
  classical
  change Order.height (⟨p, hp⟩ : PrimeSpectrum A) ≤ 1
  rw [Order.height_le_iff']
  intro l hlast
  apply Classical.byContradiction; intro hgt
  have hlen : 2 ≤ l.length := by
    have : ¬ l.length ≤ 1 := by exact_mod_cast hgt
    omega
  let q0 := (l ⟨0, by omega⟩).asIdeal
  haveI hq0_prime : q0.IsPrime := (l ⟨0, by omega⟩).isPrime
  have hq0_le_p : q0 ≤ p := by
    have h0last : l ⟨0, by omega⟩ ≤ l.last := l.monotone (by simp [Fin.le_def])
    exact h0last.trans (by rw [hlast])
  -- Pass to the Noetherian local domain `(A / q0)_{p / q0}`
  let B := A ⧸ q0
  haveI : IsDomain B := Ideal.Quotient.isDomain q0
  haveI : IsNoetherianRing B := Ideal.Quotient.isNoetherianRing q0
  let pB : Ideal B := p.map (Ideal.Quotient.mk q0)
  haveI hpB_prime : pB.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hq0_le_p)
  let Bp := Localization.AtPrime pB
  haveI : IsNoetherianRing Bp :=
    IsLocalization.isNoetherianRing pB.primeCompl Bp (inferInstanceAs (IsNoetherianRing B))
  haveI : IsDomain Bp := IsLocalization.isDomain_localization pB.primeCompl_le_nonZeroDivisors
  let ψ : A →+* Bp := (algebraMap B Bp).comp (Ideal.Quotient.mk q0)
  let xBp : Bp := ψ x
  have hx_in_p : x ∈ p := hmin.1.2 (Ideal.subset_span rfl)
  have hxBp_mem : xBp ∈ maximalIdeal Bp := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx_in_p)
  have hmin_Bp : maximalIdeal Bp ∈ (Ideal.span ({xBp} : Set Bp)).minimalPrimes := by
    refine ⟨⟨(IsLocalRing.maximalIdeal.isMaximal Bp).isPrime,
      (Ideal.span_singleton_le_iff_mem _).mpr hxBp_mem⟩, fun P ⟨hP_prime, hP_le⟩ hPle => ?_⟩
    let PB := P.comap (algebraMap B Bp)
    haveI : PB.IsPrime := Ideal.IsPrime.comap _
    let PA := PB.comap (Ideal.Quotient.mk q0)
    haveI : PA.IsPrime := Ideal.IsPrime.comap _
    have hx_PA : Ideal.span ({x} : Set A) ≤ PA := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact hP_le (Ideal.subset_span rfl)
    have hPA_le_p : PA ≤ p := by
      intro a ha
      have hPB_le : PB ≤ pB := by
        intro b hb
        apply Classical.byContradiction; intro hnot
        have hu : IsUnit (algebraMap B Bp b) := IsLocalization.map_units Bp (⟨b, hnot⟩ : pB.primeCompl)
        exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hb hu)
      have haB : Ideal.Quotient.mk q0 a ∈ pB := hPB_le ha
      have ha_comap : a ∈ pB.comap (Ideal.Quotient.mk q0) := haB
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, comap_mk_bot,
          sup_eq_left.mpr hq0_le_p] at ha_comap
      exact ha_comap
    have hp_le_PA : p ≤ PA := hmin.2 ⟨inferInstance, hx_PA⟩ hPA_le_p
    have hpB_le_PB : pB ≤ PB := Ideal.map_le_iff_le_comap.mpr hp_le_PA
    have hmap_eq : PB.map (algebraMap B Bp) = P := IsLocalization.map_comap pB.primeCompl Bp P
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← hmap_eq]
    exact Ideal.map_mono hpB_le_PB
  have hht1 : (maximalIdeal Bp).primeHeight ≤ 1 := krull_pit_local_domain hxBp_mem hmin_Bp
  -- Lift `l` to a length `l.length` chain in `PrimeSpectrum Bp` ending at `maximalIdeal Bp`
  have hle_p : ∀ i : Fin (l.length + 1), (l i).asIdeal ≤ p := fun i =>
    (show (l i).asIdeal ≤ l.last.asIdeal from l.monotone (Fin.le_last i)).trans (by rw [hlast])
  have hge_q0 : ∀ i : Fin (l.length + 1), q0 ≤ (l i).asIdeal := fun i =>
    l.monotone (by simp [Fin.le_def])
  have hmap_prime : ∀ i : Fin (l.length + 1), ((l i).asIdeal.map ψ).IsPrime := by
    intro i
    haveI hi := (l i).isPrime
    let PiB := (l i).asIdeal.map (Ideal.Quotient.mk q0)
    haveI hPiB : PiB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hge_q0 i)
    have hdisj : Disjoint (pB.primeCompl : Set B) (PiB : Set B) := by
      rw [Set.disjoint_left]
      intro b hb1 hb2
      apply hb1
      exact Ideal.map_mono (hle_p i) hb2
    have hEq : (l i).asIdeal.map ψ = PiB.map (algebraMap B Bp) := (Ideal.map_map _ _).symm
    rw [hEq]
    exact IsLocalization.isPrime_of_isPrime_disjoint pB.primeCompl Bp PiB hPiB hdisj
  have hstrict_Bp : StrictMono (fun i : Fin (l.length + 1) =>
      (⟨(l i).asIdeal.map ψ, hmap_prime i⟩ : PrimeSpectrum Bp)) := by
    intro i j hij
    have hlt := l.strictMono hij
    change (l i).asIdeal.map ψ < (l j).asIdeal.map ψ
    refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun hEq => ?_
    obtain ⟨a, ha_j, ha_not_i⟩ := SetLike.exists_of_lt hlt
    have ha_in : ψ a ∈ (l i).asIdeal.map ψ := hEq ▸ Ideal.mem_map_of_mem ψ ha_j
    let PiB := (l i).asIdeal.map (Ideal.Quotient.mk q0)
    haveI hPiB : PiB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hge_q0 i)
    have hdisj : Disjoint (pB.primeCompl : Set B) (PiB : Set B) := by
      rw [Set.disjoint_left]
      intro b hb1 hb2; exact hb1 (Ideal.map_mono (hle_p i) hb2)
    have haB_in : algebraMap B Bp (Ideal.Quotient.mk q0 a) ∈ PiB.map (algebraMap B Bp) := by
      have hEq' : (l i).asIdeal.map ψ = PiB.map (algebraMap B Bp) := (Ideal.map_map _ _).symm
      rw [← hEq']
      exact ha_in
    have haB_comap : Ideal.Quotient.mk q0 a ∈ PiB := by
      have hcomap := IsLocalization.comap_map_of_isPrime_disjoint pB.primeCompl Bp PiB hPiB hdisj
      rw [← hcomap]; exact haB_in
    have ha_comap : a ∈ PiB.comap (Ideal.Quotient.mk q0) := haB_comap
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, comap_mk_bot,
        sup_eq_left.mpr (hge_q0 i)] at ha_comap
    exact ha_not_i ha_comap
  let lBp : LTSeries (PrimeSpectrum Bp) :=
    { length := l.length
      toFun := fun i => ⟨(l i).asIdeal.map ψ, hmap_prime i⟩
      step := fun i => hstrict_Bp (by simp [Fin.lt_def]) }
  have hle_ht : (l.length : ℕ∞) ≤ (maximalIdeal Bp).primeHeight := by
    change (lBp.length : ℕ∞) ≤ Order.height (⟨maximalIdeal Bp, _⟩ : PrimeSpectrum Bp)
    refine Order.length_le_height (p := lBp) (x := ⟨maximalIdeal Bp, _⟩) ?_
    change (l.last).asIdeal.map ψ ≤ maximalIdeal Bp
    rw [hlast, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
  exact hgt (hle_ht.trans hht1)

private lemma krull_height_theorem :
    ∀ (r : ℕ) (A : Type) [CommRing A] [IsNoetherianRing A]
      (s : Finset A) (_ : s.card ≤ r) (p : Ideal A) [p.IsPrime],
      p ∈ (Ideal.span (s : Set A)).minimalPrimes → p.primeHeight ≤ r := by
  intro r
  induction r with
  | zero =>
    intro A _ _ s hs p hp hmin
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst hs0
    simp only [Finset.coe_empty, Ideal.span_empty] at hmin
    have h0 : p.primeHeight = 0 := by
      rw [Ideal.primeHeight_eq_zero_iff]
      exact ⟨⟨hp, bot_le⟩, fun q hq hqp => hmin.2 ⟨hq.1, bot_le⟩ hqp⟩
    rw [h0]; simp
  | succ r ih =>
    intro A _ _ s hs p hp hmin
    classical
    change Order.height (⟨p, hp⟩ : PrimeSpectrum A) ≤ (r + 1 : ℕ)
    rw [Order.height_le_iff']
    intro l hlast
    by_cases hl0 : l.length = 0
    · simp [hl0]
    · have hl_pos : 0 < l.length := Nat.pos_of_ne_zero hl0
      let p_prev := (l ⟨l.length - 1, by omega⟩).asIdeal
      haveI hp_prev_prime : p_prev.IsPrime := (l ⟨l.length - 1, by omega⟩).isPrime
      have hp_prev_lt : p_prev < p := by
        have hstep := l.step ⟨l.length - 1, by omega⟩
        have h2 : l ⟨(l.length - 1) + 1, by omega⟩ = l.last := by
          dsimp [RelSeries.last]; congr 1; ext; dsimp; omega
        change p_prev < (l ⟨(l.length - 1) + 1, by omega⟩).asIdeal at hstep
        rw [h2, hlast] at hstep
        exact hstep
      -- By Noetherianity of `A`, choose a maximal prime `q` with `p_prev ≤ q < p`
      let S : Set (Ideal A) := { q | q.IsPrime ∧ p_prev ≤ q ∧ q < p }
      have hS_ne : S.Nonempty := ⟨p_prev, hp_prev_prime, le_rfl, hp_prev_lt⟩
      obtain ⟨q_sub, hqS, hq_max⟩ := set_has_maximal_iff_noetherian.mpr
        (inferInstanceAs (IsNoetherianRing A)) S hS_ne
      let q : Ideal A := q_sub
      haveI hq_prime : q.IsPrime := hqS.1
      have hprev_le_q : p_prev ≤ q := hqS.2.1
      have hq_lt_p : q < p := hqS.2.2
      have hq_cover : ∀ Q : Ideal A, Q.IsPrime → q < Q → Q ≤ p → Q = p := by
        intro Q hQ hqQ hQp
        apply Classical.byContradiction; intro hne
        have hQS : Q ∈ S := ⟨hQ, hprev_le_q.trans hqQ.le, lt_of_le_of_ne hQp hne⟩
        exact hq_max Q hQS hqQ
      -- Some `x ∈ s` satisfies `x ∉ q`
      obtain ⟨x, hx_s, hx_not_q⟩ : ∃ x ∈ s, x ∉ q := by
        apply Classical.byContradiction; intro hall; push_neg at hall
        have hle : Ideal.span (s : Set A) ≤ q := Ideal.span_le.mpr hall
        exact not_le_of_gt hq_lt_p (hmin.2 ⟨hq_prime, hle⟩ hq_lt_p.le)
      -- In `A_p`, `p A_p` is the unique prime over `q A_p + (x)`!
      let s' : Finset A := s.erase x
      have hs'_card : s'.card ≤ r := by
        have hcard : s'.card + 1 = s.card := Finset.card_erase_add_one hx_s
        omega
      -- Every `a ∈ s'` has a power in `(q + (x))` localized at `p`, i.e., `u * a^k ∈ q + (x)` for some `u ∉ p`
      have hrad : ∀ a ∈ s', ∃ (k : ℕ) (u : A), u ∉ p ∧ u * a ^ k ∈ q ⊔ Ideal.span ({x} : Set A) := by
        intro a ha
        let Ap := Localization.AtPrime p
        let toAp := algebraMap A Ap
        let JAp : Ideal Ap := (q ⊔ Ideal.span ({x} : Set A)).map toAp
        have hJAp_le : JAp ≤ maximalIdeal Ap := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]
          refine Ideal.map_mono (sup_le hq_lt_p.le ?_)
          rw [Ideal.span_singleton_le_iff_mem]
          exact hmin.1.2 (Ideal.subset_span hx_s)
        have hrad_eq : JAp.radical = maximalIdeal Ap := by
          rw [Ideal.radical_eq_sInf]
          apply le_antisymm
          · exact sInf_le ⟨hJAp_le, (IsLocalRing.maximalIdeal.isMaximal Ap).isPrime⟩
          · refine le_sInf fun P ⟨hJP, hP_prime⟩ => ?_
            let P0 := P.comap toAp
            haveI : P0.IsPrime := Ideal.IsPrime.comap toAp
            have hP0_le_p : P0 ≤ p := by
              intro z hz
              apply Classical.byContradiction; intro hnot
              exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hz
                (IsLocalization.map_units Ap (⟨z, hnot⟩ : p.primeCompl)))
            have hq_le_P0 : q ≤ P0 := fun z hz => hJP (Ideal.mem_map_of_mem toAp (Ideal.mem_sup_left hz))
            have hx_in_P0 : x ∈ P0 := hJP (Ideal.mem_map_of_mem toAp (Ideal.mem_sup_right (Ideal.subset_span rfl)))
            have hq_lt_P0 : q < P0 := lt_of_le_of_ne hq_le_P0 (fun hEq => hx_not_q (hEq ▸ hx_in_P0))
            have hP0_eq_p : P0 = p := hq_cover P0 inferInstance hq_lt_P0 hP0_le_p
            have hmap := IsLocalization.map_comap p.primeCompl Ap P
            rw [← hmap]
            change maximalIdeal Ap ≤ P0.map toAp
            rw [hP0_eq_p, Localization.AtPrime.map_eq_maximalIdeal]
        have ha_mem : toAp a ∈ JAp.radical := by
          rw [hrad_eq, ← Localization.AtPrime.map_eq_maximalIdeal]
          exact Ideal.mem_map_of_mem toAp (hmin.1.2 (Ideal.subset_span (Finset.mem_of_mem_erase ha)))
        obtain ⟨k, hk⟩ := ha_mem
        rw [← map_pow] at hk
        obtain ⟨⟨⟨w, hw⟩, t⟩, ht⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl Ap).mp hk
        have heq : toAp (t.1 * a ^ k) = toAp w := by rw [map_mul, mul_comm]; exact ht
        obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists p.primeCompl Ap).mp heq
        refine ⟨k, u.1 * t.1, p.primeCompl.mul_mem u.2 t.2, ?_⟩
        rw [mul_assoc, hu]
        exact Ideal.mul_mem_left _ _ hw
      -- For each `a ∈ s'`, write `u_a * a^{k_a} = y_a + c_a * x` with `y_a ∈ q`, `u_a ∉ p`
      have hdecomp : ∀ a : s', ∃ (k : ℕ) (u y c : A), u ∉ p ∧ y ∈ q ∧ u * a.1 ^ k = y + c * x := by
        intro ⟨a, ha⟩
        obtain ⟨k, u, hu, hmem⟩ := hrad a ha
        rw [Submodule.mem_sup] at hmem
        obtain ⟨y, hy, z, hz, hyz⟩ := hmem
        rw [Ideal.mem_span_singleton] at hz
        obtain ⟨c, rfl⟩ := hz
        exact ⟨k, u, y, c, hu, hy, by rw [← hyz, mul_comm]⟩
      choose k_fun u_fun y_fun c_fun hu_not hy_in heq_fun using hdecomp
      let t : Finset A := s'.attach.image y_fun
      have ht_card : t.card ≤ r := (Finset.card_image_le).trans (by simpa using hs'_card)
      have ht_le_q : Ideal.span (t : Set A) ≤ q := by
        rw [Ideal.span_le]
        intro y hy
        simp only [t, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and] at hy
        obtain ⟨a, rfl⟩ := hy
        exact hy_in a
      -- Let `q'` be a minimal prime of `Ideal.span t` contained in `q`
      obtain ⟨q', hq'_min, hq'_le_q⟩ := exists_minimalPrime_le ht_le_q
      haveI hq'_prime : q'.IsPrime := hq'_min.1.1
      -- Show `q' = q` by applying `krull_pit` to `p / q'` over `(x̄)` in `A / q'`!
      have hq'_eq_q : q' = q := by
        let B := A ⧸ q'
        haveI : IsNoetherianRing B := Ideal.Quotient.isNoetherianRing q'
        let π := Ideal.Quotient.mk q'
        let pB := p.map π
        haveI hpB_prime : pB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hq'_le_q.trans hq_lt_p.le)
        have hpB_min : pB ∈ (Ideal.span ({π x} : Set B)).minimalPrimes := by
          refine ⟨⟨hpB_prime, (Ideal.span_singleton_le_iff_mem _).mpr
            (Ideal.mem_map_of_mem π (hmin.1.2 (Ideal.subset_span hx_s)))⟩,
            fun P ⟨hP_prime, hP_le⟩ hPle => ?_⟩
          let P0 := P.comap π
          haveI : P0.IsPrime := Ideal.IsPrime.comap π
          have hq'_le_P0 : q' ≤ P0 := fun z hz => by
            change π z ∈ P; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz]; exact P.zero_mem
          have hP0_le_p : P0 ≤ p := by
            intro z hz
            have h1 : z ∈ pB.comap π := hPle hz
            rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective, comap_mk_bot,
                sup_eq_left.mpr (hq'_le_q.trans hq_lt_p.le)] at h1
            exact h1
          have hx_P0 : x ∈ P0 := hP_le (Ideal.subset_span rfl)
          have hs_le_P0 : Ideal.span (s : Set A) ≤ P0 := by
            rw [Ideal.span_le]
            intro a ha
            by_cases hax : a = x
            · exact hax ▸ hx_P0
            · have ha' : a ∈ s' := Finset.mem_erase.mpr ⟨hax, ha⟩
              let a' : s' := ⟨a, ha'⟩
              have hy_P0 : y_fun a' ∈ P0 := hq'_le_P0 (hq'_min.1.2 (Ideal.subset_span
                (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a', Finset.mem_attach _ _, rfl⟩))))
              have hprod : u_fun a' * a ^ k_fun a' ∈ P0 := by
                rw [show u_fun a' * a ^ k_fun a' = y_fun a' + c_fun a' * x from heq_fun a']
                exact Ideal.add_mem _ hy_P0 (Ideal.mul_mem_left _ _ hx_P0)
              have hu_not_P0 : u_fun a' ∉ P0 := fun huP => hu_not a' (hP0_le_p huP)
              have hpow_P0 : a ^ k_fun a' ∈ P0 := (Ideal.IsPrime.mem_or_mem inferInstance hprod).resolve_left hu_not_P0
              exact Ideal.IsPrime.mem_of_pow_mem inferInstance _ hpow_P0
          have hp_le_P0 : p ≤ P0 := hmin.2 ⟨inferInstance, hs_le_P0⟩ hP0_le_p
          rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective P]
          exact Ideal.map_mono hp_le_P0
        have hht1 : pB.primeHeight ≤ 1 := krull_pit (π x) pB hpB_min
        apply Classical.byContradiction; intro hne
        have hq'_lt_q : q' < q := lt_of_le_of_ne hq'_le_q hne
        let qB := q.map π
        haveI hqB_prime : qB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hq'_le_q)
        haveI hbotB_prime : (⊥ : Ideal B).IsPrime := by
          have : IsDomain B := Ideal.Quotient.isDomain q'
          exact Ideal.bot_prime
        have hbot_lt_qB : (⊥ : Ideal B) < qB := by
          rw [bot_lt_iff_ne_bot]
          intro h0
          obtain ⟨z, hz_q, hz_not⟩ := SetLike.exists_of_lt hq'_lt_q
          have : π z = 0 := Ideal.mem_bot.mp (h0 ▸ Ideal.mem_map_of_mem π hz_q)
          exact hz_not (Ideal.Quotient.eq_zero_iff_mem.mp this)
        have hqB_lt_pB : qB < pB := by
          refine lt_of_le_of_ne (Ideal.map_mono hq_lt_p.le) fun hEq => ?_
          have hx_in : π x ∈ qB := hEq ▸ Ideal.mem_map_of_mem π (hmin.1.2 (Ideal.subset_span hx_s))
          have hx_comap : x ∈ qB.comap π := hx_in
          rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective, comap_mk_bot,
              sup_eq_left.mpr hq'_le_q] at hx_comap
          exact hx_not_q hx_comap
        have h1 := Ideal.primeHeight_add_one_le_of_lt hbot_lt_qB
        have h2 := Ideal.primeHeight_add_one_le_of_lt hqB_lt_pB
        have hge2 : (2 : ℕ∞) ≤ pB.primeHeight := by
          calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
            _ ≤ (⊥ : Ideal B).primeHeight + 1 + 1 := add_le_add_right (add_le_add_right (zero_le _) 1) 1
            _ ≤ qB.primeHeight + 1 := add_le_add_right h1 1
            _ ≤ pB.primeHeight := h2
        exact absurd (le_trans hge2 hht1) (by norm_num)
      -- By IH, `q.primeHeight ≤ r`!
      have hq_min : q ∈ (Ideal.span (t : Set A)).minimalPrimes := hq'_eq_q ▸ hq'_min
      have hq_ht : q.primeHeight ≤ r := ih A t ht_card q hq_min
      -- `l.eraseLast` has length `l.length - 1` and ends at `p_prev ≤ q`
      let l' := l.eraseLast
      have hl'_len : l'.length = l.length - 1 := by simp [l']
      have hl'_last : l'.last.asIdeal = p_prev := by
        dsimp [l', RelSeries.last, RelSeries.eraseLast, p_prev]
      have hle_q : (l'.length : ℕ∞) ≤ q.primeHeight := by
        change (l'.length : ℕ∞) ≤ Order.height (⟨q, hq_prime⟩ : PrimeSpectrum A)
        refine Order.length_le_height (p := l') (x := ⟨q, hq_prime⟩) ?_
        change l'.last.asIdeal ≤ q
        rw [hl'_last]; exact hprev_le_q
      have hle_r : (l.length - 1 : ℕ) ≤ r := by
        have : ((l.length - 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := by
          rw [← hl'_len]; exact hle_q.trans hq_ht
        exact_mod_cast this
      have hle_r1 : l.length ≤ r + 1 := by omega
      exact_mod_cast hle_r1

private lemma ringKrullDim_ne_top_of_isNoetherianLocal (A : Type) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] : ringKrullDim A ≠ ⊤ := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (maximalIdeal A)
  have hm_min : maximalIdeal A ∈ (Ideal.span (s : Set A)).minimalPrimes := by
    have hs' : Ideal.span (s : Set A) = maximalIdeal A := hs
    rw [hs']
    exact ⟨⟨(IsLocalRing.maximalIdeal.isMaximal A).isPrime, le_rfl⟩, fun _ h _ => h.2⟩
  have hht : (maximalIdeal A).primeHeight ≤ s.card := krull_height_theorem s.card A s le_rfl _ hm_min
  have hdim_le : ringKrullDim A ≤ (s.card : ℕ) := by
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
    have h1 : (l.length : ℕ∞) ≤ (maximalIdeal A).primeHeight := by
      change (l.length : ℕ∞) ≤ Order.height (⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ : PrimeSpectrum A)
      exact Order.length_le_height (p := l) (IsLocalRing.le_maximalIdeal l.last.isPrime.ne_top)
    exact h1.trans hht
  intro htop
  rw [htop] at hdim_le
  exact ENat.coe_ne_top s.card (top_le_iff.mp (WithBot.coe_le_coe.mp hdim_le))

private lemma ringKrullDim_eq_primeHeight_maximalIdeal (A : Type) [CommRing A] [IsLocalRing A] :
    ringKrullDim A = (maximalIdeal A).primeHeight := by
  apply le_antisymm
  · rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
    exact Order.length_le_height (p := l)
      (x := (⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ : PrimeSpectrum A))
      (IsLocalRing.le_maximalIdeal l.last.isPrime.ne_top)
  · exact Ideal.primeHeight_le_ringKrullDim

private lemma exists_sop_of_isNoetherianLocal :
    ∀ (d : ℕ) (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      (maximalIdeal A).primeHeight ≤ d →
      ∃ s : Finset A, s.card ≤ d ∧ maximalIdeal A ∈ (Ideal.span (s : Set A)).minimalPrimes := by
  intro d
  induction d with
  | zero =>
    intro A _ _ _ hd
    refine ⟨∅, by simp, ?_⟩
    simp only [Finset.coe_empty, Ideal.span_empty]
    have h0 : (maximalIdeal A).primeHeight = 0 := le_antisymm hd (zero_le _)
    rw [Ideal.primeHeight_eq_zero_iff] at h0
    exact ⟨⟨(IsLocalRing.maximalIdeal.isMaximal A).isPrime, bot_le⟩,
      fun q hq hqm => h0.2 ⟨hq.1, bot_le⟩ hqm⟩
  | succ d ih =>
    intro A _ _ _ hd
    classical
    let m := maximalIdeal A
    by_cases hle_d : m.primeHeight ≤ d
    · obtain ⟨s, hs_card, hs_min⟩ := ih A hle_d
      exact ⟨s, hs_card.trans (Nat.le_succ d), hs_min⟩
    · -- `m.primeHeight = d + 1 > 0`, so `m` is not a minimal prime
      have hm_not_min : m ∉ minimalPrimes A := by
        intro hmin
        have h0 : m.primeHeight = 0 := by
          rw [Ideal.primeHeight_eq_zero_iff]
          exact hmin
        rw [h0] at hle_d
        exact hle_d (zero_le _)
      have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
      let Smin : Finset (Ideal A) := hfin.toFinset
      have hnot_sub : ¬ (m : Set A) ⊆ ⋃ q ∈ Smin, (q : Set A) := by
        intro hsub
        have hmem := (Ideal.subset_union_prime (s := Smin) (f := id) ⊥ ⊥ (fun q hq _ _ =>
          (hfin.mem_toFinset.mp hq).1.1)).mp (by simpa using hsub)
        obtain ⟨q, hq_in, hm_le_q⟩ := hmem
        have hq_min := hfin.mem_toFinset.mp hq_in
        have hq_le_m : q ≤ m := IsLocalRing.le_maximalIdeal hq_min.1.1.ne_top
        have hEq : q = m := le_antisymm hq_le_m hm_le_q
        exact hm_not_min (hEq ▸ hq_min)
      obtain ⟨x, hx_m, hx_not⟩ := Set.not_subset.mp hnot_sub
      simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop, not_exists, not_and] at hx_not
      -- Pass to `A / (x)` which is Noetherian local with `m/(x)` of height `≤ d`
      let Ax := A ⧸ Ideal.span ({x} : Set A)
      haveI : IsNoetherianRing Ax := Ideal.Quotient.isNoetherianRing _
      have hx_ne_top : Ideal.span ({x} : Set A) ≠ ⊤ := fun htop =>
        (IsLocalRing.maximalIdeal.isMaximal A).ne_top
          (top_le_iff.mp (htop ▸ (Ideal.span_singleton_le_iff_mem m).mpr hx_m))
      haveI : Nontrivial Ax := Ideal.Quotient.nontrivial hx_ne_top
      haveI : IsLocalRing Ax := by
        refine IsLocalRing.of_nonunits_add fun {a b} ha hb => ?_
        obtain ⟨r1, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨r2, rfl⟩ := Ideal.Quotient.mk_surjective b
        have hr1 : r1 ∈ m := by
          rw [IsLocalRing.mem_maximalIdeal]; intro hu; exact ha (hu.map (Ideal.Quotient.mk _))
        have hr2 : r2 ∈ m := by
          rw [IsLocalRing.mem_maximalIdeal]; intro hu; exact hb (hu.map (Ideal.Quotient.mk _))
        intro hu
        obtain ⟨c, hc⟩ := hu.exists_right_inv
        obtain ⟨r3, rfl⟩ := Ideal.Quotient.mk_surjective c
        have hmem : (r1 + r2) * r3 - 1 ∈ Ideal.span ({x} : Set A) := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, RingHom.map_mul, RingHom.map_add,
              RingHom.map_one, hc, sub_self]
        have hmem_m : (r1 + r2) * r3 - 1 ∈ m :=
          ((Ideal.span_singleton_le_iff_mem m).mpr hx_m) hmem
        have h1 : (1 : A) ∈ m := by
          have hsub := Ideal.sub_mem m (Ideal.mul_mem_right r3 m (Ideal.add_mem m hr1 hr2)) hmem_m
          simpa only [sub_sub_cancel] using hsub
        exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
      have hmAx_eq : maximalIdeal Ax = m.map (Ideal.Quotient.mk (Ideal.span ({x} : Set A))) := by
        apply Ideal.IsMaximal.eq_of_le (IsLocalRing.maximalIdeal.isMaximal Ax)
        · exact (Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hx_m)).ne_top
        · intro y hy
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          have ha_m : a ∈ m := by
            rw [IsLocalRing.mem_maximalIdeal]; intro hu
            exact (IsLocalRing.mem_maximalIdeal _).mp hy (hu.map (Ideal.Quotient.mk _))
          exact Ideal.mem_map_of_mem _ ha_m
      have hmAx_ht : (maximalIdeal Ax).primeHeight ≤ d := by
        change Order.height (⟨maximalIdeal Ax, (IsLocalRing.maximalIdeal.isMaximal Ax).isPrime⟩ : PrimeSpectrum Ax) ≤ d
        rw [Order.height_le_iff']
        intro l hlast
        let π := Ideal.Quotient.mk (Ideal.span ({x} : Set A))
        have h0_prime : (l 0).asIdeal.comap π |>.IsPrime := Ideal.IsPrime.comap π
        obtain ⟨q0, hq0_min, hq0_le⟩ := exists_minimalPrime_le (I := (⊥ : Ideal A)) (p := (l 0).asIdeal.comap π) bot_le
        have hq0_lt : q0 < (l 0).asIdeal.comap π := by
          refine lt_of_le_of_ne hq0_le fun hEq => ?_
          have hx_in : x ∈ (l 0).asIdeal.comap π := by
            change Ideal.Quotient.mk (Ideal.span ({x} : Set A)) x ∈ (l 0).asIdeal
            have h0 : Ideal.Quotient.mk (Ideal.span ({x} : Set A)) x = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
            rw [h0]
            exact (l 0).asIdeal.zero_mem
          exact hx_not q0 (hfin.mem_toFinset.mpr hq0_min) (hEq ▸ hx_in)
        -- Prepend `q0` to `l.comap π` to get a chain of length `l.length + 1` in `A`
        let lA : LTSeries (PrimeSpectrum A) :=
          { length := l.length + 1
            toFun := Fin.cases ⟨q0, hq0_min.1.1⟩ (fun i => PrimeSpectrum.comap π (l i))
            step := fun i => by
              refine Fin.cases ?_ (fun j => ?_) i
              · exact hq0_lt
              · have hstep := l.step j
                change (l j.castSucc).asIdeal.comap π < (l j.succ).asIdeal.comap π
                refine lt_of_le_of_ne (Ideal.comap_mono hstep.le) fun hEq => ?_
                have := congr_arg (Ideal.map π) hEq
                rw [Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective,
                    Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective] at this
                exact ne_of_lt hstep (PrimeSpectrum.ext this) }
        have hle_m : (lA.length : ℕ∞) ≤ m.primeHeight := by
          change (lA.length : ℕ∞) ≤ Order.height (⟨m, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ : PrimeSpectrum A)
          refine Order.length_le_height (p := lA) (IsLocalRing.le_maximalIdeal lA.last.isPrime.ne_top)
        have hle_d1 : ((l.length + 1 : ℕ) : ℕ∞) ≤ ((d + 1 : ℕ) : ℕ∞) := hle_m.trans hd
        have : l.length + 1 ≤ d + 1 := by exact_mod_cast hle_d1
        exact_mod_cast (show l.length ≤ d by omega)
      obtain ⟨t, ht_card, ht_min⟩ := ih Ax hmAx_ht
      have hlift : ∀ y : Ax, ∃ a : A, Ideal.Quotient.mk (Ideal.span ({x} : Set A)) a = y :=
        fun y => Ideal.Quotient.mk_surjective y
      choose lift hlift_eq using hlift
      let s : Finset A := insert x (t.image lift)
      refine ⟨s, ?_, ?_⟩
      · calc s.card ≤ (t.image lift).card + 1 := Finset.card_insert_le _ _
          _ ≤ t.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ d + 1 := Nat.add_le_add_right ht_card 1
      · refine ⟨⟨(IsLocalRing.maximalIdeal.isMaximal A).isPrime, ?_⟩, fun P ⟨hP_prime, hsP⟩ hPm => ?_⟩
        · rw [Ideal.span_le]
          intro a ha
          simp only [s, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
            Finset.mem_coe] at ha
          rcases ha with rfl | ⟨y, hy, rfl⟩
          · exact hx_m
          · have hy_mem : y ∈ maximalIdeal Ax := ht_min.1.2 (Ideal.subset_span hy)
            rw [hmAx_eq] at hy_mem
            have hcomap : lift y ∈ (m.map (Ideal.Quotient.mk (Ideal.span ({x} : Set A)))).comap
                (Ideal.Quotient.mk (Ideal.span ({x} : Set A))) := by
              rw [Ideal.mem_comap, hlift_eq]; exact hy_mem
            rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, comap_mk_bot,
                sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem m).mpr hx_m)] at hcomap
            exact hcomap
        · let π := Ideal.Quotient.mk (Ideal.span ({x} : Set A))
          have hx_in_P : x ∈ P := hsP (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
          let PAx := P.map π
          haveI : PAx.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hx_in_P)
          have ht_le_PAx : Ideal.span (t : Set Ax) ≤ PAx := by
            rw [Ideal.span_le]
            intro y hy
            rw [← hlift_eq y]
            exact Ideal.mem_map_of_mem π (hsP (Ideal.subset_span
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift hy)))))
          have hPAx_le : PAx ≤ maximalIdeal Ax := by
            rw [hmAx_eq]; exact Ideal.map_mono hPm
          have hmAx_le_PAx : maximalIdeal Ax ≤ PAx := ht_min.2 ⟨inferInstance, ht_le_PAx⟩ hPAx_le
          intro a ha
          have ha_in : π a ∈ PAx := hmAx_le_PAx (hmAx_eq ▸ Ideal.mem_map_of_mem π ha)
          have ha_comap : a ∈ PAx.comap π := ha_in
          rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective, comap_mk_bot,
              sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hx_in_P)] at ha_comap
          exact ha_comap

private lemma poly_prime_over_maximal_cases {A : Type} [CommRing A] [IsLocalRing A]
    (Q : Ideal (Polynomial A)) [hQ : Q.IsPrime]
    (hQ_over : Q.comap Polynomial.C = maximalIdeal A) :
    Q = (maximalIdeal A).map Polynomial.C ∨
      ∃ f : Polynomial A, f.Monic ∧ f ∈ Q ∧
        Irreducible (f.map (Ideal.Quotient.mk (maximalIdeal A))) ∧
        Q = (maximalIdeal A).map Polynomial.C ⊔ Ideal.span ({f} : Set (Polynomial A)) := by
  classical
  let m := maximalIdeal A
  let κ := A ⧸ m
  letI : Field κ := Ideal.Quotient.field m
  let π : Polynomial A →+* Polynomial κ := Polynomial.mapRingHom (Ideal.Quotient.mk m)
  have hπ_surj : Function.Surjective π := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hπ_ker : RingHom.ker π = m.map Polynomial.C := by
    ext g
    rw [RingHom.mem_ker]
    constructor
    · intro hg
      rw [g.as_sum_range_C_mul_X_pow]
      apply Ideal.sum_mem
      intro i _
      have hci : Ideal.Quotient.mk m (g.coeff i) = 0 := by
        have := congr_arg (fun p : Polynomial κ => p.coeff i) hg
        simpa [π, Polynomial.coeff_map] using this
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem Polynomial.C
        (Ideal.Quotient.eq_zero_iff_mem.mp hci))
    · intro hg
      refine Submodule.span_induction (fun p hp => ?_) (by simp)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hg
      rcases hp with ⟨a, ha, rfl⟩
      have h0 : Ideal.Quotient.mk m a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
      simp [π, Polynomial.coe_mapRingHom, Polynomial.map_C]
      exact h0
  have hker_le : RingHom.ker π ≤ Q := by
    rw [hπ_ker, Ideal.map_le_iff_le_comap, hQ_over]
  let Qbar : Ideal (Polynomial κ) := Q.map π
  haveI hQbar_prime : Qbar.IsPrime := Ideal.map_isPrime_of_surjective hπ_surj hker_le
  by_cases hbot : Qbar = ⊥
  · left
    have hQ_le : Q ≤ m.map Polynomial.C := by
      rw [← hπ_ker]
      have h1 : Q ≤ Qbar.comap π := Ideal.le_comap_map
      rw [hbot] at h1
      intro g hg
      have : π g = 0 := Ideal.mem_bot.mp (h1 hg)
      exact this
    exact le_antisymm hQ_le (hπ_ker ▸ hker_le)
  · right
    obtain ⟨g0, hg0⟩ := IsPrincipalIdealRing.principal Qbar
    have hg0_ne : g0 ≠ 0 := by
      intro h0; subst h0; apply hbot; rw [hg0]; exact Ideal.span_singleton_eq_bot.mpr rfl
    let fbar : Polynomial κ := Polynomial.C (g0.leadingCoeff)⁻¹ * g0
    have hfbar_monic : fbar.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne)]
    have hQbar_eq : Qbar = Ideal.span ({fbar} : Set (Polynomial κ)) := by
      rw [hg0]
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem]
        have : g0 = Polynomial.C g0.leadingCoeff * fbar := by
          simp only [fbar, ← mul_assoc, ← map_mul,
            mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne), map_one, one_mul]
        rw [this]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.mul_mem_left _ _ (Submodule.subset_span rfl)
    have hfbar_irr : Irreducible fbar := by
      have hprime_fbar : Prime fbar :=
        (Ideal.span_singleton_prime hfbar_monic.ne_zero).mp (hQbar_eq ▸ hQbar_prime)
      exact hprime_fbar.irreducible
    -- Lift `fbar` to a monic polynomial `f ∈ Polynomial A`
    let deg := fbar.natDegree
    have hlift_coeff : ∀ i : ℕ, ∃ a : A, Ideal.Quotient.mk m a = fbar.coeff i :=
      fun i => Ideal.Quotient.mk_surjective (fbar.coeff i)
    choose coeffA hcoeffA using hlift_coeff
    let f : Polynomial A :=
      Polynomial.X ^ deg + ∑ i ∈ Finset.range deg, Polynomial.C (coeffA i) * Polynomial.X ^ i
    have hf_monic : f.Monic := by
      have hdeg_sum : (∑ i ∈ Finset.range deg, Polynomial.C (coeffA i) * Polynomial.X ^ i).degree <
          (Polynomial.X ^ deg : Polynomial A).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        have hbot : (⊥ : WithBot ℕ) < (deg : WithBot ℕ) := WithBot.bot_lt_coe deg
        rw [Finset.sup_lt_iff hbot]
        intro i hi
        rw [Finset.mem_range] at hi
        refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i (coeffA i)) ?_
        exact WithBot.coe_lt_coe.mpr hi
      exact (Polynomial.monic_X_pow deg).add_of_left hdeg_sum
    have hπf : π f = fbar := by
      ext i
      simp only [π, Polynomial.coe_mapRingHom, Polynomial.coeff_map, f, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [map_add, map_sum]
      by_cases hi : i < deg
      · have hne : i ≠ deg := Nat.ne_of_lt hi
        simp only [if_neg hne, map_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · simpa using hcoeffA i
        · intro j _ hji; simp [hji.symm]
        · intro hn; exact absurd (Finset.mem_range.mpr hi) hn
      · by_cases heq : i = deg
        · subst heq
          simp only [↓reduceIte, map_one]
          have hsum0 : ∑ x ∈ Finset.range deg,
              (Ideal.Quotient.mk m) (if deg = x then coeffA x else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j hj
            rw [Finset.mem_range] at hj
            simp [Nat.ne_of_gt hj]
          rw [hsum0, add_zero]
          exact hfbar_monic.coeff_natDegree.symm
        · have hgt : deg < i := by omega
          simp only [if_neg heq, map_zero, zero_add]
          have hsum0 : ∑ x ∈ Finset.range deg,
              (Ideal.Quotient.mk m) (if i = x then coeffA x else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j hj
            rw [Finset.mem_range] at hj
            simp [show i ≠ j by omega]
          rw [hsum0]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
    have hf_in_Q : f ∈ Q := by
      have h1 : f ∈ Qbar.comap π := by
        change π f ∈ Qbar
        rw [hπf, hQbar_eq]
        exact Ideal.subset_span rfl
      rw [Ideal.comap_map_of_surjective π hπ_surj Q] at h1
      change f ∈ Q ⊔ RingHom.ker π at h1
      rw [sup_eq_left.mpr hker_le] at h1
      exact h1
    refine ⟨f, hf_monic, hf_in_Q, ?_, ?_⟩
    · have hπf' : Polynomial.map (Ideal.Quotient.mk m) f = fbar := hπf
      rw [hπf']; exact hfbar_irr
    · apply le_antisymm
      · intro g hg
        have hπg : π g ∈ Ideal.span ({fbar} : Set (Polynomial κ)) := hQbar_eq ▸ Ideal.mem_map_of_mem π hg
        rw [Ideal.mem_span_singleton] at hπg
        obtain ⟨qbar, hqbar⟩ := hπg
        obtain ⟨q, rfl⟩ := hπ_surj qbar
        have hsub : g - f * q ∈ RingHom.ker π := by
          rw [RingHom.mem_ker, map_sub, map_mul, hπf, hqbar, sub_self]
        rw [hπ_ker] at hsub
        rw [show g = (g - f * q) + f * q by ring]
        exact Ideal.add_mem _ (Ideal.mem_sup_left hsub)
          (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
      · exact sup_le (hπ_ker ▸ hker_le) ((Ideal.span_singleton_le_iff_mem Q).mpr hf_in_Q)

private lemma primeHeight_poly_over_maximal_le {A : Type} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A]
    (Q : Ideal (Polynomial A)) [hQ : Q.IsPrime]
    (hQ_over : Q.comap Polynomial.C = maximalIdeal A) :
    (Q = (maximalIdeal A).map Polynomial.C → Q.primeHeight ≤ (maximalIdeal A).primeHeight) ∧
    (Q.primeHeight ≤ (maximalIdeal A).primeHeight + 1) := by
  classical
  let m := maximalIdeal A
  have hne_top : m.primeHeight ≠ ⊤ := by
    have h1 := ringKrullDim_ne_top_of_isNoetherianLocal A
    rw [ringKrullDim_eq_primeHeight_maximalIdeal] at h1
    intro htop; apply h1; rw [htop]; rfl
  lift m.primeHeight to ℕ using hne_top with d hd
  obtain ⟨s, hs_card, hs_min⟩ := exists_sop_of_isNoetherianLocal d A (by rw [← hd])
  have hmap_min : m.map Polynomial.C ∈
      (Ideal.span ((s.image Polynomial.C : Finset (Polynomial A)) : Set (Polynomial A))).minimalPrimes := by
    have hspan_eq : Ideal.span ((s.image Polynomial.C : Finset (Polynomial A)) : Set (Polynomial A)) =
        (Ideal.span (s : Set A)).map Polynomial.C := by
      rw [Ideal.map_span, Finset.coe_image]
    rw [hspan_eq]
    haveI hmC_prime : (m.map Polynomial.C).IsPrime := by
      let π : Polynomial A →+* Polynomial (A ⧸ m) := Polynomial.mapRingHom (Ideal.Quotient.mk m)
      have hker : RingHom.ker π = m.map Polynomial.C := by
        ext g; rw [RingHom.mem_ker]; constructor
        · intro hg
          rw [g.as_sum_range_C_mul_X_pow]
          apply Ideal.sum_mem; intro i _
          have hci : Ideal.Quotient.mk m (g.coeff i) = 0 := by
            have := congr_arg (fun p : Polynomial (A ⧸ m) => p.coeff i) hg
            simpa [π, Polynomial.coeff_map] using this
          exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem Polynomial.C
            (Ideal.Quotient.eq_zero_iff_mem.mp hci))
        · intro hg
          refine Submodule.span_induction (fun p hp => ?_) (by simp)
            (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
            (fun c a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hg
          rcases hp with ⟨a, ha, rfl⟩
          simp [π, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      rw [← hker]
      haveI : Field (A ⧸ m) := Ideal.Quotient.field m
      exact RingHom.ker_isPrime π
    refine ⟨⟨hmC_prime, Ideal.map_mono hs_min.1.2⟩, fun P ⟨hP_prime, hleP⟩ hPmC => ?_⟩
    have hP0_ge : Ideal.span (s : Set A) ≤ P.comap Polynomial.C := Ideal.map_le_iff_le_comap.mp hleP
    have hP0_le : P.comap Polynomial.C ≤ m := by
      intro a ha
      have h1 : Polynomial.C a ∈ m.map Polynomial.C := hPmC ha
      have h2 : (m.map Polynomial.C).comap Polynomial.C = m := by
        ext b; simp only [Ideal.mem_comap]
        constructor
        · intro hb
          let π : Polynomial A →+* Polynomial (A ⧸ m) := Polynomial.mapRingHom (Ideal.Quotient.mk m)
          have h0 : π (Polynomial.C b) = 0 := by
            refine Submodule.span_induction (fun p hp => ?_) (by simp)
              (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
              (fun c u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hb
            rcases hp with ⟨x, hx, rfl⟩
            simp [π, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
          have hc0 := congr_arg (fun p : Polynomial (A ⧸ m) => p.coeff 0) h0
          simpa [π, Ideal.Quotient.eq_zero_iff_mem] using hc0
        · intro hb; exact Ideal.mem_map_of_mem Polynomial.C hb
      rw [← h2]; exact h1
    have hm_le_P0 : m ≤ P.comap Polynomial.C := hs_min.2 ⟨Ideal.IsPrime.comap _, hP0_ge⟩ hP0_le
    exact Ideal.map_le_iff_le_comap.mpr hm_le_P0
  haveI : (m.map Polynomial.C).IsPrime := hmap_min.1.1
  have hmC_ht : (m.map Polynomial.C).primeHeight ≤ d :=
    krull_height_theorem d (Polynomial A) (s.image Polynomial.C)
      (Finset.card_image_le.trans hs_card) (m.map Polynomial.C) hmap_min
  constructor
  · intro hEq
    subst hEq; rw [← hd]; exact hmC_ht
  · rcases poly_prime_over_maximal_cases Q hQ_over with rfl | ⟨f, _, hfQ, _, hQ_eq⟩
    · rw [← hd]; exact hmC_ht.trans le_self_add
    · let sQ : Finset (Polynomial A) := insert f (s.image Polynomial.C)
      have hsQ_card : sQ.card ≤ d + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hs_card) 1)
      have hQ_min : Q ∈ (Ideal.span (sQ : Set (Polynomial A))).minimalPrimes := by
        refine ⟨⟨hQ, ?_⟩, fun P ⟨hP_prime, hsQP⟩ hPQ => ?_⟩
        · rw [Ideal.span_le]
          intro g hg
          simp only [sQ, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
            Finset.mem_coe] at hg
          rcases hg with rfl | ⟨a, ha, rfl⟩
          · exact hfQ
          · exact hQ_eq ▸ Ideal.mem_sup_left (Ideal.mem_map_of_mem Polynomial.C (hs_min.1.2 (Ideal.subset_span ha)))
        · have hs_le_P0 : Ideal.span (s : Set A) ≤ P.comap Polynomial.C := by
            rw [Ideal.span_le]; intro a ha
            exact hsQP (Ideal.subset_span (Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Polynomial.C ha))))
          have hP0_le_m : P.comap Polynomial.C ≤ m := by
            rw [show m = Q.comap Polynomial.C from hQ_over.symm]
            exact Ideal.comap_mono hPQ
          have hm_le_P0 : m ≤ P.comap Polynomial.C := hs_min.2 ⟨Ideal.IsPrime.comap _, hs_le_P0⟩ hP0_le_m
          rw [hQ_eq]
          refine sup_le (Ideal.map_le_iff_le_comap.mpr hm_le_P0) ?_
          rw [Ideal.span_singleton_le_iff_mem]
          exact hsQP (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
      have hQ_ht := krull_height_theorem (d + 1) (Polynomial A) sQ hsQ_card Q hQ_min
      rw [← hd]; simpa [Nat.cast_add, Nat.cast_one] using hQ_ht

/-! ### Part 2: Support and `supportDim` under `Polynomial` Base Change -/

private lemma comap_map_C_eq {A : Type} [CommRing A] (I : Ideal A) :
    (I.map Polynomial.C).comap Polynomial.C = I := by
  ext a
  simp only [Ideal.mem_comap]
  constructor
  · intro ha
    let π : Polynomial A →+* Polynomial (A ⧸ I) := Polynomial.mapRingHom (Ideal.Quotient.mk I)
    have h0 : π (Polynomial.C a) = 0 := by
      refine Submodule.span_induction (fun p hp => ?_) (by simp)
        (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
        (fun c u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) ha
      rcases hp with ⟨x, hx, rfl⟩
      simp [π, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    have hc0 := congr_arg (fun p : Polynomial (A ⧸ I) => p.coeff 0) h0
    simpa [π, Ideal.Quotient.eq_zero_iff_mem] using hc0
  · intro ha; exact Ideal.mem_map_of_mem Polynomial.C ha

private lemma map_C_isPrime {A : Type} [CommRing A] (p : Ideal A) [hp : p.IsPrime] :
    (p.map Polynomial.C).IsPrime := by
  let π : Polynomial A →+* Polynomial (A ⧸ p) := Polynomial.mapRingHom (Ideal.Quotient.mk p)
  haveI : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  have hker : RingHom.ker π = p.map Polynomial.C := by
    ext g; rw [RingHom.mem_ker]; constructor
    · intro hg
      rw [g.as_sum_range_C_mul_X_pow]
      apply Ideal.sum_mem; intro i _
      have hci : Ideal.Quotient.mk p (g.coeff i) = 0 := by
        have := congr_arg (fun q : Polynomial (A ⧸ p) => q.coeff i) hg
        simpa [π, Polynomial.coeff_map] using this
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem Polynomial.C
        (Ideal.Quotient.eq_zero_iff_mem.mp hci))
    · intro hg
      refine Submodule.span_induction (fun q hq => ?_) (by simp)
        (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
        (fun c u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hg
      rcases hq with ⟨x, hx, rfl⟩
      simp [π, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  rw [← hker]
  exact RingHom.ker_isPrime π

private lemma mem_support_baseChange_iff {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (M : Type) [AddCommGroup M] [Module A M] (P : PrimeSpectrum B) :
    P ∈ Module.support B (B ⊗[A] M) ↔
      PrimeSpectrum.comap (algebraMap A B) P ∈ Module.support A M := by
  let p := P.asIdeal.comap (algebraMap A B)
  haveI : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
  let Ap := Localization.AtPrime p
  let BP := Localization.AtPrime P.asIdeal
  -- `Ap → BP` is a flat local homomorphism, hence faithfully flat
  let φ : Ap →+* BP := IsLocalization.lift (M := p.primeCompl)
    (g := (algebraMap B BP).comp (algebraMap A B)) (fun ⟨s, hs⟩ => by
      have hsP : algebraMap A B s ∈ P.asIdeal.primeCompl := hs
      exact IsLocalization.map_units BP ⟨algebraMap A B s, hsP⟩)
  letI : Algebra Ap BP := φ.toAlgebra
  haveI : IsScalarTower A Ap BP := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A BP a = φ (algebraMap A Ap a)
    rw [IsScalarTower.algebraMap_apply A B BP]
    dsimp only [φ]
    rw [IsLocalization.lift_eq]
    rfl
  haveI : IsLocalHom (algebraMap Ap BP) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨a, s, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    have ha_unit : IsUnit (algebraMap Ap BP (algebraMap A Ap a)) := by
      have h1 : algebraMap Ap BP (IsLocalization.mk' Ap a s) * algebraMap Ap BP (algebraMap A Ap s.1) =
          algebraMap Ap BP (algebraMap A Ap a) := by
        rw [← map_mul, mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
      rw [← h1]
      exact hx.mul ((IsLocalization.map_units Ap s).map _)
    have ha_not_p : a ∉ p := by
      intro hap
      have haP : algebraMap A B a ∈ P.asIdeal := hap
      have hmem : algebraMap B BP (algebraMap A B a) ∈ maximalIdeal BP := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ haP
      have hEq : algebraMap Ap BP (algebraMap A Ap a) = algebraMap B BP (algebraMap A B a) := by
        change φ (algebraMap A Ap a) = _
        dsimp only [φ]
        rw [IsLocalization.lift_eq]
        rfl
      rw [← hEq] at hmem
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem ha_unit
    have h1 : IsLocalization.mk' Ap a s * IsLocalization.mk' Ap s.1 (⟨a, ha_not_p⟩ : p.primeCompl) = 1 := by
      have hu : IsUnit (algebraMap A Ap (s.1 * a)) :=
        IsLocalization.map_units Ap (s * (⟨a, ha_not_p⟩ : p.primeCompl))
      apply hu.mul_right_cancel
      rw [one_mul, map_mul]
      calc (IsLocalization.mk' Ap a s * IsLocalization.mk' Ap s.1 (⟨a, ha_not_p⟩ : p.primeCompl)) *
              (algebraMap A Ap s.1 * algebraMap A Ap a)
          = (IsLocalization.mk' Ap a s * algebraMap A Ap s.1) *
              (IsLocalization.mk' Ap s.1 (⟨a, ha_not_p⟩ : p.primeCompl) * algebraMap A Ap a) := by ring
        _ = algebraMap A Ap a * algebraMap A Ap s.1 := by
            have hleft : IsLocalization.mk' Ap a s * algebraMap A Ap s.1 = algebraMap A Ap a := by
              rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
            have hright : IsLocalization.mk' Ap s.1 (⟨a, ha_not_p⟩ : p.primeCompl) * algebraMap A Ap a =
                algebraMap A Ap s.1 := by
              rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul]
              exact IsLocalization.mk'_mul_cancel_left (S := Ap) s.1 (⟨a, ha_not_p⟩ : p.primeCompl)
            rw [hleft, hright]
        _ = algebraMap A Ap s.1 * algebraMap A Ap a := mul_comm _ _
    exact isUnit_of_mul_eq_one _ _ h1
  haveI : Module.Flat Ap BP :=
    (Module.flat_iff_of_isLocalization (R := A) (S := Ap) p.primeCompl BP).mpr
      (Module.Flat.trans A B BP)
  haveI : Module.FaithfullyFlat Ap BP := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let eL : LocalizedModule P.asIdeal.primeCompl (B ⊗[A] M) ≃ₗ[BP]
      BP ⊗[Ap] LocalizedModule p.primeCompl M :=
    (LocalizedModule.equivTensorProduct P.asIdeal.primeCompl (B ⊗[A] M)).trans
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange A B BP BP M).trans
        (((TensorProduct.AlgebraTensorModule.cancelBaseChange A Ap BP BP M).symm).trans
          (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl BP BP)
            (LocalizedModule.equivTensorProduct p.primeCompl M).symm)))
  rw [Module.mem_support_iff, Module.mem_support_iff]
  constructor
  · intro hnt
    haveI : Nontrivial (LocalizedModule P.asIdeal.primeCompl (B ⊗[A] M)) := hnt
    haveI : Nontrivial (BP ⊗[Ap] LocalizedModule p.primeCompl M) := eL.injective.nontrivial
    apply Classical.byContradiction; intro hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    haveI : Subsingleton (LocalizedModule p.primeCompl M) := hsub
    exact not_subsingleton (BP ⊗[Ap] LocalizedModule p.primeCompl M) inferInstance
  · intro hnt
    haveI : Nontrivial (LocalizedModule p.primeCompl M) := hnt
    have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := Ap) (B := BP)
      (LocalizedModule p.primeCompl M)
    haveI : Nontrivial (BP ⊗[Ap] LocalizedModule p.primeCompl M) := hinj.nontrivial
    exact eL.symm.injective.nontrivial

private lemma iSup_add_one_le {ι : Type*} [Nonempty ι] (f : ι → ℕ∞) (c : ℕ∞)
    (h : ∀ i, f i + 1 ≤ c) : (⨆ i, f i) + 1 ≤ c := by
  cases c with
  | top => exact le_top
  | coe k =>
    have hpos : 1 ≤ k := by
      have h0 := h (Classical.arbitrary ι)
      cases hf : f (Classical.arbitrary ι) with
      | top => rw [hf, top_add] at h0; exact absurd (top_le_iff.mp h0) (WithTop.coe_ne_top)
      | coe m =>
        rw [hf, ← ENat.coe_one, ← ENat.coe_add] at h0
        have hm := ENat.coe_le_coe.mp h0
        omega
    have hsup_le : (⨆ i, f i) ≤ ((k - 1 : ℕ) : ℕ∞) := by
      refine iSup_le fun i => ?_
      have hi := h i
      cases hf : f i with
      | top => rw [hf, top_add] at hi; exact absurd (top_le_iff.mp hi) (WithTop.coe_ne_top)
      | coe m =>
        rw [hf, ← ENat.coe_one, ← ENat.coe_add] at hi
        have hm := ENat.coe_le_coe.mp hi
        exact ENat.coe_le_coe.mpr (by omega)
    have hstep : (⨆ i, f i) + 1 ≤ ((k - 1 : ℕ) : ℕ∞) + 1 := add_le_add hsup_le le_rfl
    have hrhs : ((k - 1 : ℕ) : ℕ∞) + 1 = (k : ℕ∞) := by
      rw [← ENat.coe_one, ← ENat.coe_add, Nat.sub_add_cancel hpos]
    exact hstep.trans_eq hrhs

private lemma supportDim_poly_loc {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (M : Type) [AddCommGroup M] [Module A M] [Nontrivial M]
    (Q : Ideal (Polynomial A)) [hQ : Q.IsPrime]
    (hQ_over : Q.comap Polynomial.C = maximalIdeal A) :
    (Q = (maximalIdeal A).map Polynomial.C →
      supportDim (Localization.AtPrime Q) ((Localization.AtPrime Q) ⊗[A] M) = supportDim A M) ∧
    (Q ≠ (maximalIdeal A).map Polynomial.C →
      supportDim (Localization.AtPrime Q) ((Localization.AtPrime Q) ⊗[A] M) = supportDim A M + 1) := by
  classical
  let B := Localization.AtPrime Q
  haveI : Module.Free A (Polynomial A) := Module.Free.of_basis (Polynomial.basisMonomials A)
  haveI : Module.Flat A (Polynomial A) := Module.Flat.of_free
  haveI : Module.Flat (Polynomial A) B := IsLocalization.flat B Q.primeCompl
  haveI : Module.Flat A B := Module.Flat.trans A (Polynomial A) B
  let m := maximalIdeal A
  -- Helper: `Module.support A M` is upward-closed and contains `m`
  have hsupp_up : ∀ {p1 p2 : PrimeSpectrum A}, p1 ≤ p2 →
      p1 ∈ Module.support A M → p2 ∈ Module.support A M := by
    intro p1 p2 hle hp1
    rw [Module.mem_support_iff'] at hp1 ⊢
    obtain ⟨x, hx⟩ := hp1
    exact ⟨x, fun r hr => hx r (fun h1 => hr (hle h1))⟩
  have hm_supp : (⟨m, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ : PrimeSpectrum A) ∈
      Module.support A M := by
    obtain ⟨p0, hp0⟩ := Set.nonempty_iff_ne_empty.mpr
      (mt (Module.support_eq_empty_iff (R := A) (M := M)).mp (not_subsingleton M))
    exact hsupp_up (IsLocalRing.le_maximalIdeal p0.isPrime.ne_top) hp0
  haveI : Nonempty (Module.support A M) := ⟨⟨_, hm_supp⟩⟩
  -- Helper: lift any prime `p ≤ m` of `A` to `p[X]_Q` in `Spec B`, lying over `p`
  let liftP : (p : PrimeSpectrum A) → PrimeSpectrum B := fun p =>
    letI := p.isPrime
    letI : (p.asIdeal.map Polynomial.C).IsPrime := map_C_isPrime p.asIdeal
    have hleQ : p.asIdeal.map Polynomial.C ≤ Q := by
      rw [Ideal.map_le_iff_le_comap, hQ_over]
      exact IsLocalRing.le_maximalIdeal p.isPrime.ne_top
    have hdisj : Disjoint (Q.primeCompl : Set (Polynomial A)) (p.asIdeal.map Polynomial.C : Set (Polynomial A)) := by
      rw [Set.disjoint_left]; intro f hf1 hf2; exact hf1 (hleQ hf2)
    ⟨(p.asIdeal.map Polynomial.C).map (algebraMap (Polynomial A) B),
     IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl B _ inferInstance hdisj⟩
  have hlift_over : ∀ p : PrimeSpectrum A,
      PrimeSpectrum.comap (algebraMap A B) (liftP p) = p := by
    intro p
    ext a
    change (algebraMap (Polynomial A) B) (Polynomial.C a) ∈
      (p.asIdeal.map Polynomial.C).map (algebraMap (Polynomial A) B) ↔ a ∈ p.asIdeal
    haveI := p.isPrime
    haveI : (p.asIdeal.map Polynomial.C).IsPrime := map_C_isPrime p.asIdeal
    have hleQ : p.asIdeal.map Polynomial.C ≤ Q := by
      rw [Ideal.map_le_iff_le_comap, hQ_over]
      exact IsLocalRing.le_maximalIdeal p.isPrime.ne_top
    have hdisj : Disjoint (Q.primeCompl : Set (Polynomial A)) (p.asIdeal.map Polynomial.C : Set (Polynomial A)) := by
      rw [Set.disjoint_left]; intro f hf1 hf2; exact hf1 (hleQ hf2)
    have hcomap := IsLocalization.comap_map_of_isPrime_disjoint Q.primeCompl B
      (p.asIdeal.map Polynomial.C) inferInstance hdisj
    have h1 : Polynomial.C a ∈ ((p.asIdeal.map Polynomial.C).map (algebraMap (Polynomial A) B)).comap
        (algebraMap (Polynomial A) B) ↔ Polynomial.C a ∈ p.asIdeal.map Polynomial.C := by rw [hcomap]
    simpa [comap_map_C_eq] using h1.trans (SetLike.ext_iff.mp (comap_map_C_eq p.asIdeal) a)
  have hlift_strict : StrictMono liftP := by
    intro p1 p2 hlt
    refine lt_of_le_of_ne (Ideal.map_mono (Ideal.map_mono hlt.le)) fun hEq => ?_
    have := congr_arg (PrimeSpectrum.comap (algebraMap A B)) hEq
    rw [hlift_over, hlift_over] at this
    exact ne_of_lt hlt this
  have hlift_supp : ∀ p ∈ Module.support A M, liftP p ∈ Module.support B (B ⊗[A] M) := by
    intro p hp
    rw [mem_support_baseChange_iff, hlift_over]
    exact hp
  -- Upper bound helper: for any chain `l` in `Module.support B (B ⊗[A] M)`,
  -- let `q0 = l 0 ∩ A ∈ support A M`. Pass to `A' = A / q0`!
  have hupper : ∀ (l : LTSeries (Module.support B (B ⊗[A] M))),
      (Q = m.map Polynomial.C → (l.length : WithBot ℕ∞) ≤ supportDim A M) ∧
      ((l.length : WithBot ℕ∞) ≤ supportDim A M + 1) := by
    intro l
    let P0 : PrimeSpectrum B := (l 0).1
    let q0 : Ideal A := P0.asIdeal.comap (algebraMap A B)
    haveI hq0_prime : q0.IsPrime := Ideal.IsPrime.comap _
    have hq0_supp : (⟨q0, hq0_prime⟩ : PrimeSpectrum A) ∈ Module.support A M :=
      (mem_support_baseChange_iff M P0).mp (l 0).2
    -- Every prime of `A / q0` lifts to a prime `≥ q0` in `Module.support A M`!
    let A' := A ⧸ q0
    haveI : IsNoetherianRing A' := Ideal.Quotient.isNoetherianRing q0
    haveI : Nontrivial A' := Ideal.Quotient.nontrivial hq0_prime.ne_top
    haveI : IsLocalRing A' := by
      refine IsLocalRing.of_nonunits_add fun {a b} ha hb => ?_
      obtain ⟨r1, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨r2, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hr1 : r1 ∈ m := by
        rw [IsLocalRing.mem_maximalIdeal]; intro hu; exact ha (hu.map (Ideal.Quotient.mk q0))
      have hr2 : r2 ∈ m := by
        rw [IsLocalRing.mem_maximalIdeal]; intro hu; exact hb (hu.map (Ideal.Quotient.mk q0))
      intro hu
      obtain ⟨c, hc⟩ := hu.exists_right_inv
      obtain ⟨r3, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hmem : (r1 + r2) * r3 - 1 ∈ q0 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, RingHom.map_mul, RingHom.map_add,
            RingHom.map_one, hc, sub_self]
      have h1 : (1 : A) ∈ m := by
        have hsub := Ideal.sub_mem m (Ideal.mul_mem_right r3 m (Ideal.add_mem m hr1 hr2))
          (IsLocalRing.le_maximalIdeal hq0_prime.ne_top hmem)
        simpa only [sub_sub_cancel] using hsub
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
    have hm'_eq : maximalIdeal A' = m.map (Ideal.Quotient.mk q0) := by
      apply Ideal.IsMaximal.eq_of_le (IsLocalRing.maximalIdeal.isMaximal A')
      · exact (Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact IsLocalRing.le_maximalIdeal hq0_prime.ne_top)).ne_top
      · intro y hy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        have ha_m : a ∈ m := by
          rw [IsLocalRing.mem_maximalIdeal]; intro hu
          exact (IsLocalRing.mem_maximalIdeal _).mp hy (hu.map (Ideal.Quotient.mk q0))
        exact Ideal.mem_map_of_mem _ ha_m
    have hdimA'_le : ((maximalIdeal A').primeHeight : WithBot ℕ∞) ≤ supportDim A M := by
      rw [← ringKrullDim_eq_primeHeight_maximalIdeal A', ringKrullDim, supportDim,
          Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
      refine WithBot.coe_le_coe.mpr (iSup_le fun lA' => ?_)
      let π := Ideal.Quotient.mk q0
      have hmem_supp : ∀ i, PrimeSpectrum.comap π (lA' i) ∈ Module.support A M := fun i =>
        hsupp_up (fun z hz => by
          change π z ∈ (lA' i).asIdeal
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz]; exact (lA' i).asIdeal.zero_mem) hq0_supp
      let lS : LTSeries (Module.support A M) :=
        { length := lA'.length
          toFun := fun i => ⟨PrimeSpectrum.comap π (lA' i), hmem_supp i⟩
          step := fun i => by
            have hstep := lA'.step i
            change (lA' i.castSucc).asIdeal.comap π < (lA' i.succ).asIdeal.comap π
            refine lt_of_le_of_ne (Ideal.comap_mono hstep.le) fun hEq => ?_
            have := congr_arg (Ideal.map π) hEq
            rw [Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective,
                Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective] at this
            exact ne_of_lt hstep (PrimeSpectrum.ext this) }
      exact le_iSup (fun s : LTSeries (Module.support A M) => (s.length : ℕ∞)) lS
    -- Map `l` to a chain in `Polynomial A'` below `Q' = Q.map (Polynomial.mapRingHom (mk q0))`
    let πX : Polynomial A →+* Polynomial A' := Polynomial.mapRingHom (Ideal.Quotient.mk q0)
    have hπX_surj : Function.Surjective πX := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
    have hπX_ker : RingHom.ker πX = q0.map Polynomial.C := by
      ext g; rw [RingHom.mem_ker]; constructor
      · intro hg
        rw [g.as_sum_range_C_mul_X_pow]
        apply Ideal.sum_mem; intro i _
        have hci : Ideal.Quotient.mk q0 (g.coeff i) = 0 := by
          have := congr_arg (fun p : Polynomial A' => p.coeff i) hg
          simpa [πX, Polynomial.coeff_map] using this
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem Polynomial.C
          (Ideal.Quotient.eq_zero_iff_mem.mp hci))
      · intro hg
        refine Submodule.span_induction (fun p hp => ?_) (by simp)
          (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
          (fun c u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hg
        rcases hp with ⟨x, hx, rfl⟩
        have h0 : Ideal.Quotient.mk q0 x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
        simp [πX, Polynomial.coe_mapRingHom, Polynomial.map_C]
        exact h0
    have hker_le_li : ∀ i : Fin (l.length + 1),
        RingHom.ker πX ≤ (l i).1.asIdeal.comap (algebraMap (Polynomial A) B) := by
      intro i
      rw [hπX_ker, Ideal.map_le_iff_le_comap]
      intro a ha
      have h0le : P0 ≤ (l i).1 := l.monotone (Fin.zero_le i)
      exact h0le ha
    have hli_le_Q : ∀ i : Fin (l.length + 1),
        (l i).1.asIdeal.comap (algebraMap (Polynomial A) B) ≤ Q := by
      intro i f hf
      apply Classical.byContradiction; intro hnot
      obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime Q) (⟨f, hnot⟩ : Q.primeCompl)
      have h1 : (1 : B) ∈ (l i).1.asIdeal := by
        have hmul : (↑(u⁻¹) : B) * algebraMap (Polynomial A) B f = 1 := by
          change (↑(u⁻¹) : Localization.AtPrime Q) * algebraMap (Polynomial A) (Localization.AtPrime Q) f = 1
          rw [← hu, Units.inv_mul]
        rw [← hmul]
        exact Ideal.mul_mem_left _ _ hf
      exact (l i).1.isPrime.ne_top ((Ideal.eq_top_iff_one (l i).1.asIdeal).mpr h1)
    let Q' : Ideal (Polynomial A') := Q.map πX
    have hker_le_Q : RingHom.ker πX ≤ Q := (hker_le_li 0).trans (hli_le_Q 0)
    haveI hQ'_prime : Q'.IsPrime := Ideal.map_isPrime_of_surjective hπX_surj hker_le_Q
    have hQ'_over : Q'.comap Polynomial.C = maximalIdeal A' := by
      rw [hm'_eq]
      ext a'
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
      simp only [Ideal.mem_comap]
      have hC_comm : Polynomial.C (Ideal.Quotient.mk q0 a) = πX (Polynomial.C a) := by
        simp [πX, Polynomial.coe_mapRingHom]; rfl
      rw [hC_comm]
      have h1 : πX (Polynomial.C a) ∈ Q' ↔ Polynomial.C a ∈ Q := by
        have hcm := Ideal.comap_map_of_surjective πX hπX_surj Q
        have : Polynomial.C a ∈ Q'.comap πX ↔ Polynomial.C a ∈ Q := by
          rw [hcm]
          change Polynomial.C a ∈ Q ⊔ RingHom.ker πX ↔ Polynomial.C a ∈ Q
          rw [sup_eq_left.mpr hker_le_Q]
        exact this
      have h2 : Ideal.Quotient.mk q0 a ∈ m.map (Ideal.Quotient.mk q0) ↔ a ∈ m := by
        have hcm := Ideal.comap_map_of_surjective (Ideal.Quotient.mk q0) Ideal.Quotient.mk_surjective m
        have : a ∈ (m.map (Ideal.Quotient.mk q0)).comap (Ideal.Quotient.mk q0) ↔ a ∈ m := by
          rw [hcm, comap_mk_bot, sup_eq_left.mpr (IsLocalRing.le_maximalIdeal hq0_prime.ne_top)]
        exact this
      rw [h1, h2]
      change Polynomial.C a ∈ Q ↔ a ∈ maximalIdeal A
      rw [← hQ_over]; rfl
    -- Build chain of length `l.length` in `Polynomial A'` below `Q'`
    have hmap_prime : ∀ i, (((l i).1.asIdeal.comap (algebraMap (Polynomial A) B)).map πX).IsPrime := by
      intro i
      haveI : ((l i).1.asIdeal.comap (algebraMap (Polynomial A) B)).IsPrime := Ideal.IsPrime.comap _
      exact Ideal.map_isPrime_of_surjective hπX_surj (hker_le_li i)
    let l' : LTSeries (PrimeSpectrum (Polynomial A')) :=
      { length := l.length
        toFun := fun i => ⟨((l i).1.asIdeal.comap (algebraMap (Polynomial A) B)).map πX, hmap_prime i⟩
        step := fun i => by
          have hstep := l.step i
          change ((l i.castSucc).1.asIdeal.comap (algebraMap (Polynomial A) B)).map πX <
              ((l i.succ).1.asIdeal.comap (algebraMap (Polynomial A) B)).map πX
          refine lt_of_le_of_ne (Ideal.map_mono (Ideal.comap_mono hstep.le)) fun hEq => ?_
          have hcm1 := Ideal.comap_map_of_surjective πX hπX_surj
            ((l i.castSucc).1.asIdeal.comap (algebraMap (Polynomial A) B))
          have hcm2 := Ideal.comap_map_of_surjective πX hπX_surj
            ((l i.succ).1.asIdeal.comap (algebraMap (Polynomial A) B))
          have hEq' : (l i.castSucc).1.asIdeal.comap (algebraMap (Polynomial A) B) =
              (l i.succ).1.asIdeal.comap (algebraMap (Polynomial A) B) := by
            have := congr_arg (Ideal.comap πX) hEq
            rw [hcm1, hcm2] at this
            change _ ⊔ RingHom.ker πX = _ ⊔ RingHom.ker πX at this
            rw [sup_eq_left.mpr (hker_le_li i.castSucc),
                sup_eq_left.mpr (hker_le_li i.succ)] at this
            exact this
          have hmap1 := IsLocalization.map_comap Q.primeCompl B (l i.castSucc).1.asIdeal
          have hmap2 := IsLocalization.map_comap Q.primeCompl B (l i.succ).1.asIdeal
          have hEqB : (l i.castSucc).1.asIdeal = (l i.succ).1.asIdeal := by
            rw [← hmap1, ← hmap2, hEq']
          exact ne_of_lt hstep (Subtype.ext (PrimeSpectrum.ext hEqB)) }
    have hl_le_Q' : (l.length : ℕ∞) ≤ Q'.primeHeight := by
      change (l'.length : ℕ∞) ≤ Order.height (⟨Q', hQ'_prime⟩ : PrimeSpectrum (Polynomial A'))
      refine Order.length_le_height (p := l') (x := ⟨Q', hQ'_prime⟩) ?_
      change ((l.last).1.asIdeal.comap (algebraMap (Polynomial A) B)).map πX ≤ Q'
      exact Ideal.map_mono (hli_le_Q _)
    have hht := primeHeight_poly_over_maximal_le Q' hQ'_over
    constructor
    · intro hQmC
      have hQ'_eq : Q' = (maximalIdeal A').map Polynomial.C := by
        rw [hm'_eq]
        change Q.map πX = (m.map (Ideal.Quotient.mk q0)).map Polynomial.C
        rw [hQmC, Ideal.map_map, Ideal.map_map]
        congr 1
        apply RingHom.ext
        intro a
        simp [πX, Polynomial.coe_mapRingHom]; rfl
      have h1 : (l.length : ℕ∞) ≤ (maximalIdeal A').primeHeight := hl_le_Q'.trans (hht.1 hQ'_eq)
      exact (WithBot.coe_le_coe.mpr h1).trans hdimA'_le
    · have h1 : (l.length : ℕ∞) ≤ (maximalIdeal A').primeHeight + 1 := hl_le_Q'.trans hht.2
      have h2 : ((l.length : ℕ∞) : WithBot ℕ∞) ≤ ((maximalIdeal A').primeHeight : WithBot ℕ∞) + 1 := by
        exact_mod_cast h1
      exact h2.trans (add_le_add_right hdimA'_le 1)
  -- Now prove both equalities!
  have hQ_supp : (⟨maximalIdeal B, (IsLocalRing.maximalIdeal.isMaximal B).isPrime⟩ : PrimeSpectrum B) ∈
      Module.support B (B ⊗[A] M) := by
    rw [mem_support_baseChange_iff]
    have hmax_over : (maximalIdeal B).comap (algebraMap A B) = m := by
      have h1 : (maximalIdeal B).comap (algebraMap (Polynomial A) B) = Q := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact IsLocalization.comap_map_of_isPrime_disjoint Q.primeCompl B Q hQ
          (by rw [Set.disjoint_left]; intro f hf1 hf2; exact hf1 hf2)
      change ((maximalIdeal B).comap (algebraMap (Polynomial A) B)).comap Polynomial.C = m
      rw [h1, hQ_over]
    convert hm_supp using 1
    exact PrimeSpectrum.ext hmax_over
  haveI : Nonempty (Module.support B (B ⊗[A] M)) := ⟨⟨_, hQ_supp⟩⟩
  constructor
  · intro hQmC
    apply le_antisymm
    · rw [supportDim, supportDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
      refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
      have h := (hupper l).1 hQmC
      rw [supportDim, Order.krullDim_eq_iSup_length] at h
      exact WithBot.coe_le_coe.mp h
    · rw [supportDim, supportDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
      refine WithBot.coe_le_coe.mpr (iSup_le fun lA => ?_)
      let lB : LTSeries (Module.support B (B ⊗[A] M)) :=
        { length := lA.length
          toFun := fun i => ⟨liftP (lA i).1, hlift_supp (lA i).1 (lA i).2⟩
          step := fun i => hlift_strict (lA.step i) }
      exact le_iSup (fun s : LTSeries (Module.support B (B ⊗[A] M)) => (s.length : ℕ∞)) lB
  · intro hQne
    have hdimA : supportDim A M = ↑(⨆ l : LTSeries (Module.support A M), (l.length : ℕ∞)) :=
      Order.krullDim_eq_iSup_length
    have hdimB : supportDim B (B ⊗[A] M) = ↑(⨆ l : LTSeries (Module.support B (B ⊗[A] M)), (l.length : ℕ∞)) :=
      Order.krullDim_eq_iSup_length
    apply le_antisymm
    · rw [hdimA, hdimB]
      change (↑(⨆ l : LTSeries (Module.support B (B ⊗[A] M)), (l.length : ℕ∞)) : WithBot ℕ∞) ≤
        ↑((⨆ l : LTSeries (Module.support A M), (l.length : ℕ∞)) + 1)
      refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
      have h := (hupper l).2
      rw [hdimA] at h
      exact WithBot.coe_le_coe.mp h
    · rw [hdimA, hdimB]
      change (↑((⨆ l : LTSeries (Module.support A M), (l.length : ℕ∞)) + 1) : WithBot ℕ∞) ≤
        ↑(⨆ l : LTSeries (Module.support B (B ⊗[A] M)), (l.length : ℕ∞))
      refine WithBot.coe_le_coe.mpr ?_
      have hle_each : ∀ lA : LTSeries (Module.support A M),
          (lA.length : ℕ∞) + 1 ≤ ⨆ l : LTSeries (Module.support B (B ⊗[A] M)), (l.length : ℕ∞) := by
        intro lA
        have hlt_top : liftP lA.last.1 < ⟨maximalIdeal B, (IsLocalRing.maximalIdeal.isMaximal B).isPrime⟩ := by
          change (lA.last.1.asIdeal.map Polynomial.C).map (algebraMap (Polynomial A) B) < maximalIdeal B
          refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (liftP lA.last.1).isPrime.ne_top) fun hEq => ?_
          have hle1 : lA.last.1.asIdeal.map Polynomial.C ≤ m.map Polynomial.C :=
            Ideal.map_mono (IsLocalRing.le_maximalIdeal lA.last.1.isPrime.ne_top)
          have hEqQ : Q = lA.last.1.asIdeal.map Polynomial.C := by
            haveI := lA.last.1.isPrime
            haveI : (lA.last.1.asIdeal.map Polynomial.C).IsPrime := map_C_isPrime lA.last.1.asIdeal
            have hleQ : lA.last.1.asIdeal.map Polynomial.C ≤ Q :=
              hle1.trans (Ideal.map_le_iff_le_comap.mpr hQ_over.ge)
            have hcm1 := IsLocalization.comap_map_of_isPrime_disjoint Q.primeCompl B
              (lA.last.1.asIdeal.map Polynomial.C) inferInstance
              (by rw [Set.disjoint_left]; intro f hf1 hf2; exact hf1 (hleQ hf2))
            have hcm2 := IsLocalization.comap_map_of_isPrime_disjoint Q.primeCompl B Q hQ
              (by rw [Set.disjoint_left]; intro f hf1 hf2; exact hf1 hf2)
            rw [← hcm2, Localization.AtPrime.map_eq_maximalIdeal, ← hEq, hcm1]
          have hQ_le_mC : Q ≤ m.map Polynomial.C := hEqQ ▸ hle1
          exact hQne (le_antisymm hQ_le_mC (Ideal.map_le_iff_le_comap.mpr hQ_over.ge))
        let lB : LTSeries (Module.support B (B ⊗[A] M)) :=
          { length := lA.length + 1
            toFun := Fin.snoc (fun i => ⟨liftP (lA i).1, hlift_supp (lA i).1 (lA i).2⟩)
              ⟨⟨maximalIdeal B, (IsLocalRing.maximalIdeal.isMaximal B).isPrime⟩, hQ_supp⟩
            step := fun i => by
              by_cases hi : i.val < lA.length
              · have hi1 : i.castSucc = (⟨i.val, by omega⟩ : Fin (lA.length + 1)).castSucc := by ext; rfl
                have hi2 : i.succ = (⟨i.val + 1, by omega⟩ : Fin (lA.length + 1)).castSucc := by ext; rfl
                rw [hi1, hi2, Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hlift_strict (lA.step ⟨i.val, hi⟩)
              · have hi_eq : i.val = lA.length := by omega
                have hi1 : i.castSucc = (Fin.last lA.length).castSucc := by ext; simp [hi_eq]
                have hi2 : i.succ = Fin.last (lA.length + 1) := by ext; simp [hi_eq]
                rw [hi1, hi2, Fin.snoc_castSucc, Fin.snoc_last]
                exact hlt_top }
        have hlen : (lA.length : ℕ∞) + 1 = (lB.length : ℕ∞) := by simp [lB]
        rw [hlen]
        exact le_iSup (fun s : LTSeries (Module.support B (B ⊗[A] M)) => (s.length : ℕ∞)) lB
      haveI : Nonempty (LTSeries (Module.support A M)) :=
        ⟨RelSeries.singleton (· < ·) (Classical.arbitrary _)⟩
      exact iSup_add_one_le (fun lA : LTSeries (Module.support A M) => (lA.length : ℕ∞)) _ hle_each


/-! ### Part 3: `R`-Module Structure on `Ext` and Flat Base Change for `Ext` -/

private lemma r_smul_ext_comm {R : Type} [CommRing R] {X Y : ModuleCat.{0} R} (r : R)
    {n : ℕ} (α : Ext.{0} X Y n) :
    (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R X r))).comp α (zero_add n) =
      α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y r))) (add_zero n) := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  apply Ext.homEquiv.injective
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  let η : 𝟭 (ModuleCat.{0} R) ⟶ 𝟭 (ModuleCat.{0} R) :=
    { app := fun Z => ModuleCat.ofHom (LinearMap.lsmul R Z r)
      naturality := fun Z₁ Z₂ f => by ext x; simp }
  let ηK : 𝟭 (CochainComplex (ModuleCat.{0} R) ℤ) ⟶ 𝟭 (CochainComplex (ModuleCat.{0} R) ℤ) :=
    { app := fun K => { f := fun i => η.app (K.X i), comm' := fun i j _ => (η.naturality _).symm }
      naturality := fun K L f => by
        apply HomologicalComplex.hom_ext
        intro i
        exact η.naturality (f.f i) }
  let ηD : 𝟭 (DerivedCategory (ModuleCat.{0} R)) ⟶ 𝟭 (DerivedCategory (ModuleCat.{0} R)) :=
    Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
      DerivedCategory.Q DerivedCategory.Q (𝟭 _) (𝟭 _)
      (CategoryTheory.whiskerRight ηK DerivedCategory.Q)
  have hηD_app : ∀ K : CochainComplex (ModuleCat.{0} R) ℤ,
      ηD.app (DerivedCategory.Q.obj K) = DerivedCategory.Q.map (ηK.app K) := fun K => by
    simp [ηD]
  have hη_single : ∀ Z : ModuleCat.{0} R,
      (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (η.app Z) =
      ηD.app ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj Z) := by
    intro Z
    change DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (η.app Z)) =
      ηD.app (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj Z))
    rw [hηD_app]
    congr 1
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = 0
    · subst hi
      change ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (η.app Z)).f 0 =
        η.app (((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj Z).X 0)
      rw [HomologicalComplex.single_map_f_self]
      dsimp only [Functor.id_obj]
      have hnat0 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z).hom ≫ η.app Z =
          η.app (((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj Z).X 0) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z).hom :=
        η.naturality (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z).hom
      rw [← Category.assoc, hnat0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Z i hi).eq_of_src _ _
  have hη_shift : ∀ (Z : ModuleCat.{0} R) (m : ℤ),
      ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (η.app Z))⟦m⟧' =
      ηD.app (((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj Z)⟦m⟧) := by
    intro Z m
    rw [hη_single]
    let K : CochainComplex (ModuleCat.{0} R) ℤ :=
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj Z
    change (ηD.app (DerivedCategory.Q.obj K))⟦m⟧' = ηD.app ((DerivedCategory.Q.obj K)⟦m⟧)
    have hshift_eq : (ηK.app K)⟦m⟧' = ηK.app (K⟦m⟧) := by
      apply HomologicalComplex.hom_ext; intro i; rfl
    rw [← cancel_epi ((DerivedCategory.Q.commShiftIso m).hom.app K)]
    calc (DerivedCategory.Q.commShiftIso m).hom.app K ≫ (ηD.app (DerivedCategory.Q.obj K))⟦m⟧'
        = (DerivedCategory.Q.commShiftIso m).hom.app K ≫ (DerivedCategory.Q.map (ηK.app K))⟦m⟧' := by
          rw [hηD_app K]
      _ = DerivedCategory.Q.map ((ηK.app K)⟦m⟧') ≫ (DerivedCategory.Q.commShiftIso m).hom.app K :=
          ((DerivedCategory.Q.commShiftIso m).hom.naturality (ηK.app K)).symm
      _ = DerivedCategory.Q.map (ηK.app (K⟦m⟧)) ≫ (DerivedCategory.Q.commShiftIso m).hom.app K := by
          rw [hshift_eq]
      _ = ηD.app (DerivedCategory.Q.obj (K⟦m⟧)) ≫ (DerivedCategory.Q.commShiftIso m).hom.app K := by
          rw [← hηD_app (K⟦m⟧)]
      _ = (DerivedCategory.Q.commShiftIso m).hom.app K ≫ ηD.app ((DerivedCategory.Q.obj K)⟦m⟧) :=
          (ηD.naturality ((DerivedCategory.Q.commShiftIso m).hom.app K)).symm
  change (DerivedCategory.singleFunctor _ 0).map (η.app X) ≫ α.hom =
      α.hom ≫ ((DerivedCategory.singleFunctor _ 0).map (η.app Y))⟦(n : ℤ)⟧'
  rw [hη_single X, hη_shift Y (n : ℤ)]
  exact (ηD.naturality α.hom).symm

private noncomputable def extModule (R : Type) [CommRing R] (X Y : ModuleCat.{0} R) (n : ℕ) :
    Module R (Ext.{0} X Y n) where
  smul r α := α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y r))) (add_zero n)
  one_smul α := by
    have h1 : ModuleCat.ofHom (LinearMap.lsmul R Y (1 : R)) = 𝟙 Y := by
      ext y; simp
    change α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y 1))) (add_zero n) = α
    rw [h1, Ext.comp_mk₀_id]
  mul_smul r s α := by
    change α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y (r * s)))) (add_zero n) =
      (α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y s))) (add_zero n)).comp
        (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y r))) (add_zero n)
    have hm : ModuleCat.ofHom (LinearMap.lsmul R Y (r * s)) =
        ModuleCat.ofHom (LinearMap.lsmul R Y s) ≫ ModuleCat.ofHom (LinearMap.lsmul R Y r) := by
      ext y; change (r * s) • y = r • (s • y); exact mul_smul r s y
    rw [hm, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc (a₁₂ := n) (a₂₃ := 0) _ _ _ (add_zero n) (add_zero 0) (add_zero n)]
  smul_zero r := Ext.zero_comp X n (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y r))) n (add_zero n)
  smul_add r α β := Ext.add_comp α β _ (add_zero n)
  add_smul r s α := by
    change α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y (r + s)))) (add_zero n) =
      α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y r))) (add_zero n) +
      α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y s))) (add_zero n)
    have ha : ModuleCat.ofHom (LinearMap.lsmul R Y (r + s)) =
        ModuleCat.ofHom (LinearMap.lsmul R Y r) + ModuleCat.ofHom (LinearMap.lsmul R Y s) := by
      ext y; simp [add_smul]
    rw [ha, Ext.mk₀_add, Ext.comp_add]
  zero_smul α := by
    change α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y 0))) (add_zero n) = 0
    have h0 : ModuleCat.ofHom (LinearMap.lsmul R Y (0 : R)) = 0 := by
      ext y; simp
    rw [h0, Ext.mk₀_zero, Ext.comp_zero]

attribute [local instance] extModule

private lemma ext_precomp_smul {R : Type} [CommRing R] {X₁ X₂ Y : ModuleCat.{0} R}
    {k m n : ℕ} (h : k + m = n) (γ : Ext.{0} X₁ X₂ k) (r : R) (α : Ext.{0} X₂ Y m) :
    γ.comp (r • α) h = r • (γ.comp α h) := by
  change γ.comp (α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y r))) (add_zero m)) h =
    (γ.comp α h).comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y r))) (add_zero n)
  exact (Ext.comp_assoc γ α _ h (add_zero m) (by omega)).symm

private lemma ext_smul_eq_precomp {R : Type} [CommRing R] {X Y : ModuleCat.{0} R}
    (r : R) {n : ℕ} (α : Ext.{0} X Y n) :
    r • α = (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R X r))).comp α (zero_add n) :=
  (r_smul_ext_comm r α).symm

private noncomputable def extPrecompLinear {R : Type} [CommRing R] {X₁ X₂ Y : ModuleCat.{0} R}
    {k m n : ℕ} (h : k + m = n) (γ : Ext.{0} X₁ X₂ k) :
    Ext.{0} X₂ Y m →ₗ[R] Ext.{0} X₁ Y n where
  toFun α := γ.comp α h
  map_add' α β := Ext.comp_add γ α β h
  map_smul' r α := ext_precomp_smul h γ r α

private noncomputable def extEquivOfIso {R : Type} [CommRing R]
    {X₁ X₂ Y₁ Y₂ : ModuleCat.{0} R} (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (n : ℕ) :
    Ext.{0} X₁ Y₁ n ≃ₗ[R] Ext.{0} X₂ Y₂ n where
  toFun α := ((Ext.mk₀ eX.inv).comp α (zero_add n)).comp (Ext.mk₀ eY.hom) (add_zero n)
  invFun β := ((Ext.mk₀ eX.hom).comp β (zero_add n)).comp (Ext.mk₀ eY.inv) (add_zero n)
  map_add' α₁ α₂ := by rw [Ext.comp_add, Ext.add_comp]
  map_smul' r α := by
    simp only [RingHom.id_apply]
    change ((Ext.mk₀ eX.inv).comp (r • α) (zero_add n)).comp (Ext.mk₀ eY.hom) (add_zero n) =
      (((Ext.mk₀ eX.inv).comp α (zero_add n)).comp (Ext.mk₀ eY.hom) (add_zero n)).comp
        (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y₂ r))) (add_zero n)
    rw [ext_precomp_smul]
    change (((Ext.mk₀ eX.inv).comp α (zero_add n)).comp
        (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R Y₁ r))) (add_zero n)).comp
        (Ext.mk₀ eY.hom) (add_zero n) = _
    rw [Ext.comp_assoc (a₁₂ := n) (a₂₃ := 0) _ _ _ (add_zero n) (add_zero 0) (add_zero n),
        Ext.comp_assoc (a₁₂ := n) (a₂₃ := 0) _ _ _ (add_zero n) (add_zero 0) (add_zero n),
        Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    congr 2
    ext y; simp
  left_inv α := by
    dsimp only
    have h1 : (Ext.mk₀ eX.hom).comp (((Ext.mk₀ eX.inv).comp α (zero_add n)).comp (Ext.mk₀ eY.hom) (add_zero n))
        (zero_add n) = α.comp (Ext.mk₀ eY.hom) (add_zero n) := by
      rw [← Ext.comp_assoc (a₁₂ := n) (a₂₃ := n) _ _ _ (zero_add n) (add_zero n) (by omega),
          ← Ext.comp_assoc (a₁₂ := 0) (a₂₃ := n) _ _ _ (zero_add 0) (zero_add n) (by omega),
          Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp]
    rw [h1, Ext.comp_assoc (a₁₂ := n) (a₂₃ := 0) _ _ _ (add_zero n) (add_zero 0) (add_zero n),
        Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
  right_inv β := by
    dsimp only
    have h1 : (Ext.mk₀ eX.inv).comp (((Ext.mk₀ eX.hom).comp β (zero_add n)).comp (Ext.mk₀ eY.inv) (add_zero n))
        (zero_add n) = β.comp (Ext.mk₀ eY.inv) (add_zero n) := by
      rw [← Ext.comp_assoc (a₁₂ := n) (a₂₃ := n) _ _ _ (zero_add n) (add_zero n) (by omega),
          ← Ext.comp_assoc (a₁₂ := 0) (a₂₃ := n) _ _ _ (zero_add 0) (zero_add n) (by omega),
          Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp]
    rw [h1, Ext.comp_assoc (a₁₂ := n) (a₂₃ := 0) _ _ _ (add_zero n) (add_zero 0) (add_zero n),
        Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]

private noncomputable def extZeroEquiv (R : Type) [CommRing R]
    (N M : Type) [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] :
    Ext.{0} (ModuleCat.of R N) (ModuleCat.of R M) 0 ≃ₗ[R] (N →ₗ[R] M) where
  toFun α := (Ext.homEquiv₀ α).hom
  invFun f := Ext.mk₀ (ModuleCat.ofHom f)
  left_inv α := Ext.mk₀_homEquiv₀_apply α
  right_inv f := by
    have h : Ext.homEquiv₀ (Ext.mk₀ (ModuleCat.ofHom f)) = ModuleCat.ofHom f :=
      Ext.homEquiv₀.apply_symm_apply _
    exact congr_arg ModuleCat.Hom.hom h
  map_add' α β := by
    have h : Ext.homEquiv₀ (α + β) = Ext.homEquiv₀ α + Ext.homEquiv₀ β :=
      map_add Ext.addEquiv₀ α β
    exact congr_arg ModuleCat.Hom.hom h
  map_smul' r α := by
    simp only [RingHom.id_apply]
    have hα : α = Ext.mk₀ (Ext.homEquiv₀ α) := (Ext.mk₀_homEquiv₀_apply α).symm
    conv_lhs => rw [hα]
    change (Ext.homEquiv₀ ((Ext.mk₀ (Ext.homEquiv₀ α)).comp
      (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R (ModuleCat.of R M) r))) (add_zero 0))).hom =
      r • (Ext.homEquiv₀ α).hom
    rw [Ext.mk₀_comp_mk₀]
    have h : Ext.homEquiv₀ (Ext.mk₀ (Ext.homEquiv₀ α ≫ ModuleCat.ofHom (LinearMap.lsmul R (ModuleCat.of R M) r))) =
        Ext.homEquiv₀ α ≫ ModuleCat.ofHom (LinearMap.lsmul R (ModuleCat.of R M) r) :=
      Ext.homEquiv₀.apply_symm_apply _
    rw [h]
    ext x; rfl

private def precompHom {R : Type} [CommRing R]
    {N₁ N₂ M : Type} [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    [AddCommGroup M] [Module R M] (g : N₁ →ₗ[R] N₂) :
    (N₂ →ₗ[R] M) →ₗ[R] (N₁ →ₗ[R] M) where
  toFun f := f.comp g
  map_add' f₁ f₂ := by ext x; simp
  map_smul' r f := by ext x; simp

private noncomputable def baseChangeHom (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (N M : Type) [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M] :
    B ⊗[A] (N →ₗ[A] M) →ₗ[B] (B ⊗[A] N →ₗ[B] B ⊗[A] M) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun b =>
        { toFun := fun f => b • f.baseChange B
          map_add' := fun f g => by simp [LinearMap.baseChange_add, smul_add]
          map_smul' := fun a f => by
            apply LinearMap.restrictScalars_injective A
            apply TensorProduct.ext'
            intro b' n
            simp [LinearMap.baseChange_tmul, smul_tmul', smul_assoc] }
      map_add' := fun b₁ b₂ => by ext f; simp [add_smul]
      map_smul' := fun b₁ b₂ => by ext f; simp [mul_smul] }

private lemma baseChangeHom_tmul {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {N M : Type} [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M]
    (b : B) (f : N →ₗ[A] M) :
    baseChangeHom A B N M (b ⊗ₜ[A] f) = b • f.baseChange B := rfl

private lemma baseChangeHom_natural {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {N₁ N₂ M : Type} [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂]
    [AddCommGroup M] [Module A M] (g : N₁ →ₗ[A] N₂) (t : B ⊗[A] (N₂ →ₗ[A] M)) :
    baseChangeHom A B N₁ M (LinearMap.lTensor B (precompHom (M := M) g) t) =
      (baseChangeHom A B N₂ M t).comp (g.baseChange B) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, LinearMap.add_comp]
  | tmul b f =>
    apply LinearMap.restrictScalars_injective A
    apply TensorProduct.ext'
    intro b' n
    simp [baseChangeHom_tmul, LinearMap.baseChange_tmul, precompHom]

private lemma baseChangeHom_bijective_free (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (M : Type) [AddCommGroup M] [Module A M] (r : ℕ) :
    Function.Bijective (baseChangeHom A B (Fin r → A) M) := by
  classical
  let ι : Fin r → (B ⊗[A] M →ₗ[B] B ⊗[A] ((Fin r → A) →ₗ[A] M)) := fun i =>
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun b =>
          { toFun := fun m => b ⊗ₜ[A] (LinearMap.proj (R := A) (φ := fun _ : Fin r => A) i |>.smulRight m)
            map_add' := fun m₁ m₂ => by
              rw [← tmul_add]; congr 1; ext v; simp [smul_add]
            map_smul' := fun a m => by
              have hsmul : (LinearMap.proj (R := A) (φ := fun _ : Fin r => A) i).smulRight (a • m) =
                  a • ((LinearMap.proj (R := A) (φ := fun _ : Fin r => A) i).smulRight m) := by
                apply LinearMap.ext; intro v
                change v i • (a • m) = a • (v i • m)
                exact smul_comm (v i) a m
              rw [hsmul, TensorProduct.tmul_smul]; rfl }
        map_add' := fun b₁ b₂ => by ext m; simp [add_tmul]
        map_smul' := fun b₁ b₂ => by ext m; simp [smul_tmul'] }
  have hι_tmul : ∀ (i : Fin r) (b : B) (m : M),
      ι i (b ⊗ₜ[A] m) = b ⊗ₜ[A] ((LinearMap.proj (R := A) (φ := fun _ : Fin r => A) i).smulRight m) :=
    fun _ _ _ => rfl
  let inv : (B ⊗[A] (Fin r → A) →ₗ[B] B ⊗[A] M) → B ⊗[A] ((Fin r → A) →ₗ[A] M) :=
    fun φ => ∑ i : Fin r, ι i (φ (1 ⊗ₜ[A] Pi.single i (1 : A)))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro t
    induction t with
    | zero => simp [inv]
    | add x y hx hy =>
      dsimp only [inv] at hx hy ⊢
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
      rw [hx, hy]
    | tmul b f =>
      dsimp only [inv]
      rw [baseChangeHom_tmul]
      have hsum : ∀ i : Fin r,
          ι i ((b • f.baseChange B) ((1 : B) ⊗ₜ[A] Pi.single i (1 : A))) =
          b ⊗ₜ[A] ((LinearMap.proj (R := A) (φ := fun _ : Fin r => A) i).smulRight (f (Pi.single i 1))) := fun i => by
        rw [LinearMap.smul_apply, LinearMap.baseChange_tmul, map_smul, hι_tmul, smul_tmul',
            smul_eq_mul, mul_one]
      simp_rw [hsum, ← TensorProduct.tmul_sum]
      congr 1
      apply LinearMap.ext; intro v
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
      have hv : v = ∑ i : Fin r, v i • (Pi.single i (1 : A) : Fin r → A) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
  · intro φ
    apply LinearMap.restrictScalars_injective A
    apply TensorProduct.ext'
    intro b v
    dsimp only [inv]
    rw [map_sum]
    have hv : v = ∑ j : Fin r, v j • (Pi.single j (1 : A) : Fin r → A) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hbv : b ⊗ₜ[A] v = ∑ j : Fin r, (b * algebraMap A B (v j)) • ((1 : B) ⊗ₜ[A] Pi.single j (1 : A)) := by
      conv_lhs => rw [hv, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_tmul', smul_eq_mul, mul_one, ← smul_tmul, Algebra.smul_def, mul_comm (algebraMap A B (v j))]
    change (∑ i : Fin r, baseChangeHom A B (Fin r → A) M (ι i (φ (1 ⊗ₜ[A] Pi.single i 1)))) (b ⊗ₜ[A] v) =
      φ (b ⊗ₜ[A] v)
    rw [LinearMap.sum_apply, hbv, map_sum]
    have hterm : ∀ (j i : Fin r) (u : B ⊗[A] M),
        baseChangeHom A B (Fin r → A) M (ι i u) ((1 : B) ⊗ₜ[A] Pi.single j (1 : A)) =
        if i = j then u else 0 := by
      intro j i u
      induction u with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, hx, hy]
        split_ifs <;> simp
      | tmul b' m =>
        rw [hι_tmul, baseChangeHom_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul]
        simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_apply]
        by_cases hij : i = j
        · subst hij; simp [smul_tmul']
        · simp [Ne.symm hij, hij]
    calc ∑ i : Fin r, baseChangeHom A B (Fin r → A) M (ι i (φ (1 ⊗ₜ[A] Pi.single i 1)))
          (∑ j : Fin r, (b * algebraMap A B (v j)) • (1 ⊗ₜ[A] Pi.single j 1))
        = ∑ i : Fin r, ∑ j : Fin r, (b * algebraMap A B (v j)) •
            baseChangeHom A B (Fin r → A) M (ι i (φ (1 ⊗ₜ[A] Pi.single i 1))) (1 ⊗ₜ[A] Pi.single j 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
      _ = ∑ j : Fin r, ∑ i : Fin r, (b * algebraMap A B (v j)) •
            baseChangeHom A B (Fin r → A) M (ι i (φ (1 ⊗ₜ[A] Pi.single i 1))) (1 ⊗ₜ[A] Pi.single j 1) :=
          Finset.sum_comm
      _ = ∑ j : Fin r, (b * algebraMap A B (v j)) • φ (1 ⊗ₜ[A] Pi.single j 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [hterm j, ← Finset.smul_sum, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
      _ = ∑ j : Fin r, φ ((b * algebraMap A B (v j)) • (1 ⊗ₜ[A] Pi.single j 1)) := by
          refine Finset.sum_congr rfl fun j _ => (map_smul φ _ _).symm

private lemma exists_fin_surj {A : Type} [CommRing A] (N : Type) [AddCommGroup N] [Module A N]
    [Module.Finite A N] :
    ∃ (r : ℕ) (p : (Fin r → A) →ₗ[A] N), Function.Surjective p := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := N)
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let p : (Fin (Fintype.card s) → A) →ₗ[A] N :=
    Fintype.linearCombination A (fun i : Fin (Fintype.card s) => (e i).1)
  refine ⟨Fintype.card s, p, fun x => ?_⟩
  have hx : x ∈ Submodule.span A (s : Set N) := by rw [hs]; trivial
  have hrange : LinearMap.range p = Submodule.span A (s : Set N) := by
    rw [Fintype.range_linearCombination]
    congr 1
    ext y
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp⟩
  rw [← hrange] at hx
  exact hx

private lemma baseChangeHom_bijective (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Module.Flat A B]
    (N M : Type) [AddCommGroup N] [Module A N] [Module.Finite A N]
    [AddCommGroup M] [Module A M] :
    Function.Bijective (baseChangeHom A B N M) := by
  obtain ⟨r₀, p₀, hp₀⟩ := exists_fin_surj (A := A) N
  haveI : Module.Finite A (LinearMap.ker p₀) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  obtain ⟨r₁, p₁, hp₁⟩ := exists_fin_surj (A := A) (LinearMap.ker p₀)
  let q₁ : (Fin r₁ → A) →ₗ[A] (Fin r₀ → A) := (LinearMap.ker p₀).subtype.comp p₁
  have hex_A : Function.Exact q₁ p₀ := by
    rw [LinearMap.exact_iff]
    ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range, q₁, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · intro hv
      obtain ⟨w, hw⟩ := hp₁ ⟨v, hv⟩
      exact ⟨w, congr_arg Subtype.val hw⟩
    · rintro ⟨w, rfl⟩
      exact (p₁ w).2
  have hex_B : Function.Exact (q₁.baseChange B) (p₀.baseChange B) := by
    have h := _root_.lTensor_exact B hex_A hp₀
    simpa only [LinearMap.baseChange_eq_ltensor] using h
  have hp₀B : Function.Surjective (p₀.baseChange B) := by
    simpa only [LinearMap.baseChange_eq_ltensor] using LinearMap.lTensor_surjective B hp₀
  -- Left-exactness of `Hom_A(-, M)`
  let f₀ : (N →ₗ[A] M) →ₗ[A] ((Fin r₀ → A) →ₗ[A] M) := precompHom (M := M) p₀
  let f₁ : ((Fin r₀ → A) →ₗ[A] M) →ₗ[A] ((Fin r₁ → A) →ₗ[A] M) := precompHom (M := M) q₁
  have hf₀_inj : Function.Injective f₀ := fun g₁ g₂ h => by
    ext x
    obtain ⟨v, rfl⟩ := hp₀ x
    exact LinearMap.congr_fun h v
  have hf_ex : Function.Exact f₀ f₁ := by
    intro g
    simp only [f₀, f₁, LinearMap.mem_ker, LinearMap.mem_range, precompHom, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hg
      have hker : LinearMap.ker p₀ ≤ LinearMap.ker g := by
        intro v hv
        obtain ⟨w, hw⟩ := (hex_A v).mp hv
        rw [← hw]
        exact LinearMap.congr_fun hg w
      refine ⟨(Submodule.liftQ (LinearMap.ker p₀) g hker).comp
          (LinearMap.quotKerEquivOfSurjective p₀ hp₀).symm.toLinearMap, ?_⟩
      apply LinearMap.ext; intro v
      simp only [LinearMap.comp_apply]
      change Submodule.liftQ (LinearMap.ker p₀) g hker
          ((LinearMap.quotKerEquivOfSurjective p₀ hp₀).symm (p₀ v)) = g v
      have hinv : (LinearMap.quotKerEquivOfSurjective p₀ hp₀).symm (p₀ v) =
          Submodule.Quotient.mk v := by
        apply (LinearMap.quotKerEquivOfSurjective p₀ hp₀).injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [hinv]; rfl
    · rintro ⟨h, rfl⟩
      apply LinearMap.ext; intro w
      change h (p₀ (q₁ w)) = 0
      rw [hex_A.apply_apply_eq_zero w, map_zero]
  -- Tensor `0 → Hom_A(N, M) → Hom_A(F₀, M) → Hom_A(F₁, M)` with flat `B`
  have hf₀B_inj : Function.Injective (LinearMap.lTensor B f₀) :=
    Module.Flat.lTensor_preserves_injective_linearMap f₀ hf₀_inj
  have hfB_ex : Function.Exact (LinearMap.lTensor B f₀) (LinearMap.lTensor B f₁) :=
    Module.Flat.lTensor_exact B hf_ex
  have hbij₀ := baseChangeHom_bijective_free A B M r₀
  have hbij₁ := baseChangeHom_bijective_free A B M r₁
  constructor
  · -- Injective
    intro t₁ t₂ h
    apply hf₀B_inj
    apply hbij₀.1
    rw [baseChangeHom_natural, baseChangeHom_natural, h]
  · -- Surjective
    intro φ
    let ψ₀ : B ⊗[A] (Fin r₀ → A) →ₗ[B] B ⊗[A] M := φ.comp (p₀.baseChange B)
    obtain ⟨t₀, ht₀⟩ := hbij₀.2 ψ₀
    have ht₀_ker : LinearMap.lTensor B f₁ t₀ = 0 := by
      apply hbij₁.1
      rw [map_zero, baseChangeHom_natural, ht₀]
      apply LinearMap.ext; intro w
      change φ (p₀.baseChange B (q₁.baseChange B w)) = 0
      rw [hex_B.apply_apply_eq_zero w, map_zero]
    obtain ⟨t, ht⟩ := hfB_ex t₀ |>.mp ht₀_ker
    refine ⟨t, ?_⟩
    apply LinearMap.ext; intro x
    obtain ⟨v, rfl⟩ := hp₀B x
    have hcomp : (baseChangeHom A B N M t).comp (p₀.baseChange B) = ψ₀ := by
      rw [← baseChangeHom_natural, ht, ht₀]
    exact LinearMap.congr_fun hcomp v

private lemma ext_eq_zero_of_proj_tensor (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (r : ℕ) (M : Type) [AddCommGroup M] [Module A M] (n : ℕ)
    (α : Ext.{0} (ModuleCat.of B (B ⊗[A] (Fin r → A))) (ModuleCat.of B (B ⊗[A] M)) (n + 1)) :
    α = 0 := by
  haveI : Projective (ModuleCat.of B (B ⊗[A] (Fin r → A))) :=
    ModuleCat.projective_of_free ((Pi.basisFun B (Fin r)).map (TensorProduct.piScalarRight A B B (Fin r)).symm)
  exact Ext.eq_zero_of_projective α

private noncomputable def linearEquivOfExactSquare {B : Type} [CommRing B]
    {F₁ K₁ E₁ F₂ K₂ E₂ : Type}
    [AddCommGroup F₁] [Module B F₁] [AddCommGroup K₁] [Module B K₁] [AddCommGroup E₁] [Module B E₁]
    [AddCommGroup F₂] [Module B F₂] [AddCommGroup K₂] [Module B K₂] [AddCommGroup E₂] [Module B E₂]
    (i₁ : F₁ →ₗ[B] K₁) (d₁ : K₁ →ₗ[B] E₁) (i₂ : F₂ →ₗ[B] K₂) (d₂ : K₂ →ₗ[B] E₂)
    (eF : F₁ ≃ₗ[B] F₂) (eK : K₁ ≃ₗ[B] K₂)
    (hcomm : ∀ x, i₂ (eF x) = eK (i₁ x))
    (hex₁ : Function.Exact i₁ d₁) (hex₂ : Function.Exact i₂ d₂)
    (hd₁ : Function.Surjective d₁) (hd₂ : Function.Surjective d₂) :
    E₁ ≃ₗ[B] E₂ := by
  have hker_eq : (LinearMap.ker d₁).map eK.toLinearMap = LinearMap.ker d₂ := by
    rw [LinearMap.exact_iff.mp hex₁, LinearMap.exact_iff.mp hex₂]
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨eF x, hcomm x⟩
    · rintro ⟨x, rfl⟩
      refine ⟨i₁ (eF.symm x), ⟨eF.symm x, rfl⟩, ?_⟩
      change eK (i₁ (eF.symm x)) = i₂ x
      rw [← hcomm, eF.apply_symm_apply]
  let eQuot : (K₁ ⧸ LinearMap.ker d₁) ≃ₗ[B] (K₂ ⧸ LinearMap.ker d₂) :=
    Submodule.Quotient.equiv (LinearMap.ker d₁) (LinearMap.ker d₂) eK hker_eq
  exact (LinearMap.quotKerEquivOfSurjective d₁ hd₁).symm.trans
    (eQuot.trans (LinearMap.quotKerEquivOfSurjective d₂ hd₂))

private lemma ext_connecting_surj_exact {R : Type} [CommRing R]
    {K F N : Type} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
    [AddCommGroup N] [Module R N] (M : Type) [AddCommGroup M] [Module R M]
    (i : K →ₗ[R] F) (p : F →ₗ[R] N) (h0 : ModuleCat.ofHom i ≫ ModuleCat.ofHom p = 0)
    (hS : (ShortComplex.mk (ModuleCat.ofHom i) (ModuleCat.ofHom p) h0).ShortExact)
    (hExt1_F : ∀ α : Ext.{0} (ModuleCat.of R F) (ModuleCat.of R M) 1, α = 0) :
    ∃ δ : (K →ₗ[R] M) →ₗ[R] Ext.{0} (ModuleCat.of R N) (ModuleCat.of R M) 1,
      Function.Surjective δ ∧ Function.Exact (precompHom (M := M) i) δ := by
  let S := ShortComplex.mk (ModuleCat.ofHom i) (ModuleCat.ofHom p) h0
  have hS' : S.ShortExact := hS
  let δ : (K →ₗ[R] M) →ₗ[R] Ext.{0} (ModuleCat.of R N) (ModuleCat.of R M) 1 :=
    (extPrecompLinear (show 1 + 0 = 1 by rfl) hS'.extClass).comp (extZeroEquiv R K M).symm.toLinearMap
  refine ⟨δ, ?_, ?_⟩
  · intro α
    have h0' : (Ext.mk₀ S.g).comp α (zero_add 1) = 0 := hExt1_F _
    obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hS' (ModuleCat.of R M) α h0' (show 1 + 0 = 1 by rfl)
    exact ⟨extZeroEquiv R K M β, by
      change hS'.extClass.comp ((extZeroEquiv R K M).symm (extZeroEquiv R K M β)) (show 1 + 0 = 1 by rfl) = α
      rw [LinearEquiv.symm_apply_apply]; exact hβ⟩
  · intro f
    simp only [LinearMap.mem_ker, LinearMap.mem_range, δ, LinearMap.comp_apply, extPrecompLinear,
      LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_coe, precompHom]
    constructor
    · intro hf
      obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₁ hS' (ModuleCat.of R M)
        ((extZeroEquiv R K M).symm f) (show 1 + 0 = 1 by rfl) hf
      refine ⟨extZeroEquiv R F M β, ?_⟩
      apply (extZeroEquiv R K M).symm.injective
      have hβ' : (Ext.mk₀ S.f).comp ((extZeroEquiv R F M).symm (extZeroEquiv R F M β)) (zero_add 0) =
          (extZeroEquiv R K M).symm f := by rw [LinearEquiv.symm_apply_apply]; exact hβ
      rw [← hβ']
      change Ext.mk₀ (S.f ≫ ModuleCat.ofHom (extZeroEquiv R F M β)) =
        (Ext.mk₀ S.f).comp (Ext.mk₀ (ModuleCat.ofHom (extZeroEquiv R F M β))) (zero_add 0)
      exact (Ext.mk₀_comp_mk₀ _ _).symm
    · rintro ⟨g, rfl⟩
      have hcomp : (extZeroEquiv R K M).symm (g.comp i) =
          (Ext.mk₀ S.f).comp ((extZeroEquiv R F M).symm g) (zero_add 0) := by
        change Ext.mk₀ (S.f ≫ ModuleCat.ofHom g) = (Ext.mk₀ S.f).comp (Ext.mk₀ (ModuleCat.ofHom g)) (zero_add 0)
        exact (Ext.mk₀_comp_mk₀ _ _).symm
      change hS'.extClass.comp ((extZeroEquiv R K M).symm (g.comp i)) (show 1 + 0 = 1 by rfl) = 0
      rw [hcomp, ← Ext.comp_assoc (a₁₂ := 1) (a₂₃ := 0) hS'.extClass (Ext.mk₀ S.f) _
          (add_zero 1) (zero_add 0) (show 1 + 0 = 1 by rfl), hS'.extClass_comp]
      exact Ext.zero_comp _ 1 _ 1 (show 1 + 0 = 1 by rfl)

private noncomputable def extShiftEquiv {R : Type} [CommRing R]
    {K F N : Type} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
    [AddCommGroup N] [Module R N] (M : Type) [AddCommGroup M] [Module R M]
    (i : K →ₗ[R] F) (p : F →ₗ[R] N) (h0 : ModuleCat.ofHom i ≫ ModuleCat.ofHom p = 0)
    (hS : (ShortComplex.mk (ModuleCat.ofHom i) (ModuleCat.ofHom p) h0).ShortExact)
    (k : ℕ)
    (hExt_F1 : ∀ α : Ext.{0} (ModuleCat.of R F) (ModuleCat.of R M) (k + 1), α = 0)
    (hExt_F2 : ∀ α : Ext.{0} (ModuleCat.of R F) (ModuleCat.of R M) (k + 2), α = 0) :
    Ext.{0} (ModuleCat.of R K) (ModuleCat.of R M) (k + 1) ≃ₗ[R]
      Ext.{0} (ModuleCat.of R N) (ModuleCat.of R M) (k + 2) := by
  let S := ShortComplex.mk (ModuleCat.ofHom i) (ModuleCat.ofHom p) h0
  have hS' : S.ShortExact := hS
  let δ : Ext.{0} (ModuleCat.of R K) (ModuleCat.of R M) (k + 1) →ₗ[R]
      Ext.{0} (ModuleCat.of R N) (ModuleCat.of R M) (k + 2) :=
    extPrecompLinear (Y := ModuleCat.of R M) (show 1 + (k + 1) = k + 2 by omega) hS'.extClass
  refine LinearEquiv.ofBijective δ ⟨?_, ?_⟩
  · intro α₁ α₂ h
    have h0' : δ (α₁ - α₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₁ hS' (ModuleCat.of R M) (α₁ - α₂)
      (show 1 + (k + 1) = k + 2 by omega) h0'
    rw [hExt_F1 β, Ext.comp_zero] at hβ
    exact sub_eq_zero.mp hβ.symm
  · intro γ
    have h0' : (Ext.mk₀ S.g).comp γ (zero_add (k + 2)) = 0 := hExt_F2 _
    exact Ext.contravariant_sequence_exact₃ hS' (ModuleCat.of R M) γ h0' (show 1 + (k + 1) = k + 2 by omega)

private lemma flat_base_change_ext_one (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Module.Flat A B]
    (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Finite A N]
    {r : ℕ} (p : (Fin r → A) →ₗ[A] N) (hp : Function.Surjective p) :
    Nonempty (B ⊗[A] Ext.{0} (ModuleCat.of A N) (ModuleCat.of A M) 1 ≃ₗ[B]
      Ext.{0} (ModuleCat.of B (B ⊗[A] N)) (ModuleCat.of B (B ⊗[A] M)) 1) := by
  let F := Fin r → A
  let K := LinearMap.ker p
  haveI : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  let SA : ShortComplex (ModuleCat.{0} A) :=
    ShortComplex.mk (ModuleCat.ofHom K.subtype) (ModuleCat.ofHom p) (by ext ⟨v, hv⟩; exact hv)
  have hSA : SA.ShortExact :=
    { exact := by rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; ext v; simp [SA, K]
      mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective _).mpr hp }
  let iB : (B ⊗[A] K) →ₗ[B] (B ⊗[A] F) := K.subtype.baseChange B
  let pB : (B ⊗[A] F) →ₗ[B] (B ⊗[A] N) := p.baseChange B
  let fB : ModuleCat.of B (B ⊗[A] K) ⟶ ModuleCat.of B (B ⊗[A] F) := ModuleCat.ofHom iB
  let gB : ModuleCat.of B (B ⊗[A] F) ⟶ ModuleCat.of B (B ⊗[A] N) := ModuleCat.ofHom pB
  let SB : ShortComplex (ModuleCat.{0} B) :=
    ShortComplex.mk fB gB (by
      apply ModuleCat.hom_ext
      change pB.comp iB = 0
      apply LinearMap.restrictScalars_injective A
      apply TensorProduct.ext'
      intro b ⟨v, hv⟩
      change (p.baseChange B) ((K.subtype.baseChange B) (b ⊗ₜ[A] ⟨v, hv⟩)) = 0
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, Submodule.coe_subtype,
          show p v = 0 from hv, tmul_zero])
  have hSB : SB.ShortExact :=
    { exact := by
        rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        have hexA : Function.Exact K.subtype p := LinearMap.exact_iff.mpr (by ext v; simp [K])
        have hexB := _root_.lTensor_exact B hexA hp
        ext x
        change (∃ y, iB y = x) ↔ pB x = 0
        simp only [iB, pB, LinearMap.baseChange_eq_ltensor]
        exact (hexB x).symm
      mono_f := (ModuleCat.mono_iff_injective _).mpr (by
        simpa only [SB, iB, ModuleCat.hom_ofHom, LinearMap.baseChange_eq_ltensor] using
          Module.Flat.lTensor_preserves_injective_linearMap K.subtype Subtype.val_injective)
      epi_g := (ModuleCat.epi_iff_surjective _).mpr (by
        simpa only [SB, pB, ModuleCat.hom_ofHom, LinearMap.baseChange_eq_ltensor] using
          LinearMap.lTensor_surjective B hp) }
  haveI hPF : Projective (ModuleCat.of A F) :=
    ModuleCat.projective_of_free (Pi.basisFun A (Fin r))
  obtain ⟨δA, hδA_surj, hδA_ex⟩ :=
    ext_connecting_surj_exact (R := A) (K := K) (F := F) (N := N) M K.subtype p SA.zero hSA
      (fun α => Ext.eq_zero_of_projective α)
  have hδAB_surj : Function.Surjective (δA.baseChange B) := by
    simpa only [LinearMap.baseChange_eq_ltensor] using LinearMap.lTensor_surjective B hδA_surj
  have hδAB_ex : Function.Exact ((precompHom (M := M) K.subtype).baseChange B) (δA.baseChange B) := by
    simpa only [LinearMap.baseChange_eq_ltensor] using _root_.lTensor_exact B hδA_ex hδA_surj
  obtain ⟨δB, hδB_surj, hδB_ex⟩ :=
    ext_connecting_surj_exact (R := B) (K := B ⊗[A] K) (F := B ⊗[A] F) (N := B ⊗[A] N)
      (B ⊗[A] M) iB pB SB.zero hSB (fun α => ext_eq_zero_of_proj_tensor A B r M 0 α)
  let eK := LinearEquiv.ofBijective (baseChangeHom A B K M) (baseChangeHom_bijective A B K M)
  let eF := LinearEquiv.ofBijective (baseChangeHom A B F M) (baseChangeHom_bijective A B F M)
  have hcomm_sq : ∀ t : B ⊗[A] (F →ₗ[A] M),
      (precompHom (M := B ⊗[A] M) iB) (eF t) =
        eK (((precompHom (M := M) K.subtype).baseChange B) t) := fun t => by
    change (baseChangeHom A B F M t).comp (K.subtype.baseChange B) =
      baseChangeHom A B K M (((precompHom (M := M) K.subtype).baseChange B) t)
    rw [LinearMap.baseChange_eq_ltensor, baseChangeHom_natural]
  exact ⟨linearEquivOfExactSquare
    ((precompHom (M := M) K.subtype).baseChange B) (δA.baseChange B)
    (precompHom (R := B) (N₁ := B ⊗[A] K) (N₂ := B ⊗[A] F) (M := B ⊗[A] M) iB) δB
    eF eK hcomm_sq hδAB_ex hδB_ex hδAB_surj hδB_surj⟩

private lemma flat_base_change_ext (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Module.Flat A B]
    (M : Type) [AddCommGroup M] [Module A M] :
    ∀ (n : ℕ) (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N],
      Nonempty (B ⊗[A] Ext.{0} (ModuleCat.of A N) (ModuleCat.of A M) n ≃ₗ[B]
        Ext.{0} (ModuleCat.of B (B ⊗[A] N)) (ModuleCat.of B (B ⊗[A] M)) n) := by
  intro n
  induction n with
  | zero =>
    intro N _ _ _
    let eA := extZeroEquiv A N M
    let eB := extZeroEquiv B (B ⊗[A] N) (B ⊗[A] M)
    let eHom := LinearEquiv.ofBijective (baseChangeHom A B N M)
      (baseChangeHom_bijective A B N M)
    exact ⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) eA).trans
      (eHom.trans eB.symm)⟩
  | succ m ih =>
    intro N _ _ _
    -- Pick a surjection `p : (Fin r → A) ↠ N` with kernel `K` (also finite over `A`)
    obtain ⟨r, p, hp⟩ := exists_fin_surj (A := A) N
    let F := Fin r → A
    let K := LinearMap.ker p
    haveI : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    -- Short exact sequence `S_A : 0 → K → F → N → 0` in `ModuleCat A`
    let SA : ShortComplex (ModuleCat.{0} A) :=
      ShortComplex.mk (ModuleCat.ofHom K.subtype) (ModuleCat.ofHom p) (by ext ⟨v, hv⟩; exact hv)
    have hSA : SA.ShortExact := by
      refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        ext v; simp [SA, K]
      · rw [ModuleCat.mono_iff_injective]; exact Subtype.val_injective
      · rw [ModuleCat.epi_iff_surjective]; exact hp
    -- Short exact sequence `S_B : 0 → B ⊗ K → B ⊗ F → B ⊗ N → 0` in `ModuleCat B`
    let fB : ModuleCat.of B (B ⊗[A] K) ⟶ ModuleCat.of B (B ⊗[A] F) :=
      ModuleCat.ofHom (K.subtype.baseChange B)
    let gB : ModuleCat.of B (B ⊗[A] F) ⟶ ModuleCat.of B (B ⊗[A] N) :=
      ModuleCat.ofHom (p.baseChange B)
    let SB : ShortComplex (ModuleCat.{0} B) :=
      ShortComplex.mk fB gB (by
        apply ModuleCat.hom_ext
        change (p.baseChange B).comp (K.subtype.baseChange B) = 0
        apply LinearMap.restrictScalars_injective A
        apply TensorProduct.ext'
        intro b ⟨v, hv⟩
        simp only [LinearMap.restrictScalars_comp, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          LinearMap.baseChange_tmul, Submodule.coe_subtype, LinearMap.zero_apply]
        rw [show p v = 0 from hv, tmul_zero])
    have hSB : SB.ShortExact := by
      refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        have hexA : Function.Exact K.subtype p := LinearMap.exact_iff.mpr (by ext v; simp [K])
        have hexB := _root_.lTensor_exact B hexA hp
        ext x
        change (∃ y, K.subtype.baseChange B y = x) ↔ p.baseChange B x = 0
        simp only [LinearMap.baseChange_eq_ltensor]
        exact (hexB x).symm
      · rw [ModuleCat.mono_iff_injective]
        simpa only [SB, fB, gB, ModuleCat.hom_ofHom, LinearMap.baseChange_eq_ltensor] using
          Module.Flat.lTensor_preserves_injective_linearMap K.subtype Subtype.val_injective
      · rw [ModuleCat.epi_iff_surjective]
        simpa only [SB, fB, gB, ModuleCat.hom_ofHom, LinearMap.baseChange_eq_ltensor] using
          LinearMap.lTensor_surjective B hp
    -- Projectivity of `F` and `B ⊗ F`
    haveI hPF : Projective (ModuleCat.of A F) :=
      ModuleCat.projective_of_free (Pi.basisFun A (Fin r))
    cases m with
    | zero =>
      exact flat_base_change_ext_one A B M N p hp
    | succ k =>
      let iB : (B ⊗[A] K) →ₗ[B] (B ⊗[A] F) := K.subtype.baseChange B
      let pB : (B ⊗[A] F) →ₗ[B] (B ⊗[A] N) := p.baseChange B
      let eA := extShiftEquiv (R := A) (K := K) (F := F) (N := N) M K.subtype p SA.zero hSA k
        (fun α => Ext.eq_zero_of_projective α) (fun α => Ext.eq_zero_of_projective α)
      let eB := extShiftEquiv (R := B) (K := B ⊗[A] K) (F := B ⊗[A] F) (N := B ⊗[A] N)
        (B ⊗[A] M) iB pB SB.zero hSB k
        (fun α => ext_eq_zero_of_proj_tensor A B r M k α)
        (fun α => ext_eq_zero_of_proj_tensor A B r M (k + 1) α)
      obtain ⟨eIH⟩ := ih K
      exact ⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) eA.symm).trans
        (eIH.trans eB)⟩

/-! ### Part 4: `IsLocalRing.depth` under `Polynomial` Base Change -/

private lemma depth_poly_loc_setup {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (M : Type) [AddCommGroup M] [Module A M]
    (Q : Ideal (Polynomial A)) [hQ : Q.IsPrime]
    (hQ_over : Q.comap Polynomial.C = maximalIdeal A) :
    let B := Localization.AtPrime Q
    let m := maximalIdeal A
    let I : Ideal B := m.map (algebraMap A B)
    Module.FaithfullyFlat A B ∧
    IsLocalHom (algebraMap A B) ∧
    (∀ k : ℕ, Nonempty (B ⊗[A] Ext.{0} (ModuleCat.of A (A ⧸ m)) (ModuleCat.of A M) k ≃ₗ[B]
      Ext.{0} (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B (B ⊗[A] M)) k)) := by
  intro B m I
  haveI : Module.Free A (Polynomial A) := Module.Free.of_basis (Polynomial.basisMonomials A)
  haveI : Module.Flat A (Polynomial A) := Module.Flat.of_free
  haveI : Module.Flat (Polynomial A) B := IsLocalization.flat B Q.primeCompl
  haveI : Module.Flat A B := Module.Flat.trans A (Polynomial A) B
  have hloc : IsLocalHom (algebraMap A B) := by
    refine ⟨fun a ha => ?_⟩
    apply Classical.byContradiction; intro hnot
    have ha_m : a ∈ m := (IsLocalRing.mem_maximalIdeal a).mpr hnot
    have ha_Q : Polynomial.C a ∈ Q := by
      have : a ∈ Q.comap Polynomial.C := hQ_over.symm ▸ ha_m
      exact this
    have ha_mB : algebraMap A B a ∈ maximalIdeal B := by
      rw [IsScalarTower.algebraMap_apply A (Polynomial A) B, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ ha_Q
    exact (IsLocalRing.mem_maximalIdeal _).mp ha_mB ha
  haveI := hloc
  have hff : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  haveI : Module.Finite A (A ⧸ m) := Module.Finite.of_surjective
    (Submodule.mkQ m) (Submodule.Quotient.mk_surjective m)
  let eQuot : (B ⧸ I) ≃ₗ[B] B ⊗[A] (A ⧸ m) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B m).toLinearEquiv
  let isoQuot : ModuleCat.of B (B ⊗[A] (A ⧸ m)) ≅ ModuleCat.of B (B ⧸ I) :=
    { hom := ModuleCat.ofHom eQuot.symm.toLinearMap
      inv := ModuleCat.ofHom eQuot.toLinearMap
      hom_inv_id := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact eQuot.apply_symm_apply x
      inv_hom_id := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact eQuot.symm_apply_apply x }
  refine ⟨hff, hloc, fun k => ?_⟩
  obtain ⟨e1⟩ := flat_base_change_ext A B M k (A ⧸ m)
  let e2 := extEquivOfIso (R := B) isoQuot (Iso.refl (ModuleCat.of B (B ⊗[A] M))) k
  exact ⟨e1.trans e2⟩

private lemma depth_poly_loc_caseA {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (M : Type) [AddCommGroup M] [Module A M]
    (Q : Ideal (Polynomial A)) [hQ : Q.IsPrime]
    (hQ_over : Q.comap Polynomial.C = maximalIdeal A)
    (hQmC : Q = (maximalIdeal A).map Polynomial.C) :
    let B := Localization.AtPrime Q
    IsLocalRing.depth (ModuleCat.of B (B ⊗[A] M)) = IsLocalRing.depth (ModuleCat.of A M) := by
  intro B
  let m := maximalIdeal A
  let I : Ideal B := m.map (algebraMap A B)
  obtain ⟨hff, _, hExt_I⟩ := depth_poly_loc_setup M Q hQ_over
  haveI := hff
  have hI_eq : I = (m.map Polynomial.C).map (algebraMap (Polynomial A) B) := by
    change m.map ((algebraMap (Polynomial A) B).comp Polynomial.C) = _
    exact (Ideal.map_map _ _).symm
  have hmB_eq : maximalIdeal B = I := by
    rw [hI_eq, ← hQmC, Localization.AtPrime.map_eq_maximalIdeal]
  have hsub_iff : ∀ k : ℕ,
      Subsingleton (Ext.{0} (ModuleCat.of B (B ⧸ maximalIdeal B)) (ModuleCat.of B (B ⊗[A] M)) k) ↔
      Subsingleton (Ext.{0} (ModuleCat.of A (A ⧸ m)) (ModuleCat.of A M) k) := by
    intro k
    obtain ⟨eExt⟩ := hExt_I k
    let isoSub : ModuleCat.of B (B ⧸ I) ≅ ModuleCat.of B (B ⧸ maximalIdeal B) := by
      rw [hmB_eq]
    let eAll := eExt.trans (extEquivOfIso (R := B) isoSub (Iso.refl (ModuleCat.of B (B ⊗[A] M))) k)
    constructor
    · intro hB
      haveI : Subsingleton (B ⊗[A] Ext.{0} (ModuleCat.of A (A ⧸ m)) (ModuleCat.of A M) k) :=
        eAll.symm.surjective.subsingleton
      have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B)
        (Ext.{0} (ModuleCat.of A (A ⧸ m)) (ModuleCat.of A M) k)
      exact hinj.subsingleton
    · intro hA
      haveI := hA
      haveI : Subsingleton (B ⊗[A] Ext.{0} (ModuleCat.of A (A ⧸ m)) (ModuleCat.of A M) k) :=
        inferInstance
      exact eAll.surjective.subsingleton
  unfold IsLocalRing.depth Ideal.depth moduleDepth
  congr 1; ext n
  exact forall₂_congr fun k _ => hsub_iff k

private lemma fB_on_ext_reg_surj {A B : Type} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [Algebra A B]
    (M : Type) [AddCommGroup M] [Module A M] (fB : B)
    (hfB_mem_mB : fB ∈ maximalIdeal B)
    (hI_le_mB : (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B)
    (hfB_reg : IsSMulRegular (B ⧸ (maximalIdeal A).map (algebraMap A B)) fB)
    (k : ℕ)
    (hExt : Nonempty (B ⊗[A] Ext.{0} (ModuleCat.of A (A ⧸ maximalIdeal A)) (ModuleCat.of A M) k ≃ₗ[B]
      Ext.{0} (ModuleCat.of B (B ⧸ (maximalIdeal A).map (algebraMap A B))) (ModuleCat.of B (B ⊗[A] M)) k)) :
    let m := maximalIdeal A
    let I : Ideal B := m.map (algebraMap A B)
    IsSMulRegular (Ext.{0} (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B (B ⊗[A] M)) k) fB ∧
    (Function.Surjective (fun α : Ext.{0} (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B (B ⊗[A] M)) k => fB • α) ↔
      Subsingleton (Ext.{0} (ModuleCat.of A (A ⧸ m)) (ModuleCat.of A M) k)) := by
  classical
  intro m I
  let eQuot : (B ⧸ I) ≃ₗ[B] B ⊗[A] (A ⧸ m) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B m).toLinearEquiv
  let E := Ext.{0} (ModuleCat.of A (A ⧸ m)) (ModuleCat.of A M) k
  have hm_ann : ∀ a ∈ m, ∀ α : E, a • α = 0 := by
    intro a ha α
    rw [ext_smul_eq_precomp]
    have h0 : ModuleCat.ofHom (LinearMap.lsmul A (ModuleCat.of A (A ⧸ m)) a) = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk m (a * r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r m ha)
    rw [h0, Ext.mk₀_zero, Ext.zero_comp]
  let κ := A ⧸ m
  letI : Field κ := Ideal.Quotient.field m
  letI : Module κ E :=
    { smul := fun c α => Quotient.liftOn' c (fun a => a • α) (fun a₁ a₂ h => by
        have hdiff : a₁ - a₂ ∈ m := Ideal.Quotient.eq.mp (Quotient.sound' h)
        have h0 : (a₁ - a₂) • α = 0 := hm_ann (a₁ - a₂) hdiff α
        rw [sub_smul, sub_eq_zero] at h0
        exact h0)
      one_smul := fun α => one_smul A α
      mul_smul := fun c₁ c₂ α => by
        obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
        obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
        exact mul_smul a₁ a₂ α
      smul_zero := fun c => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact smul_zero a
      smul_add := fun c α β => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact smul_add a α β
      add_smul := fun c₁ c₂ α => by
        obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
        obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
        exact add_smul a₁ a₂ α
      zero_smul := fun α => zero_smul A α }
  haveI : IsScalarTower A κ E := ⟨fun a c α => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact mul_smul a r α⟩
  let bE := Basis.ofVectorSpace κ E
  let ι := Basis.ofVectorSpaceIndex κ E
  let eE_A : E ≃ₗ[A] (ι →₀ κ) :=
    { __ := bE.repr.toAddEquiv
      map_smul' := fun a α => by
        change bE.repr (a • α) = a • bE.repr α
        have h1 : a • α = (Ideal.Quotient.mk m a) • α := rfl
        rw [h1, map_smul]; rfl }
  let eFinsupp_B : B ⊗[A] (ι →₀ κ) ≃ₗ[B] (ι →₀ (B ⊗[A] κ)) :=
    { __ := (TensorProduct.finsuppRight A B κ ι).toAddEquiv
      map_smul' := fun b t => by
        let φ := TensorProduct.finsuppRight A B κ ι
        induction t with
        | zero =>
          change φ (b • (0 : B ⊗[A] (ι →₀ κ))) = b • φ 0
          rw [smul_zero, φ.map_zero, smul_zero]
        | add x y hx hy =>
          change φ (b • (x + y)) = b • φ (x + y)
          rw [smul_add, φ.map_add, φ.map_add, smul_add]
          exact congr_arg₂ (· + ·) hx hy
        | tmul b' p =>
          ext i
          change φ ((b * b') ⊗ₜ[A] p) i = b • (φ (b' ⊗ₜ[A] p) i)
          simp [φ, TensorProduct.finsuppRight_apply_tmul_apply, smul_tmul'] }
  let eAll : Ext.{0} (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B (B ⊗[A] M)) k ≃ₗ[B]
      (ι →₀ (B ⧸ I)) :=
    (Classical.choice hExt).symm.trans
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) eE_A).trans
        (eFinsupp_B.trans (Finsupp.mapRange.linearEquiv eQuot.symm)))
  have hreg_finsupp : IsSMulRegular (ι →₀ (B ⧸ I)) fB := by
    intro u v huv
    ext i
    exact hfB_reg (Finsupp.ext_iff.mp huv i)
  constructor
  · intro α β h
    apply eAll.injective
    apply hreg_finsupp
    change fB • eAll α = fB • eAll β
    rw [← map_smul, ← map_smul]
    exact congr_arg eAll h
  · constructor
    · intro hsurj
      haveI : IsEmpty ι := by
        refine ⟨fun i => ?_⟩
        let target : ι →₀ (B ⧸ I) := Finsupp.single i (1 : B ⧸ I)
        obtain ⟨α, hα⟩ := hsurj (eAll.symm target)
        have hα' : fB • α = eAll.symm target := hα
        have h1 : fB • eAll α = target := by
          rw [← map_smul, hα', eAll.apply_symm_apply]
        have hi := Finsupp.ext_iff.mp h1 i
        simp only [Finsupp.coe_smul, Pi.smul_apply, target, Finsupp.single_eq_same] at hi
        obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (eAll α i)
        rw [← hc] at hi
        have hdiff : fB * c - 1 ∈ I := Ideal.Quotient.eq.mp hi
        have h1_mB : (1 : B) ∈ maximalIdeal B := by
          have hsub := Ideal.sub_mem (maximalIdeal B)
            (Ideal.mul_mem_right c _ hfB_mem_mB) (hI_le_mB hdiff)
          simpa only [sub_sub_cancel] using hsub
        exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top
          (Ideal.eq_top_of_isUnit_mem _ h1_mB isUnit_one)
      haveI : Subsingleton (ι →₀ κ) := inferInstance
      exact eE_A.injective.subsingleton
    · intro hsub
      haveI := hsub
      haveI : Subsingleton (ι →₀ κ) := eE_A.surjective.subsingleton
      haveI : IsEmpty ι := ⟨fun i => by
        have h0 : Finsupp.single i (1 : κ) = 0 := Subsingleton.elim _ _
        have := Finsupp.ext_iff.mp h0 i
        simp at this⟩
      haveI : Subsingleton (ι →₀ (B ⧸ I)) := inferInstance
      haveI : Subsingleton (Ext.{0} (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B (B ⊗[A] M)) k) :=
        eAll.injective.subsingleton
      exact fun β => ⟨0, Subsingleton.elim _ _⟩

private lemma depth_succ_of_regular_quotient {A B : Type} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [Algebra A B]
    (M : Type) [AddCommGroup M] [Module A M] (fB : B) (I : Ideal B)
    (proj : (B ⧸ I) →ₗ[B] (B ⧸ maximalIdeal B)) (hproj_surj : Function.Surjective proj)
    (h0 : ModuleCat.ofHom (LinearMap.lsmul B (B ⧸ I) fB) ≫ ModuleCat.ofHom proj = 0)
    (hS : (ShortComplex.mk (ModuleCat.ofHom (LinearMap.lsmul B (B ⧸ I) fB)) (ModuleCat.ofHom proj) h0).ShortExact)
    (hfB_on_Ext : ∀ k : ℕ,
      IsSMulRegular (Ext.{0} (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B (B ⊗[A] M)) k) fB ∧
      (Function.Surjective (fun α : Ext.{0} (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B (B ⊗[A] M)) k => fB • α) ↔
        Subsingleton (Ext.{0} (ModuleCat.of A (A ⧸ maximalIdeal A)) (ModuleCat.of A M) k))) :
    IsLocalRing.depth (ModuleCat.of B (B ⊗[A] M)) = IsLocalRing.depth (ModuleCat.of A M) + 1 := by
  let m := maximalIdeal A
  let S : ShortComplex (ModuleCat.{0} B) :=
    ShortComplex.mk (ModuleCat.ofHom (LinearMap.lsmul B (B ⧸ I) fB)) (ModuleCat.ofHom proj) h0
  have hS' : S.ShortExact := hS
  have hExt0_sub : Subsingleton (Ext.{0} (ModuleCat.of B (B ⧸ maximalIdeal B))
      (ModuleCat.of B (B ⊗[A] M)) 0) := by
    refine ⟨fun α β => ?_⟩
    have h0' : (Ext.mk₀ S.f).comp ((Ext.mk₀ S.g).comp (α - β) (zero_add 0)) (zero_add 0) = 0 := by
      rw [← Ext.comp_assoc (a₁₂ := 0) (a₂₃ := 0) _ _ _ (zero_add 0) (zero_add 0) (zero_add 0),
          Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.zero_comp]
    have h0'' : fB • ((Ext.mk₀ S.g).comp (α - β) (zero_add 0)) = 0 := by
      rw [ext_smul_eq_precomp fB]; exact h0'
    have hg0 : (Ext.mk₀ S.g).comp (α - β) (zero_add 0) = 0 := by
      apply (hfB_on_Ext 0).1
      change fB • ((Ext.mk₀ S.g).comp (α - β) (zero_add 0)) = fB • 0
      rw [smul_zero]; exact h0''
    have hαβ : α - β = 0 := by
      apply (extZeroEquiv B (B ⧸ maximalIdeal B) (B ⊗[A] M)).injective
      rw [map_zero]
      apply LinearMap.ext; intro x
      obtain ⟨y, rfl⟩ := hproj_surj x
      have hg0' := congr_arg (extZeroEquiv B (B ⧸ I) (B ⊗[A] M)) hg0
      rw [map_zero] at hg0'
      have hcomp : extZeroEquiv B (B ⧸ I) (B ⊗[A] M) ((Ext.mk₀ S.g).comp (α - β) (zero_add 0)) =
          (extZeroEquiv B (B ⧸ maximalIdeal B) (B ⊗[A] M) (α - β)).comp proj := by
        have hmk : α - β = Ext.mk₀ (ModuleCat.ofHom (extZeroEquiv B (B ⧸ maximalIdeal B) (B ⊗[A] M) (α - β))) :=
          ((extZeroEquiv B (B ⧸ maximalIdeal B) (B ⊗[A] M)).symm_apply_apply (α - β)).symm
        conv_lhs => rw [hmk]
        rw [Ext.mk₀_comp_mk₀]
        exact (extZeroEquiv B (B ⧸ I) (B ⊗[A] M)).apply_symm_apply _
      rw [hcomp] at hg0'
      exact LinearMap.congr_fun hg0' y
    exact sub_eq_zero.mp hαβ
  have hsucc_iff : ∀ k : ℕ,
      Subsingleton (Ext.{0} (ModuleCat.of B (B ⧸ maximalIdeal B))
        (ModuleCat.of B (B ⊗[A] M)) (k + 1)) ↔
      Subsingleton (Ext.{0} (ModuleCat.of A (A ⧸ m)) (ModuleCat.of A M) k) := by
    intro k
    rw [← (hfB_on_Ext k).2]
    constructor
    · intro hsub β
      have h0' : hS'.extClass.comp β (show 1 + k = k + 1 by omega) = 0 := Subsingleton.elim _ _
      obtain ⟨α, hα⟩ := Ext.contravariant_sequence_exact₁ hS' (ModuleCat.of B (B ⊗[A] M)) β
        (show 1 + k = k + 1 by omega) h0'
      exact ⟨α, by change fB • α = β; rw [ext_smul_eq_precomp fB]; exact hα⟩
    · intro hsurj
      refine ⟨fun α β => ?_⟩
      have hf0 : (Ext.mk₀ S.f).comp ((Ext.mk₀ S.g).comp (α - β) (zero_add (k + 1))) (zero_add (k + 1)) = 0 := by
        rw [← Ext.comp_assoc (a₁₂ := 0) (a₂₃ := k + 1) _ _ _ (zero_add 0) (zero_add (k + 1)) (zero_add (k + 1)),
            Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.zero_comp]
      have hf0' : fB • ((Ext.mk₀ S.g).comp (α - β) (zero_add (k + 1))) = 0 := by
        rw [ext_smul_eq_precomp fB]; exact hf0
      have hg0 : (Ext.mk₀ S.g).comp (α - β) (zero_add (k + 1)) = 0 := by
        apply (hfB_on_Ext (k + 1)).1
        change fB • ((Ext.mk₀ S.g).comp (α - β) (zero_add (k + 1))) = fB • 0
        rw [smul_zero]; exact hf0'
      obtain ⟨γ, hγ⟩ := Ext.contravariant_sequence_exact₃ hS' (ModuleCat.of B (B ⊗[A] M)) (α - β) hg0
        (show 1 + k = k + 1 by omega)
      obtain ⟨δ, hδ⟩ := hsurj γ
      have hγ0 : hS'.extClass.comp γ (show 1 + k = k + 1 by omega) = 0 := by
        rw [← hδ]
        change hS'.extClass.comp (fB • δ) (show 1 + k = k + 1 by omega) = 0
        rw [ext_smul_eq_precomp fB,
            ← Ext.comp_assoc (a₁₂ := 1) (a₂₃ := k) hS'.extClass (Ext.mk₀ S.f) δ
              (add_zero 1) (zero_add k) (show 1 + k = k + 1 by omega)]
        simp [ShortComplex.ShortExact.extClass_comp]
      rw [hγ0] at hγ
      exact sub_eq_zero.mp hγ.symm
  unfold IsLocalRing.depth Ideal.depth moduleDepth
  let SA : Set ℕ∞ := {n : ℕ∞ | ∀ i : ℕ, (i : ℕ∞) < n →
    Subsingleton (Ext.{0} (ModuleCat.of A (A ⧸ m)) (ModuleCat.of A M) i)}
  let SB : Set ℕ∞ := {n : ℕ∞ | ∀ i : ℕ, (i : ℕ∞) < n →
    Subsingleton (Ext.{0} (ModuleCat.of B (B ⧸ maximalIdeal B)) (ModuleCat.of B (B ⊗[A] M)) i)}
  change sSup SB = sSup SA + 1
  have hmem_succ : ∀ n : ℕ∞, n + 1 ∈ SB ↔ n ∈ SA := by
    intro n
    constructor
    · intro h i hi
      have hi1 : ((i + 1 : ℕ) : ℕ∞) < n + 1 := by
        cases n with
        | top => exact WithTop.coe_lt_top (i + 1)
        | coe k =>
          have hik : i < k := by exact_mod_cast hi
          exact_mod_cast (show i + 1 < k + 1 by omega)
      exact (hsucc_iff i).mp (h (i + 1) hi1)
    · intro h i hi
      cases i with
      | zero => exact hExt0_sub
      | succ j =>
        have hj : (j : ℕ∞) < n := by
          cases n with
          | top => exact WithTop.coe_lt_top j
          | coe k =>
            have hjk : j + 1 < k + 1 := by exact_mod_cast hi
            exact_mod_cast (show j < k by omega)
        exact (hsucc_iff j).mpr (h j hj)
  apply le_antisymm
  · refine sSup_le fun b hb => ?_
    cases b with
    | top =>
      have htopA : (⊤ : ℕ∞) ∈ SA := (hmem_succ ⊤).mp (by simpa using hb)
      rw [top_le_iff.mp (le_sSup htopA), top_add]
    | coe k =>
      cases k with
      | zero => exact zero_le _
      | succ j =>
        have hjA : (j : ℕ∞) ∈ SA := (hmem_succ j).mp hb
        exact add_le_add_right (le_sSup hjA) 1
  · cases hSA : sSup SA with
    | top =>
      rw [top_add, top_le_iff, eq_top_iff]
      refine le_sSup (fun i _ => ?_)
      cases i with
      | zero => exact hExt0_sub
      | succ j =>
        have hnotle : ¬ sSup SA ≤ (j : ℕ∞) := by rw [hSA]; exact not_le_of_gt (WithTop.coe_lt_top j)
        rw [sSup_le_iff] at hnotle
        push_neg at hnotle
        obtain ⟨n, hnSA, hjn⟩ := hnotle
        exact (hsucc_iff j).mpr (hnSA j hjn)
    | coe k =>
      have hkSA : (k : ℕ∞) ∈ SA := fun i hi => by
        have hnotle : ¬ sSup SA ≤ (i : ℕ∞) := by rw [hSA]; exact not_le_of_gt hi
        rw [sSup_le_iff] at hnotle
        push_neg at hnotle
        obtain ⟨n, hnSA, hin⟩ := hnotle
        exact hnSA i hin
      exact le_sSup ((hmem_succ k).mpr hkSA)

private lemma depth_poly_loc_caseB {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (M : Type) [AddCommGroup M] [Module A M]
    (Q : Ideal (Polynomial A)) [hQ : Q.IsPrime]
    (hQ_over : Q.comap Polynomial.C = maximalIdeal A)
    (hQne : Q ≠ (maximalIdeal A).map Polynomial.C) :
    let B := Localization.AtPrime Q
    IsLocalRing.depth (ModuleCat.of B (B ⊗[A] M)) = IsLocalRing.depth (ModuleCat.of A M) + 1 := by
  classical
  intro B
  let m := maximalIdeal A
  let I : Ideal B := m.map (algebraMap A B)
  obtain ⟨hff, hloc, hExt_I⟩ := depth_poly_loc_setup M Q hQ_over
  haveI := hff
  haveI := hloc
  have hI_eq : I = (m.map Polynomial.C).map (algebraMap (Polynomial A) B) := by
    change m.map ((algebraMap (Polynomial A) B).comp Polynomial.C) = _
    exact (Ideal.map_map _ _).symm
  rcases poly_prime_over_maximal_cases Q hQ_over with hEq | ⟨f, _, hfQ, hf_irr, hQ_eq⟩
  · exact absurd hEq hQne
  · let fB : B := algebraMap (Polynomial A) B f
    have hmB_eq : maximalIdeal B = I ⊔ Ideal.span ({fB} : Set B) := by
      have hmax : maximalIdeal B = Q.map (algebraMap (Polynomial A) B) :=
        Localization.AtPrime.map_eq_maximalIdeal.symm
      apply le_antisymm
      · rw [hmax, Ideal.map_le_iff_le_comap]
        have h1 : m.map Polynomial.C ≤ (I ⊔ Ideal.span ({fB} : Set B)).comap (algebraMap (Polynomial A) B) := by
          rw [← Ideal.map_le_iff_le_comap, ← hI_eq]; exact le_sup_left
        have h2 : Ideal.span ({f} : Set (Polynomial A)) ≤
            (I ⊔ Ideal.span ({fB} : Set B)).comap (algebraMap (Polynomial A) B) := by
          rw [Ideal.span_singleton_le_iff_mem]
          exact Ideal.mem_sup_right (Ideal.subset_span rfl)
        exact le_trans hQ_eq.le (sup_le h1 h2)
      · refine sup_le ?_ ?_
        · rw [Ideal.map_le_iff_le_comap]
          intro a ha
          exact (IsLocalRing.mem_maximalIdeal _).mpr (fun hu =>
            (IsLocalRing.mem_maximalIdeal _).mp ha (isUnit_of_map_unit (algebraMap A B) a hu))
        · rw [Ideal.span_singleton_le_iff_mem, hmax]
          exact Ideal.mem_map_of_mem (algebraMap (Polynomial A) B) hfQ
    haveI hmC_prime : (m.map Polynomial.C).IsPrime := map_C_isPrime m
    have hdisj : Disjoint (Q.primeCompl : Set (Polynomial A)) (m.map Polynomial.C : Set (Polynomial A)) := by
      rw [Set.disjoint_left]; intro g hg1 hg2
      exact hg1 (hQ_eq ▸ Ideal.mem_sup_left hg2)
    haveI hI_prime : I.IsPrime := by
      rw [hI_eq]
      exact IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl B _ hmC_prime hdisj
    have hfB_not_I : fB ∉ I := by
      intro hfI
      have hcomap := IsLocalization.comap_map_of_isPrime_disjoint Q.primeCompl B
        (m.map Polynomial.C) hmC_prime hdisj
      have hf_in_mC : f ∈ m.map Polynomial.C := by
        rw [← hcomap]; exact hI_eq ▸ hfI
      have hπf : f.map (Ideal.Quotient.mk m) = 0 := by
        let π : Polynomial A →+* Polynomial (A ⧸ m) := Polynomial.mapRingHom (Ideal.Quotient.mk m)
        have hle : m.map Polynomial.C ≤ RingHom.ker π := by
          rw [Ideal.map_le_iff_le_comap]
          intro a ha
          change π (Polynomial.C a) = 0
          rw [show π (Polynomial.C a) = Polynomial.C (Ideal.Quotient.mk m a) from Polynomial.map_C _,
              Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
        exact hle hf_in_mC
      exact hf_irr.ne_zero hπf
    have hfB_reg : IsSMulRegular (B ⧸ I) fB := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hmem : fB * (a - b) ∈ I := by
        rw [mul_sub]; exact Ideal.Quotient.eq.mp hxy
      exact Ideal.Quotient.eq.mpr ((hI_prime.mem_or_mem hmem).resolve_left hfB_not_I)
    have hI_le_mB : I ≤ maximalIdeal B := by rw [hmB_eq]; exact le_sup_left
    have hfB_mem_mB : fB ∈ maximalIdeal B := by rw [hmB_eq]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    -- Short exact sequence `0 → B ⧸ I --(·fB)--> B ⧸ I → B ⧸ maximalIdeal B → 0` in `ModuleCat B`
    let proj : (B ⧸ I) →ₗ[B] (B ⧸ maximalIdeal B) :=
      { toFun := Ideal.Quotient.lift I (Ideal.Quotient.mk (maximalIdeal B)) (fun b hb =>
          Ideal.Quotient.eq_zero_iff_mem.mpr (hI_le_mB hb))
        map_add' := fun x y => RingHom.map_add _ x y
        map_smul' := fun r x => by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk (maximalIdeal B) (r * b) = r • Ideal.Quotient.mk (maximalIdeal B) b
          rw [RingHom.map_mul]; rfl }
    have hproj_surj : Function.Surjective proj := fun y => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I b, rfl⟩
    let S : ShortComplex (ModuleCat.{0} B) :=
      ShortComplex.mk (ModuleCat.ofHom (LinearMap.lsmul B (B ⧸ I) fB)) (ModuleCat.ofHom proj) (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (maximalIdeal B) (fB * b) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right b _ hfB_mem_mB))
    have hS : S.ShortExact := by
      refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        ext x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [S, ModuleCat.hom_ofHom, LinearMap.mem_range, LinearMap.mem_ker,
          LinearMap.lsmul_apply]
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hsub : fB * c - b ∈ I := Ideal.Quotient.eq.mp hy
          have hb : b ∈ maximalIdeal B := by
            have h1 : fB * c - (fB * c - b) ∈ maximalIdeal B :=
              Ideal.sub_mem _ (Ideal.mul_mem_right c _ hfB_mem_mB) ((hmB_eq ▸ le_sup_left) hsub)
            simpa only [sub_sub_cancel] using h1
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hb
        · intro hb
          have hb_mB : b ∈ maximalIdeal B := Ideal.Quotient.eq_zero_iff_mem.mp hb
          rw [hmB_eq, Submodule.mem_sup] at hb_mB
          obtain ⟨u, hu, v, hv, rfl⟩ := hb_mB
          rw [Ideal.mem_span_singleton] at hv
          obtain ⟨c, rfl⟩ := hv
          refine ⟨Ideal.Quotient.mk I c, ?_⟩
          apply Ideal.Quotient.eq.mpr
          have hsub : fB * c - (u + fB * c) = -u := by ring
          change fB * c - (u + fB * c) ∈ I
          rw [hsub]
          exact Submodule.neg_mem I hu
      · rw [ModuleCat.mono_iff_injective]; exact hfB_reg
      · rw [ModuleCat.epi_iff_surjective]; exact hproj_surj
    have hfB_on_Ext : ∀ k : ℕ,
        IsSMulRegular (Ext.{0} (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B (B ⊗[A] M)) k) fB ∧
        (Function.Surjective (fun α : Ext.{0} (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B (B ⊗[A] M)) k => fB • α) ↔
          Subsingleton (Ext.{0} (ModuleCat.of A (A ⧸ m)) (ModuleCat.of A M) k)) :=
      fun k => fB_on_ext_reg_surj (A := A) (B := B) M fB hfB_mem_mB hI_le_mB hfB_reg k (hExt_I k)
    exact depth_succ_of_regular_quotient (A := A) (B := B) M fB I proj hproj_surj S.zero hS hfB_on_Ext

private lemma depth_poly_loc {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (M : Type) [AddCommGroup M] [Module A M]
    (Q : Ideal (Polynomial A)) [hQ : Q.IsPrime]
    (hQ_over : Q.comap Polynomial.C = maximalIdeal A) :
    let B := Localization.AtPrime Q
    (Q = (maximalIdeal A).map Polynomial.C →
      IsLocalRing.depth (ModuleCat.of B (B ⊗[A] M)) = IsLocalRing.depth (ModuleCat.of A M)) ∧
    (Q ≠ (maximalIdeal A).map Polynomial.C →
      IsLocalRing.depth (ModuleCat.of B (B ⊗[A] M)) = IsLocalRing.depth (ModuleCat.of A M) + 1) :=
  ⟨depth_poly_loc_caseA M Q hQ_over, depth_poly_loc_caseB M Q hQ_over⟩

/-! ### Part 5: Transport Across Ring Isomorphisms, 1-Variable Theorem, and `MvPolynomial` Induction -/

private def ringEquivInvPair {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (e : R₁ ≃+* R₂) :
    RingHomInvPair e.toRingHom e.symm.toRingHom :=
  ⟨RingHom.ext e.symm_apply_apply, RingHom.ext e.apply_symm_apply⟩

private def ringEquivInvPairSymm {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (e : R₁ ≃+* R₂) :
    RingHomInvPair e.symm.toRingHom e.toRingHom :=
  ⟨RingHom.ext e.apply_symm_apply, RingHom.ext e.symm_apply_apply⟩

attribute [local instance] ringEquivInvPair ringEquivInvPairSymm

private def linearMapAddEquivOfSemilinear {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂)
    {N₁ N₂ M₁ M₂ : Type} [AddCommGroup N₁] [Module R₁ N₁] [AddCommGroup N₂] [Module R₂ N₂]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (fN : N₁ ≃ₛₗ[e.toRingHom] N₂) (fM : M₁ ≃ₛₗ[e.toRingHom] M₂) :
    (N₁ →ₗ[R₁] M₁) ≃+ (N₂ →ₗ[R₂] M₂) where
  toFun g :=
    { toFun := fun x => fM (g (fN.symm x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply]
        rw [map_smulₛₗ fN.symm, map_smul, map_smulₛₗ fM]
        change e (e.symm r) • fM (g (fN.symm x)) = r • fM (g (fN.symm x))
        rw [e.apply_symm_apply] }
  invFun h :=
    { toFun := fun x => fM.symm (h (fN x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply]
        rw [map_smulₛₗ fN, map_smul, map_smulₛₗ fM.symm]
        change e.symm (e r) • fM.symm (h (fN x)) = r • fM.symm (h (fN x))
        rw [e.symm_apply_apply] }
  left_inv g := by
    apply LinearMap.ext; intro x
    change fM.symm (fM (g (fN.symm (fN x)))) = g x
    rw [fN.symm_apply_apply, fM.symm_apply_apply]
  right_inv h := by
    apply LinearMap.ext; intro x
    change fM (fM.symm (h (fN (fN.symm x)))) = h x
    rw [fN.apply_symm_apply, fM.apply_symm_apply]
  map_add' g₁ g₂ := by
    apply LinearMap.ext; intro x
    change fM (g₁ (fN.symm x) + g₂ (fN.symm x)) = fM (g₁ (fN.symm x)) + fM (g₂ (fN.symm x))
    exact map_add fM _ _

private noncomputable def addEquivOfExactSquare {F₁ K₁ E₁ F₂ K₂ E₂ : Type}
    [AddCommGroup F₁] [AddCommGroup K₁] [AddCommGroup E₁]
    [AddCommGroup F₂] [AddCommGroup K₂] [AddCommGroup E₂]
    (i₁ : F₁ →+ K₁) (d₁ : K₁ →+ E₁) (i₂ : F₂ →+ K₂) (d₂ : K₂ →+ E₂)
    (eF : F₁ ≃+ F₂) (eK : K₁ ≃+ K₂)
    (hcomm : ∀ x, i₂ (eF x) = eK (i₁ x))
    (hex₁ : ∀ y, d₁ y = 0 ↔ ∃ x, i₁ x = y) (hex₂ : ∀ y, d₂ y = 0 ↔ ∃ x, i₂ x = y)
    (hd₁ : Function.Surjective d₁) (hd₂ : Function.Surjective d₂) :
    E₁ ≃+ E₂ := by
  have hker_iff : ∀ g : K₁, d₁ g = 0 ↔ d₂ (eK g) = 0 := fun g => by
    rw [hex₁ g, hex₂ (eK g)]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨eF x, hcomm x⟩
    · rintro ⟨x, hx⟩; refine ⟨eF.symm x, eK.injective ?_⟩; rw [← hcomm, eF.apply_symm_apply, hx]
  let eQ1 := QuotientAddGroup.quotientKerEquivOfSurjective d₁ hd₁
  let eQ2 := QuotientAddGroup.quotientKerEquivOfSurjective d₂ hd₂
  let eQuot : (K₁ ⧸ d₁.ker) ≃+ (K₂ ⧸ d₂.ker) :=
    QuotientAddGroup.congr d₁.ker d₂.ker eK (by
      ext h; simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker]
      constructor
      · rintro ⟨g, hg, rfl⟩; exact (hker_iff g).mp hg
      · intro hh; exact ⟨eK.symm h, (hker_iff _).mpr (by simpa using hh), eK.apply_symm_apply h⟩)
  exact eQ1.symm.trans (eQuot.trans eQ2)

private lemma ext_subsingleton_of_ringEquiv {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂)
    {M₁ M₂ : Type} [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (fM : M₁ ≃ₛₗ[e.toRingHom] M₂) :
    ∀ (n : ℕ) {N₁ N₂ : Type} [AddCommGroup N₁] [Module R₁ N₁] [AddCommGroup N₂] [Module R₂ N₂],
      (N₁ ≃ₛₗ[e.toRingHom] N₂) →
      Nonempty (Ext.{0} (ModuleCat.of R₁ N₁) (ModuleCat.of R₁ M₁) n ≃+
        Ext.{0} (ModuleCat.of R₂ N₂) (ModuleCat.of R₂ M₂) n) := by
  intro n
  induction n with
  | zero =>
    intro N₁ N₂ _ _ _ _ fN
    let eHom : (N₁ →ₗ[R₁] M₁) ≃+ (N₂ →ₗ[R₂] M₂) :=
      { toFun := fun g =>
          { toFun := fun x => fM (g (fN.symm x))
            map_add' := fun x y => by simp
            map_smul' := fun r x => by
              simp only [RingHom.id_apply]
              rw [map_smulₛₗ fN.symm, map_smul, map_smulₛₗ fM]
              simp }
        invFun := fun h =>
          { toFun := fun x => fM.symm (h (fN x))
            map_add' := fun x y => by simp
            map_smul' := fun r x => by
              simp only [RingHom.id_apply]
              rw [map_smulₛₗ fN, map_smul, map_smulₛₗ fM.symm]
              simp }
        left_inv := fun g => by ext x; simp
        right_inv := fun h => by ext x; simp
        map_add' := fun g₁ g₂ => by ext x; simp }
    exact ⟨(extZeroEquiv R₁ N₁ M₁).toAddEquiv.trans
      (eHom.trans (extZeroEquiv R₂ N₂ M₂).symm.toAddEquiv)⟩
  | succ m ih =>
    intro N₁ N₂ _ _ _ _ fN
    -- Free presentation `0 → K₁ → (N₁ →₀ R₁) → N₁ → 0` and its transport `0 → K₂ → (N₁ →₀ R₂) → N₂ → 0`
    let F₁ := N₁ →₀ R₁
    let F₂ := N₁ →₀ R₂
    let p₁ : F₁ →ₗ[R₁] N₁ := Finsupp.linearCombination R₁ id
    let p₂ : F₂ →ₗ[R₂] N₂ := Finsupp.linearCombination R₂ (fun x => fN x)
    have hp₁ : Function.Surjective p₁ := fun x =>
      ⟨Finsupp.single x 1, by
        change Finsupp.linearCombination R₁ id (Finsupp.single x 1) = x
        rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
    have hp₂ : Function.Surjective p₂ := fun y =>
      ⟨Finsupp.single (fN.symm y) 1, by
        change Finsupp.linearCombination R₂ (fun z => fN z) (Finsupp.single (fN.symm y) 1) = y
        rw [Finsupp.linearCombination_single, one_smul, fN.apply_symm_apply]⟩
    let fF : F₁ ≃ₛₗ[e.toRingHom] F₂ :=
      { toFun := Finsupp.mapRange e (map_zero e)
        invFun := Finsupp.mapRange e.symm (map_zero e.symm)
        left_inv := fun u => by ext x; simp
        right_inv := fun u => by ext x; simp
        map_add' := fun u v => by
          ext x
          rw [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.add_apply,
              Finsupp.mapRange_apply, Finsupp.mapRange_apply, map_add]
        map_smul' := fun r u => by
          ext x
          rw [Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.smul_apply,
              Finsupp.mapRange_apply, smul_eq_mul, smul_eq_mul, map_mul]
          rfl }
    have hcomm : ∀ u : F₁, p₂ (fF u) = fN (p₁ u) := by
      intro u
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | single x r =>
        change Finsupp.linearCombination R₂ (fun z => fN z) (Finsupp.mapRange e (map_zero e) (Finsupp.single x r)) =
          fN (Finsupp.linearCombination R₁ id (Finsupp.single x r))
        rw [Finsupp.mapRange_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
            id_eq, map_smulₛₗ fN]
        rfl
    let K₁ := LinearMap.ker p₁
    let K₂ := LinearMap.ker p₂
    let fK : K₁ ≃ₛₗ[e.toRingHom] K₂ :=
      { toFun := fun ⟨u, hu⟩ => ⟨fF u, by
          change p₂ (fF u) = 0; rw [hcomm, hu, map_zero]⟩
        invFun := fun ⟨v, hv⟩ => ⟨fF.symm v, by
          change p₁ (fF.symm v) = 0
          apply fN.injective
          rw [← hcomm, fF.apply_symm_apply, map_zero]; exact hv⟩
        left_inv := fun ⟨u, _⟩ => Subtype.ext (fF.symm_apply_apply u)
        right_inv := fun ⟨v, _⟩ => Subtype.ext (fF.apply_symm_apply v)
        map_add' := fun ⟨u, _⟩ ⟨v, _⟩ => Subtype.ext (fF.map_add' u v)
        map_smul' := fun r ⟨u, _⟩ => Subtype.ext (fF.map_smul' r u) }
    let S₁ : ShortComplex (ModuleCat.{0} R₁) :=
      ShortComplex.mk (ModuleCat.ofHom K₁.subtype) (ModuleCat.ofHom p₁) (by ext ⟨u, hu⟩; exact hu)
    have hS₁ : S₁.ShortExact :=
      { exact := by rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; ext u; simp [S₁, K₁]
        mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective _).mpr hp₁ }
    let S₂ : ShortComplex (ModuleCat.{0} R₂) :=
      ShortComplex.mk (ModuleCat.ofHom K₂.subtype) (ModuleCat.ofHom p₂) (by ext ⟨u, hu⟩; exact hu)
    have hS₂ : S₂.ShortExact :=
      { exact := by rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; ext u; simp [S₂, K₂]
        mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective _).mpr hp₂ }
    haveI : Projective (ModuleCat.of R₁ F₁) :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne)
    haveI : Projective (ModuleCat.of R₂ F₂) :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne)
    cases m with
    | zero =>
      obtain ⟨δ₁, hδ₁_surj, hδ₁_ex⟩ :=
        ext_connecting_surj_exact (R := R₁) (K := K₁) (F := F₁) (N := N₁) M₁ K₁.subtype p₁ S₁.zero hS₁
          (fun α => Ext.eq_zero_of_projective α)
      obtain ⟨δ₂, hδ₂_surj, hδ₂_ex⟩ :=
        ext_connecting_surj_exact (R := R₂) (K := K₂) (F := F₂) (N := N₂) M₂ K₂.subtype p₂ S₂.zero hS₂
          (fun α => Ext.eq_zero_of_projective α)
      let eHomF : (F₁ →ₗ[R₁] M₁) ≃+ (F₂ →ₗ[R₂] M₂) := linearMapAddEquivOfSemilinear e fF fM
      let eHomK : (K₁ →ₗ[R₁] M₁) ≃+ (K₂ →ₗ[R₂] M₂) := linearMapAddEquivOfSemilinear e fK fM
      have hcomm_hom : ∀ h : F₁ →ₗ[R₁] M₁,
          (precompHom (M := M₂) K₂.subtype) (eHomF h) = eHomK ((precompHom (M := M₁) K₁.subtype) h) := by
        intro h; apply LinearMap.ext; rintro ⟨v, hv⟩; rfl
      exact ⟨addEquivOfExactSquare
        (precompHom (M := M₁) K₁.subtype).toAddMonoidHom δ₁.toAddMonoidHom
        (precompHom (M := M₂) K₂.subtype).toAddMonoidHom δ₂.toAddMonoidHom
        eHomF eHomK hcomm_hom (fun y => hδ₁_ex y) (fun y => hδ₂_ex y) hδ₁_surj hδ₂_surj⟩
    | succ k =>
      let e1 := extShiftEquiv (R := R₁) (K := K₁) (F := F₁) (N := N₁) M₁ K₁.subtype p₁ S₁.zero hS₁ k
        (fun α => Ext.eq_zero_of_projective α) (fun α => Ext.eq_zero_of_projective α)
      let e2 := extShiftEquiv (R := R₂) (K := K₂) (F := F₂) (N := N₂) M₂ K₂.subtype p₂ S₂.zero hS₂ k
        (fun α => Ext.eq_zero_of_projective α) (fun α => Ext.eq_zero_of_projective α)
      obtain ⟨eIH⟩ := ih fK
      exact ⟨e1.symm.toAddEquiv.trans (eIH.trans e2.toAddEquiv)⟩

private lemma moduleCat_isCohenMacaulay_of_ringEquiv {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    [IsLocalRing R₁] [IsLocalRing R₂] (e : R₁ ≃+* R₂)
    {M₁ M₂ : Type} [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (fM : M₁ ≃ₛₗ[e.toRingHom] M₂)
    (hCM : ModuleCatIsCM (ModuleCat.of R₁ M₁)) :
    ModuleCatIsCM (ModuleCat.of R₂ M₂) := by
  refine ⟨?_⟩
  rcases hCM.depth_eq_dim with hsub | heq
  · left; exact fM.surjective.subsingleton
  · right
    -- 1. `supportDim R₂ M₂ = supportDim R₁ M₁`
    have hsupp_eq : supportDim R₂ M₂ = supportDim R₁ M₁ := by
      let iso : Module.support R₁ M₁ ≃o Module.support R₂ M₂ :=
        { toFun := fun ⟨p, hp⟩ => ⟨PrimeSpectrum.comap e.symm.toRingHom p, by
            rw [Module.mem_support_iff'] at hp ⊢
            obtain ⟨x, hx⟩ := hp
            refine ⟨fM x, fun r hr => ?_⟩
            have hr' : e.symm r ∉ p.asIdeal := hr
            intro h0
            apply hx (e.symm r) hr'
            apply fM.injective
            rw [map_smulₛₗ fM, map_zero]
            simpa using h0⟩
          invFun := fun ⟨q, hq⟩ => ⟨PrimeSpectrum.comap e.toRingHom q, by
            rw [Module.mem_support_iff'] at hq ⊢
            obtain ⟨y, hy⟩ := hq
            refine ⟨fM.symm y, fun r hr => ?_⟩
            have hr' : e r ∉ q.asIdeal := hr
            intro h0
            apply hy (e r) hr'
            apply fM.symm.injective
            rw [map_smulₛₗ fM.symm, map_zero]
            simpa using h0⟩
          left_inv := fun ⟨p, _⟩ => Subtype.ext (PrimeSpectrum.ext (by ext r; simp))
          right_inv := fun ⟨q, _⟩ => Subtype.ext (PrimeSpectrum.ext (by
            ext r
            change e (e.symm r) ∈ q.asIdeal ↔ r ∈ q.asIdeal
            rw [e.apply_symm_apply]))
          map_rel_iff' := fun {p₁ p₂} => by
            change p₁.1.asIdeal.comap e.symm.toRingHom ≤ p₂.1.asIdeal.comap e.symm.toRingHom ↔
              p₁.1.asIdeal ≤ p₂.1.asIdeal
            constructor
            · intro h r hr
              have : e r ∈ p₂.1.asIdeal.comap e.symm.toRingHom := h (by simpa using hr)
              simpa using this
            · intro h r hr; exact h hr }
      exact (Order.krullDim_eq_of_orderIso iso).symm
    -- 2. `IsLocalRing.depth M₂ = IsLocalRing.depth M₁`
    have hm_eq : (maximalIdeal R₁).map e.toRingHom = maximalIdeal R₂ := by
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
      simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      constructor
      · rintro ⟨a, ha, hax⟩ hu
        have : a = x := e.injective hax
        subst this
        have hu' := hu.map e.symm.toRingHom
        simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply] at hu'
        exact ha hu'
      · intro hx
        refine ⟨x, fun hu => hx (hu.map e.toRingHom), rfl⟩
    let fRes : (R₁ ⧸ maximalIdeal R₁) ≃ₛₗ[e.toRingHom] (R₂ ⧸ maximalIdeal R₂) :=
      { toFun := Ideal.Quotient.lift (maximalIdeal R₁)
          ((Ideal.Quotient.mk (maximalIdeal R₂)).comp e.toRingHom) (fun a ha => by
            change Ideal.Quotient.mk (maximalIdeal R₂) (e a) = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (hm_eq ▸ Ideal.mem_map_of_mem e.toRingHom ha))
        invFun := Ideal.Quotient.lift (maximalIdeal R₂)
          ((Ideal.Quotient.mk (maximalIdeal R₁)).comp e.symm.toRingHom) (fun b hb => by
            change Ideal.Quotient.mk (maximalIdeal R₁) (e.symm b) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            have h1 : b ∈ (maximalIdeal R₁).map e.toRingHom := hm_eq.symm ▸ hb
            rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at h1
            obtain ⟨a, ha, rfl⟩ := h1
            simpa using ha)
        left_inv := fun x => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp
        right_inv := fun y => by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          simp
        map_add' := fun x y => map_add _ x y
        map_smul' := fun r x => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk _ (e (r * a)) = e r • Ideal.Quotient.mk _ (e a)
          rw [map_mul]; rfl }
    have hdepth_eq : IsLocalRing.depth (ModuleCat.of R₂ M₂) = IsLocalRing.depth (ModuleCat.of R₁ M₁) := by
      unfold IsLocalRing.depth Ideal.depth moduleDepth
      congr 1; ext n
      refine forall₂_congr fun i _ => ?_
      obtain ⟨eExt⟩ := ext_subsingleton_of_ringEquiv e fM i fRes
      exact ⟨fun h => eExt.injective.subsingleton, fun h => eExt.surjective.subsingleton⟩
    rw [hsupp_eq, hdepth_eq, heq]

private lemma isCohenMacaulay_of_ringEquiv {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂)
    {M₁ M₂ : Type} [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (fM : M₁ ≃ₛₗ[e.toRingHom] M₂) [hCM : ModuleIsCM R₁ M₁] :
    ModuleIsCM R₂ M₂ := by
  refine ⟨fun q hq => ?_⟩
  let p : Ideal R₁ := q.comap e.toRingHom
  haveI hp : p.IsPrime := Ideal.IsPrime.comap e.toRingHom
  have hCMp := hCM.depth_eq_dim p hp
  -- Ring isomorphism `eLoc : Localization.AtPrime p ≃+* Localization.AtPrime q`
  let φ : Localization.AtPrime p →+* Localization.AtPrime q :=
    IsLocalization.lift (M := p.primeCompl) (g := (algebraMap R₂ (Localization.AtPrime q)).comp e.toRingHom)
      (fun ⟨s, hs⟩ => IsLocalization.map_units (Localization.AtPrime q) (⟨e s, hs⟩ : q.primeCompl))
  let ψ : Localization.AtPrime q →+* Localization.AtPrime p :=
    IsLocalization.lift (M := q.primeCompl) (g := (algebraMap R₁ (Localization.AtPrime p)).comp e.symm.toRingHom)
      (fun ⟨t, ht⟩ => IsLocalization.map_units (Localization.AtPrime p) (⟨e.symm t, by
        change e (e.symm t) ∉ q; simpa using ht⟩ : p.primeCompl))
  let eLoc : Localization.AtPrime p ≃+* Localization.AtPrime q :=
    RingEquiv.ofHomInv φ ψ
      (by
        apply IsLocalization.ringHom_ext p.primeCompl
        apply RingHom.ext; intro a
        change ψ (φ (algebraMap R₁ _ a)) = algebraMap R₁ _ a
        have h1 : φ (algebraMap R₁ _ a) = algebraMap R₂ _ (e a) :=
          IsLocalization.lift_eq (M := p.primeCompl) _ a
        have h2 : ψ (algebraMap R₂ _ (e a)) = algebraMap R₁ _ (e.symm (e a)) :=
          IsLocalization.lift_eq (M := q.primeCompl) _ (e a)
        rw [h1, h2, e.symm_apply_apply])
      (by
        apply IsLocalization.ringHom_ext q.primeCompl
        apply RingHom.ext; intro b
        change φ (ψ (algebraMap R₂ _ b)) = algebraMap R₂ _ b
        have h1 : ψ (algebraMap R₂ _ b) = algebraMap R₁ _ (e.symm b) :=
          IsLocalization.lift_eq (M := q.primeCompl) _ b
        have h2 : φ (algebraMap R₁ _ (e.symm b)) = algebraMap R₂ _ (e (e.symm b)) :=
          IsLocalization.lift_eq (M := p.primeCompl) _ (e.symm b)
        rw [h1, h2, e.apply_symm_apply])
  -- Semilinear equiv `LocalizedModule.AtPrime p M₁ ≃ₛₗ[eLoc] LocalizedModule.AtPrime q M₂`
  let fwd : LocalizedModule.AtPrime p M₁ → LocalizedModule.AtPrime q M₂ := fun x =>
    LocalizedModule.liftOn x (fun ms => LocalizedModule.mk (fM ms.1) (⟨e ms.2.1, ms.2.2⟩ : q.primeCompl)) (by
      rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ ⟨u, hu⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨⟨e u.1, u.2⟩, ?_⟩
      have hu' := congr_arg fM hu
      simpa only [Submonoid.smul_def, map_smulₛₗ] using hu')
  let bwd : LocalizedModule.AtPrime q M₂ → LocalizedModule.AtPrime p M₁ := fun y =>
    LocalizedModule.liftOn y (fun mt => LocalizedModule.mk (fM.symm mt.1) (⟨e.symm mt.2.1, by
      change e (e.symm mt.2.1) ∉ q; rw [e.apply_symm_apply]; exact mt.2.2⟩ : p.primeCompl)) (by
      rintro ⟨m₁, t₁⟩ ⟨m₂, t₂⟩ ⟨u, hu⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨⟨e.symm u.1, by change e (e.symm u.1) ∉ q; rw [e.apply_symm_apply]; exact u.2⟩, ?_⟩
      have hu' := congr_arg fM.symm hu
      simpa only [Submonoid.smul_def, map_smulₛₗ] using hu')
  let fLoc : LocalizedModule.AtPrime p M₁ ≃ₛₗ[eLoc.toRingHom] LocalizedModule.AtPrime q M₂ :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by
        refine LocalizedModule.induction_on (fun m s => ?_) x
        simp only [fwd, bwd, LocalizedModule.liftOn_mk, fM.symm_apply_apply]
        congr 1; exact Subtype.ext (e.symm_apply_apply s.1)
      right_inv := fun y => by
        refine LocalizedModule.induction_on (fun m t => ?_) y
        simp only [fwd, bwd, LocalizedModule.liftOn_mk, fM.apply_symm_apply]
        congr 1; exact Subtype.ext (e.apply_symm_apply t.1)
      map_add' := fun x₁ x₂ => by
        refine LocalizedModule.induction_on (fun m₁ s₁ => ?_) x₁
        refine LocalizedModule.induction_on (fun m₂ s₂ => ?_) x₂
        simp only [fwd, LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk,
          map_add, Submonoid.smul_def, map_smulₛₗ fM]
        congr 1
        exact Subtype.ext (map_mul e s₁.1 s₂.1)
      map_smul' := fun r x => by
        obtain ⟨a, s, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl r
        refine LocalizedModule.induction_on (fun m t => ?_) x
        have heLoc : eLoc (IsLocalization.mk' (Localization.AtPrime p) a s) =
            IsLocalization.mk' (Localization.AtPrime q) (e a) (⟨e s.1, s.2⟩ : q.primeCompl) := by
          symm
          apply (IsLocalization.mk'_eq_iff_eq_mul (S := Localization.AtPrime q)).mpr
          change algebraMap R₂ _ (e a) = φ (IsLocalization.mk' _ a s) * algebraMap R₂ _ (e s.1)
          have h1 : φ (algebraMap R₁ _ s.1) = algebraMap R₂ _ (e s.1) :=
            IsLocalization.lift_eq (M := p.primeCompl) _ s.1
          have h2 : φ (algebraMap R₁ _ a) = algebraMap R₂ _ (e a) :=
            IsLocalization.lift_eq (M := p.primeCompl) _ a
          rw [← h1, ← map_mul, mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
              IsLocalization.mk'_mul_cancel_left, h2]
        change fwd (IsLocalization.mk' (Localization.AtPrime p) a s • LocalizedModule.mk m t) =
          eLoc (IsLocalization.mk' (Localization.AtPrime p) a s) • fwd (LocalizedModule.mk m t)
        rw [heLoc]
        simp only [fwd, LocalizedModule.mk'_smul_mk, LocalizedModule.liftOn_mk, map_smulₛₗ fM]
        congr 1
        exact Subtype.ext (map_mul e s.1 t.1) }
  exact moduleCat_isCohenMacaulay_of_ringEquiv eLoc fLoc hCMp

private lemma poly_localization_atPrime {R : Type} [CommRing R]
    (P : Ideal (Polynomial R)) [hP : P.IsPrime] :
    let p : Ideal R := P.comap Polynomial.C
    haveI : p.IsPrime := Ideal.IsPrime.comap Polynomial.C
    let A := Localization.AtPrime p
    let ιX : Polynomial R →+* Polynomial A := Polynomial.mapRingHom (algebraMap R A)
    let Q : Ideal (Polynomial A) := P.map ιX
    ∃ (_ : Q.IsPrime),
      Q.comap Polynomial.C = maximalIdeal A ∧
      ∃ (eRing : Localization.AtPrime Q ≃+* Localization.AtPrime P),
        ∀ g : Polynomial R, eRing (algebraMap (Polynomial A) (Localization.AtPrime Q) (ιX g)) =
          algebraMap (Polynomial R) (Localization.AtPrime P) g := by
  intro p A ιX Q
  haveI hp : p.IsPrime := Ideal.IsPrime.comap Polynomial.C
  let S : Submonoid (Polynomial R) := p.primeCompl.map Polynomial.C
  have hS_disj : Disjoint (S : Set (Polynomial R)) (P : Set (Polynomial R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hsP
    exact hs hsP
  letI : Algebra (Polynomial R) (Polynomial A) := ιX.toAlgebra
  have hPolyA_loc : IsLocalization S (Polynomial A) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, s, hs, rfl⟩
      change IsUnit (ιX (Polynomial.C s))
      simp only [ιX, Polynomial.coe_mapRingHom, Polynomial.map_C]
      exact (IsLocalization.map_units A ⟨s, hs⟩).map Polynomial.C
    · intro g
      have hdenom : ∀ i ∈ g.support, ∃ (a : R) (s : p.primeCompl),
          g.coeff i = IsLocalization.mk' A a s := fun i _ => by
        obtain ⟨a, s, h⟩ := IsLocalization.mk'_surjective p.primeCompl (g.coeff i)
        exact ⟨a, s, h.symm⟩
      choose a_fun s_fun hs_eq using hdenom
      let sProd : p.primeCompl := ∏ i ∈ g.support.attach, s_fun i.1 i.2
      have hmul_in : ∃ h : Polynomial R, ιX h = Polynomial.C (algebraMap R A sProd.1) * g := by
        have hcoeff : ∀ i : ℕ, ∃ c : R, algebraMap R A c = algebraMap R A sProd.1 * g.coeff i := by
          intro i
          by_cases hi : i ∈ g.support
          · let sRem : p.primeCompl := ∏ j ∈ g.support.attach.erase ⟨i, hi⟩, s_fun j.1 j.2
            have hsProd_eq : sProd = s_fun i hi * sRem := by
              dsimp only [sProd, sRem]
              exact (Finset.mul_prod_erase _ _ (Finset.mem_attach _ ⟨i, hi⟩)).symm
            refine ⟨sRem.1 * a_fun i hi, ?_⟩
            rw [hs_eq i hi, hsProd_eq, Submonoid.coe_mul, map_mul, map_mul, mul_comm (algebraMap R A (s_fun i hi).1),
                mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
          · rw [Polynomial.not_mem_support_iff.mp hi, mul_zero]
            exact ⟨0, map_zero _⟩
        choose c_fun hc_fun using hcoeff
        let h : Polynomial R := ∑ i ∈ g.support, Polynomial.C (c_fun i) * Polynomial.X ^ i
        refine ⟨h, ?_⟩
        ext i
        simp only [h, ιX, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.finset_sum_coeff,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul]
        rw [map_sum]
        by_cases hi : i ∈ g.support
        · rw [Finset.sum_eq_single i]
          · simp [hc_fun i]
          · intro j _ hji; simp [hji.symm]
          · intro hn; exact absurd hi hn
        · rw [Polynomial.not_mem_support_iff.mp hi, mul_zero]
          apply Finset.sum_eq_zero; intro j hj
          have hji : i ≠ j := fun hEq => hi (hEq ▸ hj)
          simp [hji]
      obtain ⟨h, hh⟩ := hmul_in
      refine ⟨⟨h, ⟨Polynomial.C sProd.1, ⟨sProd.1, sProd.2, rfl⟩⟩⟩, ?_⟩
      change g * ιX (Polynomial.C sProd.1) = ιX h
      have hC : ιX (Polynomial.C sProd.1) = Polynomial.C (algebraMap R A sProd.1) := by
        simp [ιX, Polynomial.coe_mapRingHom]
      rw [hC, hh, mul_comm]
    · intro f₁ f₂ hf
      have hcoeff : ∀ i : ℕ, ∃ u : p.primeCompl, u.1 * f₁.coeff i = u.1 * f₂.coeff i := by
        intro i
        have hi : algebraMap R A (f₁.coeff i) = algebraMap R A (f₂.coeff i) := by
          have := congr_arg (fun g : Polynomial A => g.coeff i) hf
          simpa [ιX, Polynomial.coe_mapRingHom, Polynomial.coeff_map] using this
        exact (IsLocalization.eq_iff_exists p.primeCompl A).mp hi
      choose u_fun hu_eq using hcoeff
      let supp : Finset ℕ := f₁.support ∪ f₂.support
      let uProd : p.primeCompl := ∏ i ∈ supp, u_fun i
      refine ⟨⟨Polynomial.C uProd.1, ⟨uProd.1, uProd.2, rfl⟩⟩, ?_⟩
      ext i
      simp only [Polynomial.coeff_C_mul]
      by_cases hi : i ∈ supp
      · let uRem : p.primeCompl := ∏ j ∈ supp.erase i, u_fun j
        have huProd_eq : uProd = u_fun i * uRem := (Finset.mul_prod_erase _ _ hi).symm
        rw [huProd_eq, Submonoid.coe_mul, mul_comm (u_fun i).1, mul_assoc, mul_assoc, hu_eq i]
      · have h1 : f₁.coeff i = 0 := Polynomial.not_mem_support_iff.mp (fun h => hi (Finset.mem_union_left _ h))
        have h2 : f₂.coeff i = 0 := Polynomial.not_mem_support_iff.mp (fun h => hi (Finset.mem_union_right _ h))
        rw [h1, h2]
  haveI hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S (Polynomial A) P hP hS_disj
  have hQ_comap : Q.comap ιX = P := IsLocalization.comap_map_of_isPrime_disjoint S (Polynomial A) P hP hS_disj
  have hQ_over : Q.comap Polynomial.C = maximalIdeal A := by
    ext x
    obtain ⟨a, s, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    rw [Ideal.mem_comap, ← Localization.AtPrime.map_eq_maximalIdeal]
    constructor
    · intro hx
      have hmul : Polynomial.C (algebraMap R A a) ∈ Q := by
        have h1 : Polynomial.C (IsLocalization.mk' A a s) * Polynomial.C (algebraMap R A s.1) =
            Polynomial.C (algebraMap R A a) := by
          rw [← map_mul, mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
        rw [← h1]
        exact Ideal.mul_mem_right _ Q hx
      have haP : Polynomial.C a ∈ P := by
        rw [← hQ_comap]
        change ιX (Polynomial.C a) ∈ Q
        simpa only [ιX, Polynomial.coe_mapRingHom, Polynomial.map_C] using hmul
      have hap : a ∈ p := haP
      obtain ⟨us, hus⟩ := IsLocalization.map_units A s
      have h1 : IsLocalization.mk' A a s = algebraMap R A a * ↑(us⁻¹) := by
        apply (IsLocalization.mk'_eq_iff_eq_mul (S := A)).mpr
        rw [mul_assoc, ← hus, Units.inv_mul, mul_one]
      rw [h1]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hap)
    · intro hx
      obtain ⟨⟨⟨b, hb⟩, t⟩, ht⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl A).mp hx
      have hba : Polynomial.C (algebraMap R A b) ∈ Q := by
        have hbP : Polynomial.C b ∈ P := hb
        have hmem : ιX (Polynomial.C b) ∈ Q := Ideal.mem_map_of_mem ιX hbP
        simpa only [ιX, Polynomial.coe_mapRingHom, Polynomial.map_C] using hmem
      have hEq : Polynomial.C (algebraMap R A t.1) * Polynomial.C (IsLocalization.mk' A a s) =
          Polynomial.C (algebraMap R A b) := by
        rw [← map_mul, mul_comm, ht]
      have htu : IsUnit (Polynomial.C (algebraMap R A t.1)) :=
        (IsLocalization.map_units A t).map Polynomial.C
      obtain ⟨u, hu⟩ := htu
      have : Polynomial.C (IsLocalization.mk' A a s) = ↑(u⁻¹) * Polynomial.C (algebraMap R A b) := by
        rw [← hEq, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
      rw [this]
      exact Ideal.mul_mem_left Q _ hba
  let B := Localization.AtPrime Q
  let RP := Localization.AtPrime P
  let toB : Polynomial R →+* B := (algebraMap (Polynomial A) B).comp ιX
  have htoB_units : ∀ s : P.primeCompl, IsUnit (toB s.1) := fun ⟨s, hs⟩ => by
    have hsQ : ιX s ∉ Q := fun h => hs (hQ_comap ▸ h)
    exact IsLocalization.map_units B (⟨ιX s, hsQ⟩ : Q.primeCompl)
  let φP : RP →+* B := IsLocalization.lift (M := P.primeCompl) (g := toB) htoB_units
  let ιRP : Polynomial A →+* RP :=
    IsLocalization.lift (M := S) (S := Polynomial A) (g := algebraMap (Polynomial R) RP)
      (fun ⟨_, s, hs, rfl⟩ => IsLocalization.map_units RP (⟨Polynomial.C s, hs⟩ : P.primeCompl))
  have hιRP_units : ∀ t : Q.primeCompl, IsUnit (ιRP t.1) := fun ⟨t, ht⟩ => by
    obtain ⟨⟨h, ⟨_, s, hs, rfl⟩⟩, hh⟩ := IsLocalization.surj (M := S) (S := Polynomial A) t
    have hEq : ιRP t * algebraMap (Polynomial R) RP (Polynomial.C s) = algebraMap (Polynomial R) RP h := by
      have h1 := congr_arg ιRP hh
      rw [map_mul] at h1
      have h2 : ∀ g : Polynomial R, ιRP (ιX g) = algebraMap (Polynomial R) RP g :=
        fun g => IsLocalization.lift_eq (M := S) (S := Polynomial A) _ g
      change ιRP t * ιRP (ιX (Polynomial.C s)) = ιRP (ιX h) at h1
      rw [h2, h2] at h1
      exact h1
    have hh_not_P : h ∉ P := by
      intro hhP
      have ht_in : t * ιX (Polynomial.C s) ∈ Q := hh ▸ Ideal.mem_map_of_mem ιX hhP
      have hs_not_Q : ιX (Polynomial.C s) ∉ Q := fun hQ' =>
        hs (show Polynomial.C s ∈ P from hQ_comap ▸ hQ')
      exact ht ((hQ.mem_or_mem ht_in).resolve_right hs_not_Q)
    have hhu : IsUnit (algebraMap (Polynomial R) RP h) :=
      IsLocalization.map_units RP (⟨h, hh_not_P⟩ : P.primeCompl)
    have hsu : IsUnit (algebraMap (Polynomial R) RP (Polynomial.C s)) :=
      IsLocalization.map_units RP (⟨Polynomial.C s, hs⟩ : P.primeCompl)
    obtain ⟨us, hus⟩ := hsu
    have : ιRP t = algebraMap (Polynomial R) RP h * ↑(us⁻¹) := by
      rw [← hEq, mul_assoc, ← hus, Units.mul_inv, mul_one]
    rw [this]
    exact hhu.mul us⁻¹.isUnit
  let ψB : B →+* RP := IsLocalization.lift (M := Q.primeCompl) (g := ιRP) hιRP_units
  have hψB_eq : ∀ g : Polynomial A, ψB (algebraMap (Polynomial A) B g) = ιRP g :=
    fun g => IsLocalization.lift_eq (M := Q.primeCompl) _ g
  have hιRP_eq : ∀ g : Polynomial R, ιRP (ιX g) = algebraMap (Polynomial R) RP g :=
    fun g => IsLocalization.lift_eq (M := S) (S := Polynomial A) _ g
  have hφP_eq : ∀ g : Polynomial R, φP (algebraMap (Polynomial R) RP g) = algebraMap (Polynomial A) B (ιX g) :=
    fun g => IsLocalization.lift_eq (M := P.primeCompl) _ g
  let eRing : B ≃+* RP :=
    RingEquiv.ofHomInv ψB φP
      (by
        apply IsLocalization.ringHom_ext Q.primeCompl
        apply IsLocalization.ringHom_ext (M := S) (S := Polynomial A)
        apply RingHom.ext; intro g
        change φP (ψB (algebraMap (Polynomial A) B (ιX g))) = algebraMap (Polynomial A) B (ιX g)
        rw [hψB_eq, hιRP_eq, hφP_eq])
      (by
        apply IsLocalization.ringHom_ext P.primeCompl
        apply RingHom.ext; intro g
        change ψB (φP (algebraMap (Polynomial R) RP g)) = algebraMap (Polynomial R) RP g
        rw [hφP_eq, hψB_eq, hιRP_eq])
  exact ⟨hQ, hQ_over, eRing, fun g => by
    change ψB (algebraMap (Polynomial A) B (ιX g)) = algebraMap (Polynomial R) RP g
    rw [hψB_eq, hιRP_eq]⟩

private lemma moduleCat_isCohenMacaulay_poly_loc {A : Type} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (M : Type) [AddCommGroup M] [Module A M]
    (hCM : ModuleCatIsCM (ModuleCat.of A M))
    (Q : Ideal (Polynomial A)) [hQ : Q.IsPrime]
    (hQ_over : Q.comap Polynomial.C = maximalIdeal A) :
    ModuleCatIsCM (ModuleCat.of (Localization.AtPrime Q) ((Localization.AtPrime Q) ⊗[A] M)) := by
  refine ⟨?_⟩
  by_cases hsub : Subsingleton M
  · left; haveI := hsub; exact inferInstance
  · right
    haveI : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
    have heq : supportDim A M = IsLocalRing.depth (ModuleCat.of A M) :=
      hCM.depth_eq_dim.resolve_left hsub
    by_cases hQmC : Q = (maximalIdeal A).map Polynomial.C
    · rw [(supportDim_poly_loc M Q hQ_over).1 hQmC, (depth_poly_loc M Q hQ_over).1 hQmC, heq]
    · rw [(supportDim_poly_loc M Q hQ_over).2 hQmC, (depth_poly_loc M Q hQ_over).2 hQmC, heq,
          WithBot.coe_add, WithBot.coe_one]

private noncomputable def tensorSemilinearEquivOfAlgEquiv {R S₁ S₂ : Type} [CommRing R]
    [CommRing S₁] [CommRing S₂] [Algebra R S₁] [Algebra R S₂]
    (eAlg : S₁ ≃ₐ[R] S₂) (M : Type) [AddCommGroup M] [Module R M] :
    (S₁ ⊗[R] M) ≃ₛₗ[eAlg.toRingEquiv.toRingHom] (S₂ ⊗[R] M) :=
  let eCongr : (S₁ ⊗[R] M) ≃ₗ[R] (S₂ ⊗[R] M) :=
    TensorProduct.congr eAlg.toLinearEquiv (LinearEquiv.refl R M)
  { __ := eCongr.toAddEquiv
    map_smul' := fun s t => by
      induction t with
      | zero => simp
      | add x y hx hy =>
        change eCongr (s • (x + y)) = eAlg s • eCongr (x + y)
        rw [smul_add, map_add, map_add, smul_add]
        exact congr_arg₂ (· + ·) hx hy
      | tmul s' m =>
        change eCongr ((s * s') ⊗ₜ[R] m) = eAlg s • eCongr (s' ⊗ₜ[R] m)
        simp only [eCongr, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          AlgEquiv.toLinearEquiv_apply]
        rw [map_mul, smul_tmul', smul_eq_mul] }

private lemma isCohenMacaulay_of_algEquiv_tensor {R S₁ S₂ : Type} [CommRing R]
    [CommRing S₁] [CommRing S₂] [Algebra R S₁] [Algebra R S₂]
    (eAlg : S₁ ≃ₐ[R] S₂) (M : Type) [AddCommGroup M] [Module R M]
    (hCM : ModuleIsCM S₁ (S₁ ⊗[R] M)) :
    ModuleIsCM S₂ (S₂ ⊗[R] M) :=
  @isCohenMacaulay_of_ringEquiv S₁ S₂ _ _ eAlg.toRingEquiv (S₁ ⊗[R] M) (S₂ ⊗[R] M) _ _ _ _
    (tensorSemilinearEquivOfAlgEquiv eAlg M) hCM

private lemma isCohenMacaulay_of_linearEquiv {R : Type} [CommRing R]
    {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (hCM : ModuleIsCM R M₁) :
    ModuleIsCM R M₂ :=
  @isCohenMacaulay_of_ringEquiv R R _ _ (RingEquiv.refl R) M₁ M₂ _ _ _ _
    { __ := e.toAddEquiv
      map_smul' := fun r x => by
        change e (r • x) = r • e x
        exact map_smul e r x } hCM

private noncomputable def semilinearCancelEquiv {R A B RP M Mp L : Type}
    [CommRing R] [CommRing A] [CommRing B] [CommRing RP]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Algebra R RP]
    [AddCommGroup M] [Module R M]
    [AddCommGroup Mp] [Module A Mp]
    [AddCommGroup L] [Module RP L]
    (eAlg : B ≃ₐ[R] RP)
    (eMp : Mp ≃ₗ[A] A ⊗[R] M)
    (eL : RP ⊗[R] M ≃ₗ[RP] L) :
    (B ⊗[A] Mp) ≃ₛₗ[eAlg.toRingEquiv.toRingHom] L :=
  let e1 : B ⊗[A] Mp ≃ₗ[B] B ⊗[R] M :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) eMp).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M)
  let e2 : B ⊗[R] M ≃ₛₗ[eAlg.toRingEquiv.toRingHom] RP ⊗[R] M :=
    tensorSemilinearEquivOfAlgEquiv eAlg M
  { __ := e1.toAddEquiv.trans (e2.toAddEquiv.trans eL.toAddEquiv)
    map_smul' := fun b x => by
      change eL (e2 (e1 (b • x))) = eAlg.toRingEquiv.toRingHom b • eL (e2 (e1 x))
      rw [map_smul e1, map_smulₛₗ e2, map_smul eL] }

private lemma isCohenMacaulay_polynomial_of_isCohenMacaulay
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (M : Type) [AddCommGroup M] [Module R M] [hCM : ModuleIsCM R M] :
    ModuleIsCM (Polynomial R) ((Polynomial R) ⊗[R] M) := by
  refine ⟨fun P hP => ?_⟩
  let p : Ideal R := P.comap Polynomial.C
  haveI hp : p.IsPrime := Ideal.IsPrime.comap Polynomial.C
  let A := Localization.AtPrime p
  haveI : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing p.primeCompl A (inferInstanceAs (IsNoetherianRing R))
  let Mp := LocalizedModule.AtPrime p M
  have hCMp : ModuleCatIsCM (ModuleCat.of A Mp) := hCM.depth_eq_dim p hp
  let ιX : Polynomial R →+* Polynomial A := Polynomial.mapRingHom (algebraMap R A)
  let Q : Ideal (Polynomial A) := P.map ιX
  obtain ⟨hQ, hQ_over, eRing0, heRing_ιX⟩ := poly_localization_atPrime P
  haveI hQ' : Q.IsPrime := hQ
  let B := Localization.AtPrime Q
  let RP := Localization.AtPrime P
  let eRing : B ≃+* RP := eRing0
  have hCM_B' := moduleCat_isCohenMacaulay_poly_loc (A := A) Mp hCMp Q hQ_over
  have heRing_R : ∀ r : R, eRing (algebraMap R B r) = algebraMap R RP r := fun r => by
    have h1 : algebraMap R B r = algebraMap (Polynomial A) B (ιX (Polynomial.C r)) := by
      rw [IsScalarTower.algebraMap_apply R A B, IsScalarTower.algebraMap_apply A (Polynomial A) B]
      congr 1
      change Polynomial.C (algebraMap R A r) = ιX (Polynomial.C r)
      simp [ιX, Polynomial.coe_mapRingHom]
    rw [h1, heRing_ιX (Polynomial.C r)]
    rfl
  let eAlg : B ≃ₐ[R] RP := AlgEquiv.ofRingEquiv (f := eRing) heRing_R
  let eL : RP ⊗[R] M ≃ₗ[RP] LocalizedModule.AtPrime P ((Polynomial R) ⊗[R] M) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial R) RP RP M).symm.trans
      (LocalizedModule.equivTensorProduct P.primeCompl ((Polynomial R) ⊗[R] M)).symm
  let eMp : Mp ≃ₗ[A] A ⊗[R] M := LocalizedModule.equivTensorProduct p.primeCompl M
  let fAll := semilinearCancelEquiv (R := R) (A := A) (B := B) (RP := RP) (M := M) (Mp := Mp)
    (L := LocalizedModule.AtPrime P ((Polynomial R) ⊗[R] M)) eAlg eMp eL
  exact moduleCat_isCohenMacaulay_of_ringEquiv eAlg.toRingEquiv fAll hCM_B'

/-! ### Part 6: Cohen-Macaulay Ring Bridge, Localization Transfers, and Homogenization -/

private lemma supportDim_self (A : Type) [CommRing A] :
    supportDim A A = ringKrullDim A := by
  have hmem : ∀ p : PrimeSpectrum A, p ∈ Module.support A A := fun p => by
    rw [Module.mem_support_iff']
    refine ⟨(1 : A), fun r hr h0 => ?_⟩
    rw [smul_eq_mul, mul_one] at h0
    subst h0
    exact hr p.asIdeal.zero_mem
  let iso : Module.support A A ≃o PrimeSpectrum A :=
    { toFun := Subtype.val
      invFun := fun p => ⟨p, hmem p⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact Order.krullDim_eq_of_orderIso iso

private lemma isCohenMacaulayLocalRing_iff_moduleCatIsCM (A : Type) [CommRing A] [IsLocalRing A] :
    IsCohenMacaulayLocalRing A ↔ ModuleCatIsCM (ModuleCat.of A A) := by
  constructor
  · intro h
    refine ⟨Or.inr ?_⟩
    rw [supportDim_self, h.depth_eq_dim]
  · intro h
    refine ⟨?_⟩
    have hnot : ¬ Subsingleton A := not_subsingleton A
    have heq := h.depth_eq_dim.resolve_left hnot
    rwa [supportDim_self] at heq

private lemma isCohenMacaulayLocalRing_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) (hA : IsCohenMacaulayLocalRing A) :
    IsCohenMacaulayLocalRing B := by
  rw [isCohenMacaulayLocalRing_iff_moduleCatIsCM] at hA ⊢
  let fM : A ≃ₛₗ[e.toRingHom] B :=
    { __ := e.toAddEquiv
      map_smul' := fun r x => by
        change e (r * x) = e r * e x
        exact map_mul e r x }
  exact moduleCat_isCohenMacaulay_of_ringEquiv e fM hA

private lemma isCohenMacaulayRing_iff_moduleIsCM (R : Type) [CommRing R] :
    IsCohenMacaulayRing R ↔ ModuleIsCM R R := by
  constructor
  · intro hR
    refine ⟨fun p hp => ?_⟩
    let A := Localization.AtPrime p
    have hA : ModuleCatIsCM (ModuleCat.of A A) :=
      (isCohenMacaulayLocalRing_iff_moduleCatIsCM A).mp (hR.CM_localize p hp)
    let eLin : A ≃ₗ[A] LocalizedModule.AtPrime p R :=
      (TensorProduct.AlgebraTensorModule.rid R A A).symm.trans
        (LocalizedModule.equivTensorProduct p.primeCompl R).symm
    let fM : A ≃ₛₗ[(RingEquiv.refl A).toRingHom] LocalizedModule.AtPrime p R :=
      { __ := eLin.toAddEquiv
        map_smul' := fun a x => map_smul eLin a x }
    exact moduleCat_isCohenMacaulay_of_ringEquiv (RingEquiv.refl A) fM hA
  · intro hM
    refine ⟨fun p hp => ?_⟩
    let A := Localization.AtPrime p
    have hMp : ModuleCatIsCM (ModuleCat.of A (LocalizedModule.AtPrime p R)) := hM.depth_eq_dim p hp
    let eLin : LocalizedModule.AtPrime p R ≃ₗ[A] A :=
      (LocalizedModule.equivTensorProduct p.primeCompl R).trans
        (TensorProduct.AlgebraTensorModule.rid R A A)
    let fM : LocalizedModule.AtPrime p R ≃ₛₗ[(RingEquiv.refl A).toRingHom] A :=
      { __ := eLin.toAddEquiv
        map_smul' := fun a x => map_smul eLin a x }
    exact (isCohenMacaulayLocalRing_iff_moduleCatIsCM A).mpr
      (moduleCat_isCohenMacaulay_of_ringEquiv (RingEquiv.refl A) fM hMp)

private lemma isCohenMacaulayRing_polynomial (R : Type) [CommRing R] [IsNoetherianRing R]
    (hR : IsCohenMacaulayRing R) : IsCohenMacaulayRing (Polynomial R) := by
  haveI : ModuleIsCM R R := (isCohenMacaulayRing_iff_moduleIsCM R).mp hR
  have hPoly : ModuleIsCM (Polynomial R) ((Polynomial R) ⊗[R] R) :=
    isCohenMacaulay_polynomial_of_isCohenMacaulay R R
  let eRid : (Polynomial R) ⊗[R] R ≃ₗ[Polynomial R] Polynomial R :=
    TensorProduct.AlgebraTensorModule.rid R (Polynomial R) (Polynomial R)
  exact (isCohenMacaulayRing_iff_moduleIsCM (Polynomial R)).mpr
    (isCohenMacaulay_of_linearEquiv eRid hPoly)

private lemma isCohenMacaulayLocalRing_of_poly_map_C {A : Type} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A]
    (hB : IsCohenMacaulayLocalRing
      (Localization.AtPrime ((maximalIdeal A).map Polynomial.C)
        (hp := map_C_isPrime (maximalIdeal A)))) :
    IsCohenMacaulayLocalRing A := by
  let Q : Ideal (Polynomial A) := (maximalIdeal A).map Polynomial.C
  haveI hQ : Q.IsPrime := map_C_isPrime (maximalIdeal A)
  have hQ_over : Q.comap Polynomial.C = maximalIdeal A := comap_map_C_eq (maximalIdeal A)
  let B := Localization.AtPrime Q
  have hCM_B : ModuleCatIsCM (ModuleCat.of B B) :=
    (isCohenMacaulayLocalRing_iff_moduleCatIsCM B).mp hB
  let eRid : B ≃ₗ[B] B ⊗[A] A := (TensorProduct.AlgebraTensorModule.rid A B B).symm
  let fM : B ≃ₛₗ[(RingEquiv.refl B).toRingHom] (B ⊗[A] A) :=
    { __ := eRid.toAddEquiv
      map_smul' := fun b x => map_smul eRid b x }
  have hCM_BA : ModuleCatIsCM (ModuleCat.of B (B ⊗[A] A)) :=
    moduleCat_isCohenMacaulay_of_ringEquiv (RingEquiv.refl B) fM hCM_B
  have hnot : ¬ Subsingleton (B ⊗[A] A) := fun hsub =>
    not_subsingleton B eRid.injective.subsingleton
  have heq_B : supportDim B (B ⊗[A] A) = IsLocalRing.depth (ModuleCat.of B (B ⊗[A] A)) :=
    hCM_BA.depth_eq_dim.resolve_left hnot
  have hdim : supportDim B (B ⊗[A] A) = supportDim A A :=
    (supportDim_poly_loc (A := A) A Q hQ_over).1 rfl
  have hdep : IsLocalRing.depth (ModuleCat.of B (B ⊗[A] A)) = IsLocalRing.depth (ModuleCat.of A A) :=
    (depth_poly_loc (A := A) A Q hQ_over).1 rfl
  rw [isCohenMacaulayLocalRing_iff_moduleCatIsCM]
  refine ⟨Or.inr ?_⟩
  rw [← hdim, ← hdep, heq_B]

private lemma localization_atPrime_trans {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S]
    (I : Ideal R) [hI : I.IsPrime] (hdisj : Disjoint (M : Set R) (I : Set R)) :
    let J : Ideal S := I.map (algebraMap R S)
    ∃ (_ : J.IsPrime), Nonempty (Localization.AtPrime J ≃+* Localization.AtPrime I) := by
  intro J
  haveI hJ : J.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S I hI hdisj
  have hJ_comap : J.comap (algebraMap R S) = I :=
    IsLocalization.comap_map_of_isPrime_disjoint M S I hI hdisj
  let B := Localization.AtPrime J
  let RI := Localization.AtPrime I
  let toB : R →+* B := (algebraMap S B).comp (algebraMap R S)
  have htoB_units : ∀ s : I.primeCompl, IsUnit (toB s.1) := fun ⟨s, hs⟩ => by
    have hsJ : algebraMap R S s ∉ J := fun h => hs (hJ_comap ▸ h)
    exact IsLocalization.map_units B (⟨algebraMap R S s, hsJ⟩ : J.primeCompl)
  let φI : RI →+* B := IsLocalization.lift (M := I.primeCompl) (g := toB) htoB_units
  let ιRI : S →+* RI :=
    IsLocalization.lift (M := M) (S := S) (g := algebraMap R RI)
      (fun ⟨m, hm⟩ => IsLocalization.map_units RI (⟨m, Set.disjoint_left.mp hdisj hm⟩ : I.primeCompl))
  have hιRI_units : ∀ t : J.primeCompl, IsUnit (ιRI t.1) := fun ⟨t, ht⟩ => by
    obtain ⟨⟨a, m⟩, ha⟩ := IsLocalization.surj (M := M) (S := S) t
    have hEq : ιRI t * algebraMap R RI m.1 = algebraMap R RI a := by
      have h1 := congr_arg ιRI ha
      rw [map_mul] at h1
      have h2 : ∀ r : R, ιRI (algebraMap R S r) = algebraMap R RI r :=
        fun r => IsLocalization.lift_eq (M := M) (S := S) _ r
      change ιRI t * ιRI (algebraMap R S m.1) = ιRI (algebraMap R S a) at h1
      rw [h2, h2] at h1
      exact h1
    have ha_not_I : a ∉ I := by
      intro haI
      have ht_in : t * algebraMap R S m.1 ∈ J := ha ▸ Ideal.mem_map_of_mem _ haI
      have hm_not_J : algebraMap R S m.1 ∉ J := fun hJ' =>
        Set.disjoint_left.mp hdisj m.2 (show m.1 ∈ I from hJ_comap ▸ hJ')
      exact ht ((hJ.mem_or_mem ht_in).resolve_right hm_not_J)
    have hau : IsUnit (algebraMap R RI a) :=
      IsLocalization.map_units RI (⟨a, ha_not_I⟩ : I.primeCompl)
    have hmu : IsUnit (algebraMap R RI m.1) :=
      IsLocalization.map_units RI (⟨m.1, Set.disjoint_left.mp hdisj m.2⟩ : I.primeCompl)
    obtain ⟨um, hum⟩ := hmu
    have : ιRI t = algebraMap R RI a * ↑(um⁻¹) := by
      rw [← hEq, mul_assoc, ← hum, Units.mul_inv, mul_one]
    rw [this]
    exact hau.mul um⁻¹.isUnit
  let ψB : B →+* RI := IsLocalization.lift (M := J.primeCompl) (g := ιRI) hιRI_units
  have hψB_eq : ∀ s : S, ψB (algebraMap S B s) = ιRI s :=
    fun s => IsLocalization.lift_eq (M := J.primeCompl) _ s
  have hιRI_eq : ∀ r : R, ιRI (algebraMap R S r) = algebraMap R RI r :=
    fun r => IsLocalization.lift_eq (M := M) (S := S) _ r
  have hφI_eq : ∀ r : R, φI (algebraMap R RI r) = algebraMap S B (algebraMap R S r) :=
    fun r => IsLocalization.lift_eq (M := I.primeCompl) _ r
  refine ⟨hJ, ⟨RingEquiv.ofHomInv ψB φI ?_ ?_⟩⟩
  · apply IsLocalization.ringHom_ext J.primeCompl
    apply IsLocalization.ringHom_ext (M := M) (S := S)
    apply RingHom.ext; intro r
    change φI (ψB (algebraMap S B (algebraMap R S r))) = algebraMap S B (algebraMap R S r)
    rw [hψB_eq, hιRI_eq, hφI_eq]
  · apply IsLocalization.ringHom_ext I.primeCompl
    apply RingHom.ext; intro r
    change ψB (φI (algebraMap R RI r)) = algebraMap R RI r
    rw [hφI_eq, hψB_eq, hιRI_eq]

private lemma localization_atPrime_of_ringEquiv {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) (q : Ideal R₂) [hq : q.IsPrime] :
    let p : Ideal R₁ := q.comap e.toRingHom
    haveI : p.IsPrime := Ideal.IsPrime.comap e.toRingHom
    Nonempty (Localization.AtPrime p ≃+* Localization.AtPrime q) := by
  intro p
  haveI hp : p.IsPrime := Ideal.IsPrime.comap e.toRingHom
  let φ : Localization.AtPrime p →+* Localization.AtPrime q :=
    IsLocalization.lift (M := p.primeCompl) (g := (algebraMap R₂ (Localization.AtPrime q)).comp e.toRingHom)
      (fun ⟨s, hs⟩ => IsLocalization.map_units (Localization.AtPrime q) (⟨e s, hs⟩ : q.primeCompl))
  let ψ : Localization.AtPrime q →+* Localization.AtPrime p :=
    IsLocalization.lift (M := q.primeCompl) (g := (algebraMap R₁ (Localization.AtPrime p)).comp e.symm.toRingHom)
      (fun ⟨t, ht⟩ => IsLocalization.map_units (Localization.AtPrime p) (⟨e.symm t, by
        change e (e.symm t) ∉ q; simpa using ht⟩ : p.primeCompl))
  refine ⟨RingEquiv.ofHomInv φ ψ ?_ ?_⟩
  · apply IsLocalization.ringHom_ext p.primeCompl
    apply RingHom.ext; intro a
    change ψ (φ (algebraMap R₁ _ a)) = algebraMap R₁ _ a
    have h1 : φ (algebraMap R₁ _ a) = algebraMap R₂ _ (e a) :=
      IsLocalization.lift_eq (M := p.primeCompl) _ a
    have h2 : ψ (algebraMap R₂ _ (e a)) = algebraMap R₁ _ (e.symm (e a)) :=
      IsLocalization.lift_eq (M := q.primeCompl) _ (e a)
    rw [h1, h2, e.symm_apply_apply]
  · apply IsLocalization.ringHom_ext q.primeCompl
    apply RingHom.ext; intro b
    change φ (ψ (algebraMap R₂ _ b)) = algebraMap R₂ _ b
    have h1 : ψ (algebraMap R₂ _ b) = algebraMap R₁ _ (e.symm b) :=
      IsLocalization.lift_eq (M := q.primeCompl) _ b
    have h2 : φ (algebraMap R₁ _ (e.symm b)) = algebraMap R₂ _ (e (e.symm b)) :=
      IsLocalization.lift_eq (M := p.primeCompl) _ (e.symm b)
    rw [h1, h2, e.apply_symm_apply]

private lemma isLocalization_polynomial_map_C {R : Type} [CommRing R]
    (p : Ideal R) [hp : p.IsPrime] :
    let A := Localization.AtPrime p
    let ιX : Polynomial R →+* Polynomial A := Polynomial.mapRingHom (algebraMap R A)
    letI : Algebra (Polynomial R) (Polynomial A) := ιX.toAlgebra
    IsLocalization (p.primeCompl.map Polynomial.C) (Polynomial A) := by
  intro A ιX
  letI : Algebra (Polynomial R) (Polynomial A) := ιX.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, s, hs, rfl⟩
    change IsUnit (ιX (Polynomial.C s))
    simp only [ιX, Polynomial.coe_mapRingHom, Polynomial.map_C]
    exact (IsLocalization.map_units A ⟨s, hs⟩).map Polynomial.C
  · intro g
    have hdenom : ∀ i ∈ g.support, ∃ (a : R) (s : p.primeCompl),
        g.coeff i = IsLocalization.mk' A a s := fun i _ => by
      obtain ⟨a, s, h⟩ := IsLocalization.mk'_surjective p.primeCompl (g.coeff i)
      exact ⟨a, s, h.symm⟩
    choose a_fun s_fun hs_eq using hdenom
    let sProd : p.primeCompl := ∏ i ∈ g.support.attach, s_fun i.1 i.2
    have hmul_in : ∃ h : Polynomial R, ιX h = Polynomial.C (algebraMap R A sProd.1) * g := by
      have hcoeff : ∀ i : ℕ, ∃ c : R, algebraMap R A c = algebraMap R A sProd.1 * g.coeff i := by
        intro i
        by_cases hi : i ∈ g.support
        · let sRem : p.primeCompl := ∏ j ∈ g.support.attach.erase ⟨i, hi⟩, s_fun j.1 j.2
          have hsProd_eq : sProd = s_fun i hi * sRem := by
            dsimp only [sProd, sRem]
            exact (Finset.mul_prod_erase _ _ (Finset.mem_attach _ ⟨i, hi⟩)).symm
          refine ⟨sRem.1 * a_fun i hi, ?_⟩
          rw [hs_eq i hi, hsProd_eq, Submonoid.coe_mul, map_mul, map_mul, mul_comm (algebraMap R A (s_fun i hi).1),
              mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
        · rw [Polynomial.not_mem_support_iff.mp hi, mul_zero]
          exact ⟨0, map_zero _⟩
      choose c_fun hc_fun using hcoeff
      let h : Polynomial R := ∑ i ∈ g.support, Polynomial.C (c_fun i) * Polynomial.X ^ i
      refine ⟨h, ?_⟩
      ext i
      simp only [h, ιX, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.finset_sum_coeff,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul]
      rw [map_sum]
      by_cases hi : i ∈ g.support
      · rw [Finset.sum_eq_single i]
        · simp [hc_fun i]
        · intro j _ hji; simp [hji.symm]
        · intro hn; exact absurd hi hn
      · rw [Polynomial.not_mem_support_iff.mp hi, mul_zero]
        apply Finset.sum_eq_zero; intro j hj
        have hji : i ≠ j := fun hEq => hi (hEq ▸ hj)
        simp [hji]
    obtain ⟨h, hh⟩ := hmul_in
    refine ⟨⟨h, ⟨Polynomial.C sProd.1, ⟨sProd.1, sProd.2, rfl⟩⟩⟩, ?_⟩
    change g * ιX (Polynomial.C sProd.1) = ιX h
    have hC : ιX (Polynomial.C sProd.1) = Polynomial.C (algebraMap R A sProd.1) := by
      simp [ιX, Polynomial.coe_mapRingHom]
    rw [hC, hh, mul_comm]
  · intro f₁ f₂ hf
    have hcoeff : ∀ i : ℕ, ∃ u : p.primeCompl, u.1 * f₁.coeff i = u.1 * f₂.coeff i := by
      intro i
      have hi : algebraMap R A (f₁.coeff i) = algebraMap R A (f₂.coeff i) := by
        have := congr_arg (fun g : Polynomial A => g.coeff i) hf
        simpa [ιX, Polynomial.coe_mapRingHom, Polynomial.coeff_map] using this
      exact (IsLocalization.eq_iff_exists p.primeCompl A).mp hi
    choose u_fun hu_eq using hcoeff
    let supp : Finset ℕ := f₁.support ∪ f₂.support
    let uProd : p.primeCompl := ∏ i ∈ supp, u_fun i
    refine ⟨⟨Polynomial.C uProd.1, ⟨uProd.1, uProd.2, rfl⟩⟩, ?_⟩
    ext i
    simp only [Polynomial.coeff_C_mul]
    by_cases hi : i ∈ supp
    · let uRem : p.primeCompl := ∏ j ∈ supp.erase i, u_fun j
      have huProd_eq : uProd = u_fun i * uRem := (Finset.mul_prod_erase _ _ hi).symm
      rw [huProd_eq, Submonoid.coe_mul, mul_comm (u_fun i).1, mul_assoc, mul_assoc, hu_eq i]
    · have h1 : f₁.coeff i = 0 := Polynomial.not_mem_support_iff.mp (fun h => hi (Finset.mem_union_left _ h))
      have h2 : f₂.coeff i = 0 := Polynomial.not_mem_support_iff.mp (fun h => hi (Finset.mem_union_right _ h))
      rw [h1, h2]

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma eval₂Hom_scale_homogeneous {k R S : Type} [Field k] [CommRing R] [CommRing S] {n : ℕ}
    (f : MvPolynomial (Fin n) k →+* R) (α : R →+* S) (t : S)
    {d : ℕ} (p : MvPolynomial (Fin n) k) (hp : p.IsHomogeneous d) :
    MvPolynomial.eval₂Hom (α.comp (f.comp MvPolynomial.C)) (fun i => α (f (MvPolynomial.X i)) * t) p =
      α (f p) * t ^ d := by
  let G : MvPolynomial (Fin n) k →+* S :=
    MvPolynomial.eval₂Hom (α.comp (f.comp MvPolynomial.C)) (fun i => α (f (MvPolynomial.X i)) * t)
  change G p = α (f p) * t ^ d
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = d := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hm (hp.coeff_eq_zero hne)
  have hmon : G (MvPolynomial.monomial m (p.coeff m)) =
      α (f (MvPolynomial.C (p.coeff m))) * ∏ i ∈ m.support, (α (f (MvPolynomial.X i)) * t) ^ (m i) := by
    simp only [G, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, Finsupp.prod]
  rw [hmon]
  have hprod : (∏ i ∈ m.support, (α (f (MvPolynomial.X i)) * t) ^ (m i)) =
      (∏ i ∈ m.support, α (f (MvPolynomial.X i)) ^ (m i)) * t ^ d := by
    calc (∏ i ∈ m.support, (α (f (MvPolynomial.X i)) * t) ^ (m i))
        = ∏ i ∈ m.support, (α (f (MvPolynomial.X i)) ^ (m i) * t ^ (m i)) := by
          refine Finset.prod_congr rfl fun i _ => mul_pow _ _ _
      _ = (∏ i ∈ m.support, α (f (MvPolynomial.X i)) ^ (m i)) * (∏ i ∈ m.support, t ^ (m i)) :=
          Finset.prod_mul_distrib
      _ = (∏ i ∈ m.support, α (f (MvPolynomial.X i)) ^ (m i)) * t ^ (∑ i ∈ m.support, m i) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = (∏ i ∈ m.support, α (f (MvPolynomial.X i)) ^ (m i)) * t ^ d := by
          rw [show (∑ i ∈ m.support, m i) = d from hdeg]
  rw [hprod, ← mul_assoc]
  congr 1
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, Finsupp.prod, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]

private noncomputable def factorHomogeneousScale {k R S : Type} [Field k] [CommRing R] [CommRing S] {n : ℕ}
    (f : MvPolynomial (Fin n) k →+* R) (surj : Function.Surjective f)
    (homo : (RingHom.ker f).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k))
    (α : R →+* S) (t : S) :
    { φ : R →+* S // ∀ p : MvPolynomial (Fin n) k,
      φ (f p) = MvPolynomial.eval₂Hom (α.comp (f.comp MvPolynomial.C))
        (fun i => α (f (MvPolynomial.X i)) * t) p } := by
  let G : MvPolynomial (Fin n) k →+* S :=
    MvPolynomial.eval₂Hom (α.comp (f.comp MvPolynomial.C)) (fun i => α (f (MvPolynomial.X i)) * t)
  have hker : ∀ p : MvPolynomial (Fin n) k, f p = 0 → G p = 0 := by
    intro p hp
    have hmem : p ∈ RingHom.ker f := hp
    have hcomp : ∀ d : ℕ, f (MvPolynomial.homogeneousComponent d p) = 0 := by
      intro d
      have h1 := (Ideal.IsHomogeneous.mem_iff (MvPolynomial.homogeneousSubmodule (Fin n) k) homo).mp hmem d
      change (MvPolynomial.decomposition.decompose' p d : MvPolynomial (Fin n) k) ∈ RingHom.ker f at h1
      rw [MvPolynomial.decomposition.decompose'_apply] at h1
      exact h1
    rw [← MvPolynomial.sum_homogeneousComponent (φ := p), map_sum]
    apply Finset.sum_eq_zero
    intro d _
    have hd := eval₂Hom_scale_homogeneous f α t (MvPolynomial.homogeneousComponent d p)
      (MvPolynomial.homogeneousComponent_isHomogeneous d p)
    change G (MvPolynomial.homogeneousComponent d p) = 0
    rw [hd, hcomp d, map_zero, zero_mul]
  have hwd : ∀ p₁ p₂, f p₁ = f p₂ → G p₁ = G p₂ := fun p₁ p₂ h => by
    have h0 : G (p₁ - p₂) = 0 := hker (p₁ - p₂) (by rw [map_sub, h, sub_self])
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  let s : R → MvPolynomial (Fin n) k := fun r => (surj r).choose
  have hs : ∀ r, f (s r) = r := fun r => (surj r).choose_spec
  let φ : R →+* S :=
    { toFun := fun r => G (s r)
      map_one' := by rw [hwd (s 1) 1 (by rw [hs, map_one]), map_one]
      map_mul' := fun x y => by rw [hwd (s (x * y)) (s x * s y) (by rw [hs, map_mul, hs, hs]), map_mul]
      map_zero' := by rw [hwd (s 0) 0 (by rw [hs, map_zero]), map_zero]
      map_add' := fun x y => by rw [hwd (s (x + y)) (s x + s y) (by rw [hs, map_add, hs, hs]), map_add] }
  exact ⟨φ, fun p => hwd (s (f p)) p (hs (f p))⟩

private lemma isCohenMacaulayLocalRing_of_ideal_eq {R : Type} [CommRing R]
    {I₁ I₂ : Ideal R} [I₁.IsPrime] [I₂.IsPrime] (heq : I₁ = I₂)
    (hCM : IsCohenMacaulayLocalRing (Localization.AtPrime I₁)) :
    IsCohenMacaulayLocalRing (Localization.AtPrime I₂) := by
  subst heq; exact hCM

private lemma mvPolynomial_quotient_isCohenMacaulayRing_iff_aux (k : Type) [Field k] (n : ℕ)
    (R : Type) [CommRing R] (f : (MvPolynomial (Fin n) k) →+* R) (surj : Function.Surjective f)
    (homo : (RingHom.ker f).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k))
    (le : RingHom.ker f ≤ RingHom.ker MvPolynomial.constantCoeff) :
    IsCohenMacaulayRing R ↔
    IsCohenMacaulayRing (Localization.AtPrime ((RingHom.ker MvPolynomial.constantCoeff).map f)
      (hp := Ideal.map_isPrime_of_surjective surj le (H := RingHom.ker_isPrime _))) := by
  let P : Ideal R := (RingHom.ker MvPolynomial.constantCoeff).map f
  haveI hP : P.IsPrime := Ideal.map_isPrime_of_surjective surj le (H := RingHom.ker_isPrime _)
  let RP := Localization.AtPrime P
  constructor
  · -- Forward: localization of a CM ring is CM
    intro hR
    refine ⟨fun Q hQ => ?_⟩
    let q : Ideal R := Q.comap (algebraMap R RP)
    haveI hq : q.IsPrime := Ideal.IsPrime.comap (algebraMap R RP)
    have hdisj : Disjoint (P.primeCompl : Set R) (q : Set R) := by
      rw [Set.disjoint_left]
      intro s hsP hsq
      have hu : IsUnit (algebraMap R RP s) := IsLocalization.map_units RP ⟨s, hsP⟩
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hsq hu)
    obtain ⟨hQ', ⟨eLoc⟩⟩ := localization_atPrime_trans (S := RP) P.primeCompl q hdisj
    haveI : (q.map (algebraMap R RP)).IsPrime := hQ'
    have hmap_eq : q.map (algebraMap R RP) = Q := IsLocalization.map_comap P.primeCompl RP Q
    have hCMq : IsCohenMacaulayLocalRing (Localization.AtPrime q) := hR.CM_localize q hq
    have hCM_map : IsCohenMacaulayLocalRing (Localization.AtPrime (q.map (algebraMap R RP))) :=
      isCohenMacaulayLocalRing_of_ringEquiv eLoc.symm hCMq
    exact isCohenMacaulayLocalRing_of_ideal_eq hmap_eq hCM_map
  · -- Backward: homogenization transfers CM from `RP[X]` to `R_q(X)` and descends to `R_q`
    intro hRP
    haveI : IsNoetherianRing R :=
      isNoetherianRing_of_surjective (MvPolynomial (Fin n) k) R f surj
    haveI : IsNoetherianRing RP :=
      IsLocalization.isNoetherianRing P.primeCompl RP (inferInstanceAs (IsNoetherianRing R))
    have hPolyRP : IsCohenMacaulayRing (Polynomial RP) := isCohenMacaulayRing_polynomial RP hRP
    -- Build homogenization endomorphism `Ψ : Polynomial R →+* Polynomial R`
    obtain ⟨φ, hφ⟩ := factorHomogeneousScale f surj homo Polynomial.C Polynomial.X
    let Ψ : Polynomial R →+* Polynomial R := Polynomial.eval₂RingHom φ Polynomial.X
    have hΨ_C : ∀ r : R, Ψ (Polynomial.C r) = φ r := fun r => Polynomial.eval₂_C _ _
    have hΨ_X : Ψ Polynomial.X = Polynomial.X := Polynomial.eval₂_X _ _
    -- Build dehomogenization automorphism `e_aut : R[X, X⁻¹] ≃+* R[X, X⁻¹]`
    let R_X := Localization.Away (Polynomial.X : Polynomial R)
    let ι : Polynomial R →+* R_X := algebraMap (Polynomial R) R_X
    let t_inv : R_X := IsLocalization.Away.invSelf (S := R_X) (Polynomial.X : Polynomial R)
    have ht_mul : ι Polynomial.X * t_inv = 1 := IsLocalization.Away.mul_invSelf Polynomial.X
    have ht_mul' : t_inv * ι Polynomial.X = 1 := by rw [mul_comm]; exact ht_mul
    have hX_unit : IsUnit (ι Polynomial.X) := IsLocalization.Away.algebraMap_isUnit Polynomial.X
    let Ψ_loc : R_X →+* R_X :=
      IsLocalization.lift (M := Submonoid.powers (Polynomial.X : Polynomial R)) (g := ι.comp Ψ)
        (fun ⟨_, d, hd⟩ => by
          subst hd
          change IsUnit (ι (Ψ (Polynomial.X ^ d)))
          rw [map_pow, hΨ_X, map_pow]
          exact hX_unit.pow d)
    have hΨ_loc_ι : ∀ g : Polynomial R, Ψ_loc (ι g) = ι (Ψ g) :=
      fun g => IsLocalization.lift_eq (M := Submonoid.powers (Polynomial.X : Polynomial R)) _ g
    have hΨ_loc_tinv : Ψ_loc t_inv = t_inv := by
      calc Ψ_loc t_inv
          = Ψ_loc t_inv * 1 := (mul_one _).symm
        _ = Ψ_loc t_inv * (ι Polynomial.X * t_inv) := by rw [ht_mul]
        _ = (Ψ_loc t_inv * ι Polynomial.X) * t_inv := by rw [mul_assoc]
        _ = (Ψ_loc t_inv * Ψ_loc (ι Polynomial.X)) * t_inv := by rw [hΨ_loc_ι, hΨ_X]
        _ = Ψ_loc (t_inv * ι Polynomial.X) * t_inv := by rw [← map_mul]
        _ = t_inv := by rw [ht_mul', map_one, one_mul]
    obtain ⟨φ_inv, hφ_inv⟩ := factorHomogeneousScale f surj homo (ι.comp Polynomial.C) t_inv
    let Ψ_inv_poly : Polynomial R →+* R_X := Polynomial.eval₂RingHom φ_inv (ι Polynomial.X)
    have hΨ_inv_C : ∀ r : R, Ψ_inv_poly (Polynomial.C r) = φ_inv r := fun r => Polynomial.eval₂_C _ _
    have hΨ_inv_X : Ψ_inv_poly Polynomial.X = ι Polynomial.X := Polynomial.eval₂_X _ _
    let Ψ_inv : R_X →+* R_X :=
      IsLocalization.lift (M := Submonoid.powers (Polynomial.X : Polynomial R)) (g := Ψ_inv_poly)
        (fun ⟨_, d, hd⟩ => by
          subst hd
          change IsUnit (Ψ_inv_poly (Polynomial.X ^ d))
          rw [map_pow, hΨ_inv_X]
          exact hX_unit.pow d)
    have hΨ_inv_ι : ∀ g : Polynomial R, Ψ_inv (ι g) = Ψ_inv_poly g :=
      fun g => IsLocalization.lift_eq (M := Submonoid.powers (Polynomial.X : Polynomial R)) _ g
    let e_aut : R_X ≃+* R_X :=
      RingEquiv.ofHomInv Ψ_loc Ψ_inv
        (by
          apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
          apply Polynomial.ringHom_ext'
          · apply RingHom.ext; intro r
            obtain ⟨p, rfl⟩ := surj r
            change (Ψ_inv.comp (Ψ_loc.comp (ι.comp (Polynomial.C.comp f)))) p =
              (ι.comp (Polynomial.C.comp f)) p
            congr 1
            apply MvPolynomial.ringHom_ext
            · intro c
              change Ψ_inv (Ψ_loc (ι (Polynomial.C (f (MvPolynomial.C c))))) =
                ι (Polynomial.C (f (MvPolynomial.C c)))
              rw [hΨ_loc_ι, hΨ_C, hφ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply,
                  hΨ_inv_ι, hΨ_inv_C, hφ_inv, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply]
              rfl
            · intro i
              change Ψ_inv (Ψ_loc (ι (Polynomial.C (f (MvPolynomial.X i))))) =
                ι (Polynomial.C (f (MvPolynomial.X i)))
              rw [hΨ_loc_ι, hΨ_C, hφ, MvPolynomial.eval₂Hom_X', map_mul, map_mul,
                  hΨ_inv_ι, hΨ_inv_C, hφ_inv, MvPolynomial.eval₂Hom_X', hΨ_inv_ι, hΨ_inv_X,
                  mul_assoc, ht_mul', mul_one]
              rfl
          · change Ψ_inv (Ψ_loc (ι Polynomial.X)) = ι Polynomial.X
            rw [hΨ_loc_ι, hΨ_X, hΨ_inv_ι, hΨ_inv_X])
        (by
          apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
          apply Polynomial.ringHom_ext'
          · apply RingHom.ext; intro r
            obtain ⟨p, rfl⟩ := surj r
            change (Ψ_loc.comp (Ψ_inv.comp (ι.comp (Polynomial.C.comp f)))) p =
              (ι.comp (Polynomial.C.comp f)) p
            congr 1
            apply MvPolynomial.ringHom_ext
            · intro c
              change Ψ_loc (Ψ_inv (ι (Polynomial.C (f (MvPolynomial.C c))))) =
                ι (Polynomial.C (f (MvPolynomial.C c)))
              rw [hΨ_inv_ι, hΨ_inv_C, hφ_inv, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply,
                  RingHom.comp_apply, hΨ_loc_ι, hΨ_C, hφ, MvPolynomial.eval₂Hom_C,
                  RingHom.comp_apply, RingHom.comp_apply]
            · intro i
              change Ψ_loc (Ψ_inv (ι (Polynomial.C (f (MvPolynomial.X i))))) =
                ι (Polynomial.C (f (MvPolynomial.X i)))
              rw [hΨ_inv_ι, hΨ_inv_C, hφ_inv, MvPolynomial.eval₂Hom_X', map_mul,
                  RingHom.comp_apply, hΨ_loc_ι, hΨ_C, hφ, MvPolynomial.eval₂Hom_X', hΨ_loc_tinv,
                  map_mul, mul_assoc, ht_mul, mul_one]
          · change Ψ_loc (Ψ_inv (ι Polynomial.X)) = ι Polynomial.X
            rw [hΨ_inv_ι, hΨ_inv_X, hΨ_loc_ι, hΨ_X])
    -- Now prove `IsCohenMacaulayLocalRing (Localization.AtPrime q)` for every prime `q` of `R`!
    refine ⟨fun q hq => ?_⟩
    let qC : Ideal (Polynomial R) := q.map Polynomial.C
    haveI hqC : qC.IsPrime := map_C_isPrime q
    let Q_h : Ideal (Polynomial R) := qC.comap Ψ
    haveI hQh : Q_h.IsPrime := Ideal.IsPrime.comap Ψ
    -- `X ∉ qC` and `X ∉ Q_h`
    have hX_not_qC : Polynomial.X ∉ qC := by
      intro hX
      have h1 : (1 : R) ∈ q := by
        have hle : qC ≤ q.comap (Polynomial.evalRingHom 1) := by
          rw [Ideal.map_le_iff_le_comap]
          intro r hr
          change Polynomial.eval 1 (Polynomial.C r) ∈ q
          simpa using hr
        have := hle hX
        simpa using this
      exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q h1 isUnit_one)
    have hX_not_Qh : Polynomial.X ∉ Q_h := fun h => hX_not_qC (hΨ_X ▸ h)
    -- `Q_h.comap Polynomial.C ≤ P`
    have hQh_le_P : Q_h.comap Polynomial.C ≤ P := by
      intro r hr
      obtain ⟨p, rfl⟩ := surj r
      have hΦ_in : MvPolynomial.eval₂Hom (Polynomial.C.comp (f.comp MvPolynomial.C))
          (fun i => Polynomial.C (f (MvPolynomial.X i)) * Polynomial.X) p ∈ qC := by
        rw [← hφ p, ← hΨ_C (f p)]
        exact hr
      have heval0 : Polynomial.eval 0 (MvPolynomial.eval₂Hom (Polynomial.C.comp (f.comp MvPolynomial.C))
          (fun i => Polynomial.C (f (MvPolynomial.X i)) * Polynomial.X) p) ∈ q := by
        have hle : qC ≤ q.comap (Polynomial.evalRingHom 0) := by
          rw [Ideal.map_le_iff_le_comap]
          intro a ha
          change Polynomial.eval 0 (Polynomial.C a) ∈ q
          simpa using ha
        exact hle hΦ_in
      have heval0_eq : Polynomial.eval 0 (MvPolynomial.eval₂Hom (Polynomial.C.comp (f.comp MvPolynomial.C))
          (fun i => Polynomial.C (f (MvPolynomial.X i)) * Polynomial.X) p) =
          f (MvPolynomial.C (MvPolynomial.constantCoeff p)) := by
        change ((Polynomial.evalRingHom 0).comp
          (MvPolynomial.eval₂Hom (Polynomial.C.comp (f.comp MvPolynomial.C))
            (fun i => Polynomial.C (f (MvPolynomial.X i)) * Polynomial.X))) p =
          (f.comp (MvPolynomial.C.comp MvPolynomial.constantCoeff)) p
        congr 1
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; simp
      rw [heval0_eq] at heval0
      have hc0 : MvPolynomial.constantCoeff p = 0 := by
        apply Classical.byContradiction; intro hne
        have hu : IsUnit (f (MvPolynomial.C (MvPolynomial.constantCoeff p))) :=
          ((Ne.isUnit hne).map MvPolynomial.C).map f
        exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q heval0 hu)
      exact Ideal.mem_map_of_mem f hc0
    -- Lift `Q_h` to a prime `Q_h'` of `Polynomial RP` with `Loc(Q_h') ≃+* Loc(Q_h)`
    let ιP : Polynomial R →+* Polynomial RP := Polynomial.mapRingHom (algebraMap R RP)
    letI : Algebra (Polynomial R) (Polynomial RP) := ιP.toAlgebra
    haveI : IsLocalization (P.primeCompl.map Polynomial.C) (Polynomial RP) :=
      isLocalization_polynomial_map_C P
    have hdisj_P : Disjoint ((P.primeCompl.map Polynomial.C : Submonoid (Polynomial R)) : Set (Polynomial R))
        (Q_h : Set (Polynomial R)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ hsQ
      exact hs (hQh_le_P hsQ)
    obtain ⟨hQh', ⟨e1⟩⟩ := localization_atPrime_trans (S := Polynomial RP)
      (P.primeCompl.map Polynomial.C) Q_h hdisj_P
    have hCM_Qh' : IsCohenMacaulayLocalRing (Localization.AtPrime (Q_h.map ιP) (hp := hQh')) :=
      hPolyRP.CM_localize (Q_h.map ιP) hQh'
    have hCM_Qh : IsCohenMacaulayLocalRing (Localization.AtPrime Q_h) :=
      isCohenMacaulayLocalRing_of_ringEquiv e1 hCM_Qh'
    -- Transfer CM from `Localization.AtPrime Q_h` to `Localization.AtPrime qC` via `e_aut` on `R_X`
    have hdisj_Qh : Disjoint ((Submonoid.powers (Polynomial.X : Polynomial R)) : Set (Polynomial R))
        (Q_h : Set (Polynomial R)) := by
      rw [Set.disjoint_left]; rintro _ ⟨d, rfl⟩ hXd
      exact hX_not_Qh (hQh.mem_of_pow_mem d hXd)
    have hdisj_qC : Disjoint ((Submonoid.powers (Polynomial.X : Polynomial R)) : Set (Polynomial R))
        (qC : Set (Polynomial R)) := by
      rw [Set.disjoint_left]; rintro _ ⟨d, rfl⟩ hXd
      exact hX_not_qC (hqC.mem_of_pow_mem d hXd)
    obtain ⟨hQh_X, ⟨e2⟩⟩ := localization_atPrime_trans (S := R_X)
      (Submonoid.powers (Polynomial.X : Polynomial R)) Q_h hdisj_Qh
    obtain ⟨hqC_X, ⟨e4⟩⟩ := localization_atPrime_trans (S := R_X)
      (Submonoid.powers (Polynomial.X : Polynomial R)) qC hdisj_qC
    have hcomap_aut : (qC.map ι).comap e_aut.toRingHom = Q_h.map ι := by
      rw [← IsLocalization.map_comap (Submonoid.powers (Polynomial.X : Polynomial R)) R_X
            ((qC.map ι).comap e_aut.toRingHom)]
      congr 1
      have h1 : ((qC.map ι).comap e_aut.toRingHom).comap ι = (qC.map ι).comap (e_aut.toRingHom.comp ι) := rfl
      have h2 : e_aut.toRingHom.comp ι = ι.comp Ψ := RingHom.ext hΨ_loc_ι
      rw [h1, h2, ← Ideal.comap_comap,
          IsLocalization.comap_map_of_isPrime_disjoint
            (Submonoid.powers (Polynomial.X : Polynomial R)) R_X qC hqC hdisj_qC]
    haveI : (Q_h.map ι).IsPrime := hQh_X
    haveI : (qC.map ι).IsPrime := hqC_X
    haveI : ((qC.map ι).comap e_aut.toRingHom).IsPrime := Ideal.IsPrime.comap e_aut.toRingHom
    obtain ⟨e3⟩ := localization_atPrime_of_ringEquiv e_aut (qC.map ι)
    have hCM_QhX : IsCohenMacaulayLocalRing (Localization.AtPrime (Q_h.map ι)) :=
      isCohenMacaulayLocalRing_of_ringEquiv e2.symm hCM_Qh
    have hCM_comap : IsCohenMacaulayLocalRing (Localization.AtPrime ((qC.map ι).comap e_aut.toRingHom)) :=
      isCohenMacaulayLocalRing_of_ideal_eq hcomap_aut.symm hCM_QhX
    have hCM_qCX : IsCohenMacaulayLocalRing (Localization.AtPrime (qC.map ι)) :=
      isCohenMacaulayLocalRing_of_ringEquiv e3 hCM_comap
    have hCM_qC : IsCohenMacaulayLocalRing (Localization.AtPrime qC) :=
      isCohenMacaulayLocalRing_of_ringEquiv e4 hCM_qCX
    -- Finally descend from `Localization.AtPrime qC ≃+* Localization.AtPrime ((maximalIdeal R_q).map C)` to `R_q`!
    have hqC_comap : qC.comap Polynomial.C = q := comap_map_C_eq q
    haveI : (qC.comap Polynomial.C).IsPrime := Ideal.IsPrime.comap Polynomial.C
    haveI : IsNoetherianRing (Localization.AtPrime (qC.comap Polynomial.C)) :=
      IsLocalization.isNoetherianRing (qC.comap Polynomial.C).primeCompl _
        (inferInstanceAs (IsNoetherianRing R))
    obtain ⟨hQq, _, e5, _⟩ := poly_localization_atPrime qC
    haveI : (qC.map (Polynomial.mapRingHom (algebraMap R (Localization.AtPrime (qC.comap Polynomial.C))))).IsPrime :=
      hQq
    haveI : ((maximalIdeal (Localization.AtPrime (qC.comap Polynomial.C))).map Polynomial.C).IsPrime :=
      map_C_isPrime _
    have hQq_eq : qC.map (Polynomial.mapRingHom (algebraMap R (Localization.AtPrime (qC.comap Polynomial.C)))) =
        (maximalIdeal (Localization.AtPrime (qC.comap Polynomial.C))).map Polynomial.C := by
      have h1 : qC.map (Polynomial.mapRingHom (algebraMap R (Localization.AtPrime (qC.comap Polynomial.C)))) =
          (q.map (algebraMap R (Localization.AtPrime (qC.comap Polynomial.C)))).map Polynomial.C := by
        dsimp only [qC]
        rw [Ideal.map_map, Ideal.map_map]
        congr 1
        apply RingHom.ext; intro r
        simp [Polynomial.coe_mapRingHom]
      rw [h1]
      congr 1
      have h2 : q = qC.comap Polynomial.C := hqC_comap.symm
      rw [h2, Localization.AtPrime.map_eq_maximalIdeal]
    have hCM_Qq : IsCohenMacaulayLocalRing
        (Localization.AtPrime (qC.map (Polynomial.mapRingHom
          (algebraMap R (Localization.AtPrime (qC.comap Polynomial.C)))))) :=
      isCohenMacaulayLocalRing_of_ringEquiv e5.symm hCM_qC
    have hCM_mC : IsCohenMacaulayLocalRing
        (Localization.AtPrime ((maximalIdeal (Localization.AtPrime (qC.comap Polynomial.C))).map Polynomial.C)) :=
      isCohenMacaulayLocalRing_of_ideal_eq hQq_eq hCM_Qq
    have hCM_loc : IsCohenMacaulayLocalRing (Localization.AtPrime (qC.comap Polynomial.C)) :=
      isCohenMacaulayLocalRing_of_poly_map_C hCM_mC
    exact isCohenMacaulayLocalRing_of_ideal_eq hqC_comap hCM_loc

end FATE_X_73_Aux

/--
If $I$ is an homogeneous ideal of $k[x_0, \dots, x_n]$, \( R = k[x_0, \dots, x_n]/I \),
then \( R \) is Cohen-Macaulay if and only if \( R_P \) is Cohen-Macaulay, where \( P = (x_0, \dots, x_n) \).
-/
theorem mvPolynomial_quotient_isCohenMacaulayRing_iff (k : Type) [Field k] (n : ℕ)
    (R : Type) [CommRing R] (f : (MvPolynomial (Fin n) k) →+* R) (surj : Function.Surjective f)
    (homo : (RingHom.ker f).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k))
    (le : RingHom.ker f ≤ RingHom.ker MvPolynomial.constantCoeff) :
    IsCohenMacaulayRing R ↔
    IsCohenMacaulayRing (Localization.AtPrime ((RingHom.ker MvPolynomial.constantCoeff).map f)
      (hp := Ideal.map_isPrime_of_surjective surj le (H := RingHom.ker_isPrime _))) := by
  exact FATE_X_73_Aux.mvPolynomial_quotient_isCohenMacaulayRing_iff_aux k n R f surj homo le
