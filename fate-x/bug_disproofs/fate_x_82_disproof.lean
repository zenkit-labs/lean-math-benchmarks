import Mathlib

open IsLocalRing

namespace FATE_X_82_Counterexample

noncomputable section

/-- Trivial square-zero extension of `ℤ_[2]` by the infinite-dimensional `𝔽₂`-vector space
    `ℕ → ZMod 2`. This is a 1-dimensional mixed-characteristic `𝔪`-adically complete local ring
    with `ht(2 · A) = 1` that is NOT Noetherian. -/
@[ext]
structure CounterRing where
  fst : ℤ_[2]
  snd : ℕ → ZMod 2

instance : Zero CounterRing := ⟨⟨0, 0⟩⟩
instance : One CounterRing := ⟨⟨1, 0⟩⟩
instance : Add CounterRing := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg CounterRing := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub CounterRing := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : Mul CounterRing :=
  ⟨fun x y => ⟨x.fst * y.fst, fun n =>
    PadicInt.toZMod x.fst * y.snd n + PadicInt.toZMod y.fst * x.snd n⟩⟩

@[simp] lemma zero_fst : (0 : CounterRing).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : CounterRing).snd = 0 := rfl
@[simp] lemma one_fst : (1 : CounterRing).fst = 1 := rfl
@[simp] lemma one_snd : (1 : CounterRing).snd = 0 := rfl
@[simp] lemma add_fst (x y : CounterRing) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd (x y : CounterRing) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst (x : CounterRing) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd (x : CounterRing) : (-x).snd = -x.snd := rfl
@[simp] lemma sub_fst (x y : CounterRing) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma sub_snd (x y : CounterRing) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma mul_fst (x y : CounterRing) : (x * y).fst = x.fst * y.fst := rfl
@[simp] lemma mul_snd (x y : CounterRing) (n : ℕ) :
    (x * y).snd n = PadicInt.toZMod x.fst * y.snd n + PadicInt.toZMod y.fst * x.snd n := rfl

instance : CommRing CounterRing where
  add_assoc a b c := by ext <;> [exact add_assoc _ _ _; exact add_assoc _ _ _]
  zero_add a := by ext <;> [exact zero_add _; exact zero_add _]
  add_zero a := by ext <;> [exact add_zero _; exact add_zero _]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> [exact neg_add_cancel _; exact neg_add_cancel _]
  add_comm a b := by ext <;> [exact add_comm _ _; exact add_comm _ _]
  left_distrib a b c := by
    ext
    · exact left_distrib _ _ _
    · simp only [mul_snd, add_fst, add_snd, Pi.add_apply, map_add]
      ring
  right_distrib a b c := by
    ext
    · exact right_distrib _ _ _
    · simp only [mul_snd, add_fst, add_snd, Pi.add_apply, map_add]
      ring
  zero_mul a := by
    ext
    · exact zero_mul _
    · simp only [mul_snd, zero_fst, zero_snd, Pi.zero_apply, map_zero, zero_mul, mul_zero, add_zero]
  mul_zero a := by
    ext
    · exact mul_zero _
    · simp only [mul_snd, zero_fst, zero_snd, Pi.zero_apply, map_zero, zero_mul, mul_zero, add_zero]
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · simp only [mul_snd, mul_fst, map_mul]
      ring
  one_mul a := by
    ext
    · exact one_mul _
    · simp only [mul_snd, one_fst, one_snd, Pi.zero_apply, map_one, one_mul, mul_zero, add_zero]
  mul_one a := by
    ext
    · exact mul_one _
    · simp only [mul_snd, one_fst, one_snd, Pi.zero_apply, map_one, one_mul, mul_zero, zero_add]
  mul_comm a b := by
    ext
    · exact mul_comm _ _
    · simp only [mul_snd]
      ring
  sub_eq_add_neg a b := by ext <;> [exact sub_eq_add_neg _ _; exact sub_eq_add_neg _ _]

def fstHom : CounterRing →+* ℤ_[2] where
  toFun x := x.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def inlHom : ℤ_[2] →+* CounterRing where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma natCast_fst (n : ℕ) : (n : CounterRing).fst = n :=
  map_natCast fstHom n

@[simp] lemma two_fst : (2 : CounterRing).fst = 2 := by
  change fstHom 2 = 2; exact map_ofNat fstHom 2

@[simp] lemma two_snd : (2 : CounterRing).snd = 0 := by
  have : (2 : CounterRing) = 1 + 1 := by norm_num
  rw [this]; ext; simp

lemma fstHom_surjective : Function.Surjective fstHom :=
  fun a => ⟨⟨a, 0⟩, rfl⟩

lemma isUnit_iff_fst (x : CounterRing) : IsUnit x ↔ IsUnit x.fst := by
  constructor
  · intro hx
    exact hx.map fstHom
  · rintro ⟨u, hu⟩
    refine ⟨⟨x, ⟨(u⁻¹ : ℤ_[2]ˣ), fun n => -(PadicInt.toZMod (u⁻¹ : ℤ_[2]ˣ)) ^ 2 * x.snd n⟩, ?_, ?_⟩, rfl⟩
    · ext
      · simp [← hu]
      · simp only [mul_snd, one_snd, Pi.zero_apply, ← hu]
        have h1 : PadicInt.toZMod (u : ℤ_[2]) * PadicInt.toZMod (u⁻¹ : ℤ_[2]ˣ) = 1 := by
          rw [← map_mul]; simp
        linear_combination -(PadicInt.toZMod (u⁻¹ : ℤ_[2]ˣ) * x.snd _) * h1
    · ext
      · simp [← hu]
      · simp only [mul_snd, one_snd, Pi.zero_apply, ← hu]
        have h1 : PadicInt.toZMod (u : ℤ_[2]) * PadicInt.toZMod (u⁻¹ : ℤ_[2]ˣ) = 1 := by
          rw [← map_mul]; simp
        linear_combination -(PadicInt.toZMod (u⁻¹ : ℤ_[2]ˣ) * x.snd _) * h1

instance : Nontrivial CounterRing :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg CounterRing.fst h)⟩⟩

instance : IsLocalRing CounterRing :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst with ha | ha
    · exact Or.inl ((isUnit_iff_fst a).mpr ha)
    · exact Or.inr ((isUnit_iff_fst (1 - a)).mpr ha)

instance : CharZero CounterRing :=
  ⟨fun _ _ h => Nat.cast_injective (R := ℤ_[2]) (by simpa [natCast_fst] using congrArg CounterRing.fst h)⟩

lemma mem_maximalIdeal_iff (x : CounterRing) :
    x ∈ maximalIdeal CounterRing ↔ x.fst ∈ maximalIdeal ℤ_[2] := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    isUnit_iff_fst]

lemma toZMod_eq_zero_of_mem_maximalIdeal {x : CounterRing} (hx : x ∈ maximalIdeal CounterRing) :
    PadicInt.toZMod x.fst = 0 := by
  rw [mem_maximalIdeal_iff, ← PadicInt.ker_toZMod, RingHom.mem_ker] at hx
  exact hx

lemma maximalIdeal_Z2_eq : maximalIdeal ℤ_[2] = Ideal.span {(2 : ℤ_[2])} := by
  simpa using PadicInt.maximalIdeal_eq_span_p (p := 2)

lemma maximalIdeal_pow_mem_iff {n : ℕ} (hn : 2 ≤ n) (x : CounterRing) :
    x ∈ (maximalIdeal CounterRing) ^ n ↔
      x.fst ∈ Ideal.span {(2 : ℤ_[2]) ^ n} ∧ x.snd = 0 := by
  constructor
  · intro hx
    induction n, hn using Nat.le_induction generalizing x with
    | base =>
      rw [sq] at hx
      refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun u v hu hv => ?_)
      · constructor
        · have ha' : a.fst ∈ Ideal.span {(2 : ℤ_[2])} :=
            maximalIdeal_Z2_eq ▸ (mem_maximalIdeal_iff a).mp ha
          have hb' : b.fst ∈ Ideal.span {(2 : ℤ_[2])} :=
            maximalIdeal_Z2_eq ▸ (mem_maximalIdeal_iff b).mp hb
          rw [Ideal.mem_span_singleton] at ha' hb' ⊢
          rcases ha' with ⟨r, hr⟩; rcases hb' with ⟨s, hs⟩
          exact ⟨r * s, by rw [mul_fst, hr, hs]; ring⟩
        · ext i
          simp [mul_snd, toZMod_eq_zero_of_mem_maximalIdeal ha, toZMod_eq_zero_of_mem_maximalIdeal hb]
      · exact ⟨Ideal.add_mem _ hu.1 hv.1, by simp [hu.2, hv.2]⟩
    | succ k hk ih =>
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun u v hu hv => ?_)
      · obtain ⟨haf, has⟩ := ih a ha
        have hb' : b.fst ∈ Ideal.span {(2 : ℤ_[2])} :=
          maximalIdeal_Z2_eq ▸ (mem_maximalIdeal_iff b).mp hb
        constructor
        · rw [Ideal.mem_span_singleton] at haf hb' ⊢
          rcases haf with ⟨r, hr⟩; rcases hb' with ⟨s, hs⟩
          exact ⟨r * s, by rw [mul_fst, hr, hs, pow_succ]; ring⟩
        · ext i
          have ha_max : a ∈ maximalIdeal CounterRing := Ideal.pow_le_self (by omega) ha
          simp [mul_snd, has, toZMod_eq_zero_of_mem_maximalIdeal ha_max, toZMod_eq_zero_of_mem_maximalIdeal hb]
      · exact ⟨Ideal.add_mem _ hu.1 hv.1, by simp [hu.2, hv.2]⟩
  · rintro ⟨hfst, hsnd⟩
    rw [Ideal.mem_span_singleton] at hfst
    obtain ⟨r, hr⟩ := hfst
    have h2 : (2 : CounterRing) ∈ maximalIdeal CounterRing := by
      rw [mem_maximalIdeal_iff, two_fst, maximalIdeal_Z2_eq]
      exact Ideal.mem_span_singleton_self 2
    have h2pow : (2 : CounterRing) ^ n = inlHom ((2 : ℤ_[2]) ^ n) := by
      rw [map_pow]
      congr 1
      ext
      · simp [inlHom]
      · simp [inlHom]
    have hx_eq : x = (2 : CounterRing) ^ n * inlHom r := by
      rw [h2pow, ← map_mul]
      ext
      · exact hr
      · simp [hsnd, inlHom]
    rw [hx_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h2 n)

lemma norm_le_pow_iff_span (x : ℤ_[2]) (n : ℕ) :
    ‖x‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) ↔ x ∈ Ideal.span {(2 : ℤ_[2]) ^ n} := by
  simpa using PadicInt.norm_le_pow_iff_mem_span_pow x n

instance : IsHausdorff (maximalIdeal CounterRing) CounterRing where
  haus' x hx := by
    have h2 : ∀ n ≥ 2, x ∈ (maximalIdeal CounterRing) ^ n := by
      intro n _
      have := hx n
      rw [SModEq.zero, smul_eq_mul, ← Ideal.one_eq_top, mul_one] at this
      exact this
    have hsnd : x.snd = 0 := ((maximalIdeal_pow_mem_iff (le_refl 2) x).mp (h2 2 (le_refl 2))).2
    have hfst : x.fst = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 2 hε
      have hmem : x.fst ∈ Ideal.span {(2 : ℤ_[2]) ^ (n + 2)} :=
        ((maximalIdeal_pow_mem_iff (by omega) x).mp (h2 (n + 2) (by omega))).1
      have hnorm : ‖x.fst‖ ≤ (2 : ℝ) ^ (-(n + 2 : ℕ) : ℤ) :=
        (norm_le_pow_iff_span x.fst (n + 2)).mpr hmem
      have hle : (2 : ℝ) ^ (-(n + 2 : ℕ) : ℤ) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact hnorm.trans (hle.trans (le_of_lt hn))
    exact CounterRing.ext hfst hsnd

instance : IsPrecomplete (maximalIdeal CounterRing) CounterRing where
  prec' f hf := by
    have hdiff : ∀ {m n : ℕ}, m ≤ n → f n - f m ∈ (maximalIdeal CounterRing) ^ m := by
      intro m n hmn
      have := (hf hmn).symm
      rw [SModEq.sub_mem, smul_eq_mul, ← Ideal.one_eq_top, mul_one] at this
      exact this
    have hsnd_const : ∀ n ≥ 2, (f n).snd = (f 2).snd := by
      intro n hn
      have hsub := ((maximalIdeal_pow_mem_iff (le_refl 2) (f n - f 2)).mp (hdiff hn)).2
      exact sub_eq_zero.mp hsub
    have hcauchy : CauchySeq (fun n => (f n).fst) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt 2 hε
      refine ⟨N + 2, fun m hm n hn => ?_⟩
      wlog hle : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hle)
      have hmem : (f n - f m).fst ∈ Ideal.span {(2 : ℤ_[2]) ^ m} :=
        ((maximalIdeal_pow_mem_iff (by omega) (f n - f m)).mp (hdiff hle)).1
      rw [dist_comm, dist_eq_norm]
      have hnorm : ‖(f n).fst - (f m).fst‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
        (norm_le_pow_iff_span ((f n).fst - (f m).fst) m).mpr hmem
      have hmono : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact lt_of_le_of_lt (hnorm.trans hmono) hN
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hL_mem : ∀ m ≥ 2, L - (f m).fst ∈ Ideal.span {(2 : ℤ_[2]) ^ m} := by
      intro m hm
      rw [← norm_le_pow_iff_span, ← dist_eq_norm]
      have hclosed : IsClosed (Metric.closedBall (f m).fst ((2 : ℝ) ^ (-(m : ℤ)))) :=
        Metric.isClosed_ball
      have hev : ∀ᶠ n in Filter.atTop, (f n).fst ∈ Metric.closedBall (f m).fst ((2 : ℝ) ^ (-(m : ℤ))) := by
        filter_upwards [Filter.eventually_ge_atTop m] with n hn
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_le_pow_iff_span ((f n).fst - (f m).fst) m).mpr
          ((maximalIdeal_pow_mem_iff hm (f n - f m)).mp (hdiff hn)).1
      exact Metric.mem_closedBall.mp (hclosed.mem_of_tendsto hL hev)
    refine ⟨⟨L, (f 2).snd⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, ← Ideal.one_eq_top, mul_one]
    match n with
    | 0 =>
      rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | 1 =>
      rw [pow_one, mem_maximalIdeal_iff, sub_fst]
      have h21 : (f 2).fst - (f 1).fst ∈ maximalIdeal ℤ_[2] := by
        have h12 := hdiff (show 1 ≤ 2 by decide)
        rw [pow_one, mem_maximalIdeal_iff, sub_fst] at h12
        exact h12
      have hL2 : L - (f 2).fst ∈ maximalIdeal ℤ_[2] := by
        rw [maximalIdeal_Z2_eq]
        have h := hL_mem 2 (le_refl 2)
        rw [Ideal.mem_span_singleton] at h ⊢
        obtain ⟨r, hr⟩ := h
        exact ⟨2 * r, by rw [hr]; ring⟩
      have : (f 1).fst - L = -((L - (f 2).fst) + ((f 2).fst - (f 1).fst)) := by ring
      rw [this]
      exact (maximalIdeal ℤ_[2]).neg_mem ((maximalIdeal ℤ_[2]).add_mem hL2 h21)
    | k + 2 =>
      rw [maximalIdeal_pow_mem_iff (by omega)]
      constructor
      · have h := hL_mem (k + 2) (by omega)
        have : (f (k + 2)).fst - L = -(L - (f (k + 2)).fst) := by ring
        rw [sub_fst, this]
        exact Submodule.neg_mem _ h
      · rw [sub_snd, hsnd_const (k + 2) (by omega), sub_self]

instance : IsAdicComplete (maximalIdeal CounterRing) CounterRing where

def P0 : Ideal CounterRing := RingHom.ker fstHom

lemma P0_isPrime : P0.IsPrime := by
  haveI : IsDomain ℤ_[2] := inferInstance
  exact RingHom.ker_isPrime fstHom

lemma P0_lt_maximalIdeal : P0 < maximalIdeal CounterRing := by
  refine lt_of_le_of_ne ?_ ?_
  · intro x hx
    rw [mem_maximalIdeal_iff]
    have hx0 : x.fst = 0 := hx
    rw [hx0]; exact Submodule.zero_mem _
  · intro h
    have h2 : (2 : CounterRing) ∈ maximalIdeal CounterRing := by
      rw [mem_maximalIdeal_iff, two_fst, maximalIdeal_Z2_eq]
      exact Ideal.mem_span_singleton_self 2
    rw [← h] at h2
    simp [P0, fstHom] at h2

lemma prime_eq_P0_or_maximalIdeal (P : Ideal CounterRing) (hP : P.IsPrime) :
    P = P0 ∨ P = maximalIdeal CounterRing := by
  have hP0_le : P0 ≤ P := by
    intro x hx
    have hx0 : x.fst = 0 := hx
    have hx2 : x ^ 2 = 0 := by
      ext
      · simp [sq, hx0]
      · simp [sq, mul_snd, hx0]
    exact hP.mem_of_pow_mem 2 (hx2.symm ▸ P.zero_mem)
  let Q : Ideal ℤ_[2] := Ideal.map fstHom P
  have hQ_prime : Q.IsPrime := Ideal.map_isPrime_of_surjective fstHom_surjective hP0_le
  have hP_eq : P = Q.comap fstHom := by
    ext x
    constructor
    · intro hx; exact Ideal.mem_map_of_mem fstHom hx
    · intro hx
      change x.fst ∈ Ideal.map fstHom P at hx
      rw [Ideal.mem_map_iff_of_surjective fstHom fstHom_surjective] at hx
      obtain ⟨y, hyP, hyx⟩ := hx
      have hsub : x - y ∈ P0 := by
        change y.fst = x.fst at hyx
        change (x - y).fst = 0; rw [sub_fst, hyx, sub_self]
      have : x = y + (x - y) := by ring
      rw [this]
      exact P.add_mem hyP (hP0_le hsub)
  by_cases hQbot : Q = ⊥
  · left
    rw [hP_eq, hQbot]
    rfl
  · right
    have hQ_max : Q = maximalIdeal ℤ_[2] := by
      have huniq := ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime ℤ_[2]).mp inferInstance).2
      obtain ⟨P', _, hP'_uniq⟩ := huniq
      have h1 := hP'_uniq Q ⟨hQbot, hQ_prime⟩
      have h2 := hP'_uniq (maximalIdeal ℤ_[2])
        ⟨IsDiscreteValuationRing.not_a_field ℤ_[2], (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩
      exact h1.trans h2.symm
    rw [hP_eq, hQ_max]
    ext x
    exact (mem_maximalIdeal_iff x).symm

lemma krullDim_eq_one : ringKrullDim CounterRing = 1 := by
  apply le_antisymm
  · rw [ringKrullDim, Order.krullDim_le_one_iff]
    intro x
    rcases prime_eq_P0_or_maximalIdeal x.asIdeal x.isPrime with hx | hx
    · left
      intro y hy
      rcases prime_eq_P0_or_maximalIdeal y.asIdeal y.isPrime with hy' | hy'
      · exact le_of_eq (PrimeSpectrum.ext (hx.trans hy'.symm))
      · exfalso
        have hle : maximalIdeal CounterRing ≤ P0 := hy' ▸ hx ▸ hy
        exact not_lt_of_ge hle P0_lt_maximalIdeal
    · right
      intro y hy
      rcases prime_eq_P0_or_maximalIdeal y.asIdeal y.isPrime with hy' | hy'
      · exfalso
        have hle : maximalIdeal CounterRing ≤ P0 := hx ▸ hy' ▸ hy
        exact not_lt_of_ge hle P0_lt_maximalIdeal
      · exact le_of_eq (PrimeSpectrum.ext (hy'.trans hx.symm))
  · let l : LTSeries (PrimeSpectrum CounterRing) :=
      ⟨1, ![⟨P0, P0_isPrime⟩, ⟨maximalIdeal CounterRing, (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩],
        fun i => by fin_cases i; exact P0_lt_maximalIdeal⟩
    exact Order.LTSeries.length_le_krullDim l

lemma charP_residueField : CharP (ResidueField CounterRing) 2 := by
  refine ⟨fun n => ?_⟩
  have hcast : (n : ResidueField CounterRing) = Ideal.Quotient.mk (maximalIdeal CounterRing) (n : CounterRing) := by
    rw [map_natCast]
  rw [hcast, Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal_iff, natCast_fst,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast, ZMod.natCast_zmod_eq_zero_iff_dvd]

lemma height_two_eq_one : (Ideal.span {(2 : CounterRing)}).height = 1 := by
  have hmin : (Ideal.span {(2 : CounterRing)}).minimalPrimes = {maximalIdeal CounterRing} := by
    ext P
    simp only [Ideal.minimalPrimes, Set.mem_setOf_eq, Set.mem_singleton_iff, Minimal]
    constructor
    · rintro ⟨⟨hP, h2P⟩, _⟩
      rcases prime_eq_P0_or_maximalIdeal P hP with rfl | rfl
      · exfalso
        have h2 : (2 : CounterRing) ∈ P0 := h2P (Ideal.mem_span_singleton_self 2)
        simp [P0, fstHom] at h2
      · rfl
    · rintro rfl
      refine ⟨⟨(IsLocalRing.maximalIdeal.isMaximal _).isPrime, Ideal.span_singleton_le_iff_mem _ |>.mpr ?_⟩, ?_⟩
      · rw [mem_maximalIdeal_iff, two_fst, maximalIdeal_Z2_eq]
        exact Ideal.mem_span_singleton_self 2
      · rintro Q ⟨hQ, h2Q⟩ _
        rcases prime_eq_P0_or_maximalIdeal Q hQ with rfl | rfl
        · exfalso
          have h2 : (2 : CounterRing) ∈ P0 := h2Q (Ideal.mem_span_singleton_self 2)
          simp [P0, fstHom] at h2
        · exact le_refl _
  simp only [Ideal.height, hmin, Set.mem_singleton_iff, iInf_iInf_eq_left]
  rw [Ideal.primeHeight]
  apply le_antisymm
  · have hle := Order.height_le_krullDim (⟨maximalIdeal CounterRing,
      (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩ : PrimeSpectrum CounterRing)
    rw [← ringKrullDim, krullDim_eq_one] at hle
    exact_mod_cast hle
  · let l : LTSeries (PrimeSpectrum CounterRing) :=
      ⟨1, ![⟨P0, P0_isPrime⟩, ⟨maximalIdeal CounterRing, (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩],
        fun i => by fin_cases i; exact P0_lt_maximalIdeal⟩
    exact Order.length_le_height (p := l) le_rfl

lemma not_isNoetherianRing : ¬ IsNoetherianRing CounterRing := by
  intro hnoeth
  let I : ℕ → Ideal CounterRing := fun k =>
    { carrier := {x | x.fst = 0 ∧ ∀ i ≥ k, x.snd i = 0}
      add_mem' := fun {x y} hx hy => ⟨by simp [hx.1, hy.1], fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩
      zero_mem' := ⟨rfl, fun _ _ => rfl⟩
      smul_mem' := fun r x hx => ⟨by simp [hx.1], fun i hi => by
        change PadicInt.toZMod r.fst * x.snd i + PadicInt.toZMod x.fst * r.snd i = 0
        simp [hx.1, hx.2 i hi]⟩ }
  have hmono : Monotone I := fun k₁ k₂ hle x hx => ⟨hx.1, fun i hi => hx.2 i (hle.trans hi)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth ⟨I, hmono⟩
  have heq : I N = I (N + 1) := hN (N + 1) (Nat.le_succ N)
  let eN : CounterRing := ⟨0, fun i => if i = N then 1 else 0⟩
  have hmem1 : eN ∈ I (N + 1) := ⟨rfl, fun i hi => if_neg (by omega)⟩
  rw [← heq] at hmem1
  have h1 : eN.snd N = 0 := hmem1.2 N (le_refl N)
  simp [eN] at h1

def mvPowerSeries_fin0_ringEquiv (C : Type) [CommRing C] :
    MvPowerSeries (Fin 0) C ≃+* C where
  toFun f := MvPowerSeries.constantCoeff (Fin 0) C f
  invFun c := MvPowerSeries.C (Fin 0) C c
  left_inv f := by
    ext d
    have hd : d = 0 := by ext i; exact Fin.elim0 i
    subst hd
    exact MvPowerSeries.coeff_zero_C (R := C) (MvPowerSeries.constantCoeff (Fin 0) C f)
  right_inv c := by simp [MvPowerSeries.constantCoeff_C]
  map_mul' f g := map_mul (MvPowerSeries.constantCoeff (Fin 0) C) f g
  map_add' f g := map_add (MvPowerSeries.constantCoeff (Fin 0) C) f g

end

end FATE_X_82_Counterexample

/-- Formal disproof of `FATE-X_82`: the statement omits `[IsNoetherianRing A]`,
    allowing `A = ℤ_[2] ⋉ (ℕ → ZMod 2)`, which satisfies all hypotheses for `d = 1, p = 2`
    yet cannot be finite over any DVR `B ≃+* MvPowerSeries (Fin 0) C`. -/
theorem subring_iso_mvPowerSeries_over_DVR_false :
    ¬ (∀ (d : ℕ) (A : Type) [CommRing A] [IsLocalRing A]
      [IsAdicComplete (maximalIdeal A) A] (_ : ringKrullDim A = d) (p : ℕ) [Fact p.Prime]
      [CharZero A] [CharP (ResidueField A) p] (_ : (Ideal.span {(p : A)}).height = 1),
      ∃ B : Subring A, Module.Finite B A ∧
      ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C), IsDiscreteValuationRing C ∧
      Nonempty (B ≃+* MvPowerSeries (Fin (d - 1)) C)) := by
  intro h
  haveI : CharP (ResidueField FATE_X_82_Counterexample.CounterRing) 2 :=
    FATE_X_82_Counterexample.charP_residueField
  obtain ⟨B, hfin, C, _, _, hDVR, ⟨e⟩⟩ :=
    h 1 FATE_X_82_Counterexample.CounterRing FATE_X_82_Counterexample.krullDim_eq_one 2
      FATE_X_82_Counterexample.height_two_eq_one
  let eC : B ≃+* C := e.trans (FATE_X_82_Counterexample.mvPowerSeries_fin0_ringEquiv C)
  haveI : IsNoetherianRing C := inferInstance
  haveI : IsNoetherianRing B := isNoetherianRing_of_ringEquiv C eC.symm
  haveI : IsNoetherian B FATE_X_82_Counterexample.CounterRing :=
    isNoetherian_of_isNoetherianRing_of_finite B FATE_X_82_Counterexample.CounterRing
  have hA_noeth : IsNoetherianRing FATE_X_82_Counterexample.CounterRing := by
    rw [isNoetherianRing_iff, isNoetherian_iff']
    let f : ((· > ·) : Ideal FATE_X_82_Counterexample.CounterRing → Ideal FATE_X_82_Counterexample.CounterRing → Prop) →r
        ((· > ·) : Submodule B FATE_X_82_Counterexample.CounterRing → Submodule B FATE_X_82_Counterexample.CounterRing → Prop) :=
      { toFun := fun I => I.restrictScalars B
        map_rel' := fun {I J} h => lt_of_le_of_ne (fun x hx => h.le hx) fun heq =>
          h.ne (by ext x; exact iff_of_eq (congrFun (congrArg SetLike.coe heq) x)) }
    exact ⟨RelHomClass.wellFounded f (isNoetherian_iff'.mp inferInstance).wf⟩
  exact FATE_X_82_Counterexample.not_isNoetherianRing hA_noeth

#print axioms subring_iso_mvPowerSeries_over_DVR_false
