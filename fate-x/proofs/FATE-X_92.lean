import Mathlib

/--
\(a_n = 2n+1\) if \(n \le k\) else \(a_n = n + k + 1\), for some \(k \in \mathbb{N} \{+\infty\}\).
-/
def a (k : ℕ∞) (n : ℕ) :=
  if h : n ≤ k then 2 * n + 1
  else n + WithTop.untop k (by rintro rfl; exact h le_top) + 1

noncomputable section DimSeq

open Order

/-! ### Module 0: Arithmetic of `a k n` -/

private lemma a_top (n : ℕ) : a ⊤ n = 2 * n + 1 := by
  simp [a]

private lemma a_coe (k n : ℕ) : a (k : ℕ∞) n = n + min n k + 1 := by
  unfold a
  by_cases h : (n : ℕ∞) ≤ (k : ℕ∞)
  · have h' : n ≤ k := Nat.cast_le.mp h
    simp only [h, ↓reduceDIte, min_eq_left h']
    omega
  · have h' : k < n := by
      have : ¬ n ≤ k := fun hle => h (Nat.cast_le.mpr hle)
      omega
    simp only [h, ↓reduceDIte, min_eq_right (le_of_lt h')]
    rfl

private lemma a_mono {k₁ k₂ : ℕ∞} (hk : k₁ ≤ k₂) (n : ℕ) : a k₁ n ≤ a k₂ n := by
  cases k₁ with
  | top =>
    have : k₂ = ⊤ := top_unique hk
    subst this; exact le_rfl
  | coe m₁ =>
    cases k₂ with
    | top =>
      rw [a_coe, a_top]
      have : min n m₁ ≤ n := min_le_left n m₁
      omega
    | coe m₂ =>
      have hm : m₁ ≤ m₂ := Nat.cast_le.mp hk
      rw [a_coe, a_coe]
      have : min n m₁ ≤ min n m₂ := min_le_min le_rfl hm
      omega

private lemma a_coe_eq_min (k : ℕ∞) (n : ℕ) :
    ((a k n : ℕ) : ℕ∞) = min ((2 * n + 1 : ℕ) : ℕ∞) ((n : ℕ∞) + k + 1) := by
  cases k with
  | top =>
    rw [a_top]
    simp
  | coe m =>
    rw [a_coe]
    have hnat : n + min n m + 1 = min (2 * n + 1) (n + m + 1) := by
      rcases le_total n m with h | h
      · rw [min_eq_left h, min_eq_left (by omega)]
        omega
      · rw [min_eq_right h, min_eq_right (by omega)]
    calc ((n + min n m + 1 : ℕ) : ℕ∞)
        = ((min (2 * n + 1) (n + m + 1) : ℕ) : ℕ∞) := by rw [hnat]
      _ = min ((2 * n + 1 : ℕ) : ℕ∞) ((n : ℕ∞) + (m : ℕ∞) + 1) := by
          push_cast; rfl

private lemma a_ge_add_one (k : ℕ∞) (n : ℕ) : n + 1 ≤ a k n := by
  cases k with
  | top => rw [a_top]; omega
  | coe m => rw [a_coe]; omega

private lemma eq_of_a_eq_two_mul_add_one {k : ℕ∞} {m : ℕ} (hle : k ≤ m)
    (hge : 2 * m + 1 ≤ a k m) : k = m := by
  cases k with
  | top => exact False.elim (not_le_of_gt (WithTop.coe_lt_top m) hle)
  | coe r =>
    have hr : r ≤ m := Nat.cast_le.mp hle
    rw [a_coe, min_eq_right hr] at hge
    have : r = m := by omega
    rw [this]

/-! ### Module 1: Finite Transcendence Degree Bound (Flat `Subfield L` Steinitz Exchange) -/

private def adjSF {L : Type*} [Field L] (F : Subfield L) (s : Set L) : Subfield L :=
  Subfield.closure ((F : Set L) ∪ s)

private lemma le_adjSF {L : Type*} [Field L] (F : Subfield L) (s : Set L) : F ≤ adjSF F s :=
  fun _ hx => Subfield.subset_closure (Or.inl hx)

private lemma subset_adjSF {L : Type*} [Field L] (F : Subfield L) (s : Set L) :
    s ⊆ (adjSF F s : Set L) :=
  fun _ hx => Subfield.subset_closure (Or.inr hx)

private lemma adjSF_empty {L : Type*} [Field L] (F : Subfield L) : adjSF F ∅ = F := by
  simp [adjSF]

private lemma adjSF_mono {L : Type*} [Field L] {F₁ F₂ : Subfield L} (hF : F₁ ≤ F₂)
    {s₁ s₂ : Set L} (hs : s₁ ⊆ s₂) : adjSF F₁ s₁ ≤ adjSF F₂ s₂ :=
  Subfield.closure_mono (Set.union_subset_union hF hs)

private lemma adjSF_adjSF {L : Type*} [Field L] (F : Subfield L) (s₁ s₂ : Set L) :
    adjSF (adjSF F s₁) s₂ = adjSF F (s₁ ∪ s₂) := by
  apply le_antisymm
  · rw [adjSF, Subfield.closure_le]
    rintro x (hx | hx)
    · exact adjSF_mono le_rfl Set.subset_union_left hx
    · exact subset_adjSF F (s₁ ∪ s₂) (Or.inr hx)
  · rw [adjSF, Subfield.closure_le]
    rintro x (hx | hx | hx)
    · exact le_adjSF _ _ (le_adjSF _ _ hx)
    · exact le_adjSF _ _ (subset_adjSF _ _ hx)
    · exact subset_adjSF _ _ hx

private lemma eval₂_mem_adjSF_singleton {L : Type*} [Field L] (F : Subfield L)
    (a : L) (p : Polynomial F) :
    Polynomial.aeval a p ∈ adjSF F {a} := by
  have ha : a ∈ adjSF F {a} := subset_adjSF F {a} (Set.mem_singleton a)
  induction p using Polynomial.induction_on' with
  | h_add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | h_monomial d c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (le_adjSF F {a} c.2) (pow_mem ha d)

private lemma mem_adjSF_singleton_iff {L : Type*} [Field L] (F : Subfield L) (a x : L) :
    x ∈ adjSF F {a} ↔
      ∃ p q : Polynomial F, Polynomial.aeval a q ≠ 0 ∧ x * Polynomial.aeval a q = Polynomial.aeval a p := by
  constructor
  · intro hx
    let S : Subfield L :=
      { carrier := {y : L | ∃ p q : Polynomial F, Polynomial.aeval a q ≠ 0 ∧
          y * Polynomial.aeval a q = Polynomial.aeval a p}
        mul_mem' := by
          rintro y₁ y₂ ⟨p₁, q₁, hq₁, hy₁⟩ ⟨p₂, q₂, hq₂, hy₂⟩
          refine ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
          simp only [map_mul]
          calc (y₁ * y₂) * (Polynomial.aeval a q₁ * Polynomial.aeval a q₂)
              = (y₁ * Polynomial.aeval a q₁) * (y₂ * Polynomial.aeval a q₂) := by ring
            _ = Polynomial.aeval a p₁ * Polynomial.aeval a p₂ := by rw [hy₁, hy₂]
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := by
          rintro y₁ y₂ ⟨p₁, q₁, hq₁, hy₁⟩ ⟨p₂, q₂, hq₂, hy₂⟩
          refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
          simp only [map_add, map_mul]
          calc (y₁ + y₂) * (Polynomial.aeval a q₁ * Polynomial.aeval a q₂)
              = (y₁ * Polynomial.aeval a q₁) * Polynomial.aeval a q₂ +
                (y₂ * Polynomial.aeval a q₂) * Polynomial.aeval a q₁ := by ring
            _ = Polynomial.aeval a p₁ * Polynomial.aeval a q₂ +
                Polynomial.aeval a p₂ * Polynomial.aeval a q₁ := by rw [hy₁, hy₂]
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        neg_mem' := by
          rintro y ⟨p, q, hq, hy⟩
          refine ⟨-p, q, hq, ?_⟩
          simp [← hy]
        inv_mem' := by
          rintro y ⟨p, q, hq, hy⟩
          by_cases hp : Polynomial.aeval a p = 0
          · have hy0 : y = 0 := (mul_eq_zero.mp (hy.trans hp)).resolve_right hq
            refine ⟨0, 1, by simp, by simp [hy0]⟩
          · refine ⟨q, p, hp, ?_⟩
            have hy0 : y ≠ 0 := fun h0 => hp (by rw [← hy, h0, zero_mul])
            rw [← hy]; field_simp [hy0] }
    have hle : adjSF F {a} ≤ S := by
      rw [adjSF, Subfield.closure_le]
      rintro y (hy | rfl)
      · exact ⟨Polynomial.C ⟨y, hy⟩, 1, by simp, by simp; rfl⟩
      · exact ⟨Polynomial.X, 1, by simp, by simp⟩
    exact hle hx
  · rintro ⟨p, q, hq, hxy⟩
    rw [eq_div_of_mul_eq hq hxy]
    exact div_mem (eval₂_mem_adjSF_singleton F a p) (eval₂_mem_adjSF_singleton F a q)

private lemma isAlgebraic_of_le_subfield {L : Type*} [Field L] {F₁ F₂ : Subfield L}
    (hle : F₁ ≤ F₂) {x : L} (hx : IsAlgebraic F₁ x) : IsAlgebraic F₂ x := by
  obtain ⟨P, hP0, hPx⟩ := hx
  let incl : F₁ →+* F₂ := Subfield.inclusion hle
  have hinj : Function.Injective incl := fun u v huv =>
    Subtype.ext (show (u : L) = (v : L) from congrArg (Subtype.val : F₂ → L) huv)
  refine ⟨P.map incl, fun h0 => hP0 (Polynomial.map_injective incl hinj (by simpa using h0)), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hPx

private lemma isAlgebraic_exchange_sf {L : Type*} [Field L] (F : Subfield L)
    {a b : L} (hb : IsAlgebraic (adjSF F {a}) b) (hnot : ¬ IsAlgebraic F b) :
    IsAlgebraic (adjSF F {b}) a := by
  classical
  obtain ⟨P, hP0, hPb⟩ := hb
  have hrep : ∀ i : ℕ, ∃ p q : Polynomial F,
      Polynomial.aeval a q ≠ 0 ∧ ((P.coeff i : adjSF F {a}) : L) * Polynomial.aeval a q = Polynomial.aeval a p :=
    fun i => (mem_adjSF_singleton_iff F a ((P.coeff i : adjSF F {a}) : L)).mp (P.coeff i).2
  choose p q hq_ne hpq using hrep
  let R : ℕ → Polynomial F := fun i => p i * ∏ j ∈ P.support.erase i, q j
  have hsum_zero : ∑ i ∈ P.support, Polynomial.aeval a (R i) * b ^ i = 0 := by
    have hPb' : ∑ i ∈ P.support, ((P.coeff i : adjSF F {a}) : L) * b ^ i = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hPb
      have hsub : P.support ⊆ Finset.range (P.natDegree + 1) := fun i hi =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
      rw [← Finset.sum_subset hsub] at hPb
      · exact hPb
      · intro i _ hi
        have : P.coeff i = 0 := Polynomial.not_mem_support_iff.mp hi
        simp [this]
    have hmul0 : Polynomial.aeval a (∏ j ∈ P.support, q j) *
        ∑ i ∈ P.support, ((P.coeff i : adjSF F {a}) : L) * b ^ i = 0 := by rw [hPb', mul_zero]
    rw [Finset.mul_sum] at hmul0
    rw [← hmul0]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsplit : (∏ j ∈ P.support, q j) = q i * ∏ j ∈ P.support.erase i, q j :=
      (Finset.mul_prod_erase P.support q hi).symm
    dsimp [R]
    rw [hsplit, map_mul, map_mul]
    calc Polynomial.aeval a (p i) * Polynomial.aeval a (∏ j ∈ P.support.erase i, q j) * b ^ i
        = (((P.coeff i : adjSF F {a}) : L) * Polynomial.aeval a (q i)) *
          Polynomial.aeval a (∏ j ∈ P.support.erase i, q j) * b ^ i := by rw [hpq i]
      _ = Polynomial.aeval a (q i) * Polynomial.aeval a (∏ j ∈ P.support.erase i, q j) *
          (((P.coeff i : adjSF F {a}) : L) * b ^ i) := by ring
  let bF : adjSF F {b} := ⟨b, subset_adjSF F {b} (Set.mem_singleton b)⟩
  let incl : F →+* adjSF F {b} := Subfield.inclusion (le_adjSF F {b})
  let G : Polynomial (adjSF F {b}) :=
    ∑ i ∈ P.support, (R i).map incl * Polynomial.C (bF ^ i)
  have hGa : Polynomial.aeval a G = 0 := by
    dsimp [G]
    rw [map_sum]
    convert hsum_zero using 2 with i _
    rw [map_mul, Polynomial.aeval_C]
    have hmap : Polynomial.aeval a ((R i).map incl) = Polynomial.aeval a (R i) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
    rw [hmap]; rfl
  have hG_ne : G ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
    have hpi₀_ne : Polynomial.aeval a (p i₀) ≠ 0 := by
      rw [← hpq i₀]
      have hci₀ : ((P.coeff i₀ : adjSF F {a}) : L) ≠ 0 := fun h0 =>
        Polynomial.mem_support_iff.mp hi₀ (Subtype.ext h0)
      exact mul_ne_zero hci₀ (hq_ne i₀)
    have hRi₀_ne : R i₀ ≠ 0 := by
      intro hR0
      have h1 : Polynomial.aeval a (R i₀) = 0 := by rw [hR0, map_zero]
      dsimp [R] at h1
      rw [map_mul, map_prod] at h1
      have hprod_ne : ∏ j ∈ P.support.erase i₀, Polynomial.aeval a (q j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => hq_ne j
      exact hpi₀_ne ((mul_eq_zero.mp h1).resolve_right hprod_ne)
    obtain ⟨d, hd⟩ : (R i₀).support.Nonempty := Polynomial.support_nonempty.mpr hRi₀_ne
    have hRd_ne : (R i₀).coeff d ≠ 0 := Polynomial.mem_support_iff.mp hd
    intro hG0
    have hcoeff0 : ((G.coeff d : adjSF F {b}) : L) = 0 := by rw [hG0]; simp
    let H : Polynomial F := ∑ i ∈ P.support, Polynomial.C ((R i).coeff d) * Polynomial.X ^ i
    have hH_ne : H ≠ 0 := by
      intro hH0
      have hci : H.coeff i₀ = 0 := by rw [hH0]; simp
      dsimp [H] at hci
      rw [Polynomial.finset_sum_coeff] at hci
      have hterm : ∑ i ∈ P.support, (Polynomial.C ((R i).coeff d) * Polynomial.X ^ i).coeff i₀ =
          (R i₀).coeff d := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hji; simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hji]
        · intro hni; exact False.elim (hni hi₀)
      rw [hterm] at hci
      exact hRd_ne hci
    have hHb : Polynomial.aeval b H = 0 := by
      have hGcoeff : ((G.coeff d : adjSF F {b}) : L) = Polynomial.aeval b H := by
        dsimp [G, H]
        rw [Polynomial.finset_sum_coeff, map_sum]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, map_mul, Polynomial.aeval_C, map_pow]
        simp only [bF, incl, Polynomial.aeval_X]; rfl
      rw [← hGcoeff]
      exact hcoeff0
    exact hnot ⟨H, hH_ne, hHb⟩
  exact ⟨G, hG_ne, hGa⟩

private lemma algebraicIndependent_tail_adjSF {L : Type*} [Field L] (F : Subfield L)
    {m : ℕ} (w : Fin (m + 1) → L) (hw : AlgebraicIndependent F w) :
    AlgebraicIndependent (adjSF F {w 0}) (fun i : Fin m => w i.succ) := by
  classical
  let K0 : Subfield L := adjSF F {w 0}
  change AlgebraicIndependent K0 (fun i : Fin m => w i.succ)
  rw [algebraicIndependent_iff]
  intro (P : MvPolynomial (Fin m) K0) hP
  have hrep : ∀ d : Fin m →₀ ℕ, ∃ p q : Polynomial F,
      Polynomial.aeval (w 0) q ≠ 0 ∧
      ((P.coeff d : K0) : L) * Polynomial.aeval (w 0) q = Polynomial.aeval (w 0) p :=
    fun d => (mem_adjSF_singleton_iff F (w 0) ((P.coeff d : K0) : L)).mp (P.coeff d).2
  choose p q hq_ne hpq using hrep
  let Qden : Polynomial F := ∏ d ∈ P.support, q d
  let R : (Fin m →₀ ℕ) → Polynomial F := fun d => p d * ∏ e ∈ P.support.erase d, q e
  let liftX0 : Polynomial F →+* MvPolynomial (Fin (m + 1)) F :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  let liftTail : MvPolynomial (Fin m) F →+* MvPolynomial (Fin (m + 1)) F :=
    (MvPolynomial.rename Fin.succ).toRingHom
  let Fpoly : MvPolynomial (Fin (m + 1)) F :=
    ∑ d ∈ P.support, liftX0 (R d) * liftTail (MvPolynomial.monomial d 1)
  have hF_eval : MvPolynomial.aeval w Fpoly = 0 := by
    have hP_sum : ∑ d ∈ P.support, ((P.coeff d : K0) : L) *
        (d.prod fun i k => w i.succ ^ k) = 0 := by
      have := hP
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at this
      simpa only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] using this
    have hmul : Polynomial.aeval (w 0) Qden *
        ∑ d ∈ P.support, ((P.coeff d : K0) : L) * (d.prod fun i k => w i.succ ^ k) = 0 := by
      rw [hP_sum, mul_zero]
    rw [Finset.mul_sum] at hmul
    dsimp [Fpoly]
    rw [map_sum, ← hmul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [map_mul]
    have hlift0 : ∀ g : Polynomial F, MvPolynomial.aeval w (liftX0 g) = Polynomial.aeval (w 0) g := by
      intro g
      induction g using Polynomial.induction_on' with
      | h_add g₁ g₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | h_monomial n c => simp [liftX0, Polynomial.eval₂_monomial]
    have hliftT : MvPolynomial.aeval w (liftTail (MvPolynomial.monomial d 1)) =
        d.prod fun i k => w i.succ ^ k := by
      simp [liftTail, MvPolynomial.aeval_rename, MvPolynomial.aeval_monomial]
    rw [hlift0, hliftT]
    have hsplit : Qden = q d * ∏ e ∈ P.support.erase d, q e :=
      (Finset.mul_prod_erase P.support q hd).symm
    dsimp [R]
    rw [hsplit, map_mul, map_mul]
    calc Polynomial.aeval (w 0) (p d) * Polynomial.aeval (w 0) (∏ e ∈ P.support.erase d, q e) *
          (d.prod fun i k => w i.succ ^ k)
        = (((P.coeff d : K0) : L) * Polynomial.aeval (w 0) (q d)) *
          Polynomial.aeval (w 0) (∏ e ∈ P.support.erase d, q e) *
          (d.prod fun i k => w i.succ ^ k) := by rw [hpq d]
      _ = Polynomial.aeval (w 0) (q d) * Polynomial.aeval (w 0) (∏ e ∈ P.support.erase d, q e) *
          (((P.coeff d : K0) : L) * (d.prod fun i k => w i.succ ^ k)) := by ring
  have hF0 : Fpoly = 0 := (algebraicIndependent_iff.mp hw) Fpoly hF_eval
  by_contra hP0
  obtain ⟨d₀, hd₀⟩ : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
  have hRd₀_ne : R d₀ ≠ 0 := by
    intro hR0
    have h1 : Polynomial.aeval (w 0) (R d₀) = 0 := by rw [hR0, map_zero]
    dsimp [R] at h1
    rw [map_mul, map_prod] at h1
    have hprod_ne : ∏ e ∈ P.support.erase d₀, Polynomial.aeval (w 0) (q e) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun e _ => hq_ne e
    have hp0 : Polynomial.aeval (w 0) (p d₀) = 0 := (mul_eq_zero.mp h1).resolve_right hprod_ne
    rw [← hpq d₀] at hp0
    have hcd : ((P.coeff d₀ : K0) : L) ≠ 0 := fun h0 =>
      (MvPolynomial.mem_support_iff.mp hd₀) (Subtype.ext h0)
    exact hcd ((mul_eq_zero.mp hp0).resolve_right (hq_ne d₀))
  obtain ⟨n₀, hn₀⟩ : (R d₀).support.Nonempty := Polynomial.support_nonempty.mpr hRd₀_ne
  have hRn₀_ne : (R d₀).coeff n₀ ≠ 0 := Polynomial.mem_support_iff.mp hn₀
  let exp0 : Fin (m + 1) →₀ ℕ := Finsupp.single 0 n₀ + d₀.mapDomain Fin.succ
  have hcoeffF : Fpoly.coeff exp0 = 0 := by rw [hF0]; simp
  have hcalcF : Fpoly.coeff exp0 = (R d₀).coeff n₀ := by
    dsimp [Fpoly]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ d : Fin m →₀ ℕ,
        (liftX0 (R d) * liftTail (MvPolynomial.monomial d 1)).coeff exp0 =
        if d = d₀ then (R d).coeff n₀ else 0 := by
      intro d
      have hmul_mon : liftX0 (R d) * liftTail (MvPolynomial.monomial d 1) =
          ∑ k ∈ (R d).support, MvPolynomial.monomial
            (Finsupp.single 0 k + d.mapDomain Fin.succ) ((R d).coeff k) := by
        have hRd_sum : liftX0 (R d) =
            ∑ k ∈ (R d).support, MvPolynomial.monomial (Finsupp.single 0 k) ((R d).coeff k) := by
          conv_lhs => rw [(R d).as_sum_support_C_mul_X_pow]
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [liftX0, MvPolynomial.monomial_eq, Finsupp.prod_single_index]
        have htail : liftTail (MvPolynomial.monomial d 1) =
            MvPolynomial.monomial (d.mapDomain Fin.succ) 1 := by
          simp [liftTail, MvPolynomial.rename_monomial]
        rw [hRd_sum, htail, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [MvPolynomial.monomial_mul, mul_one]
      rw [hmul_mon, MvPolynomial.coeff_sum]
      split_ifs with hdd
      · subst hdd
        rw [Finset.sum_eq_single n₀]
        · simp [exp0]
        · intro k _ hkn
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          have h0 := Finsupp.ext_iff.mp heq 0
          simp [exp0, Finsupp.mapDomain_notin_range] at h0
          exact hkn h0
        · intro hn; exact False.elim (hn hn₀)
      · refine Finset.sum_eq_zero fun k _ => ?_
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        apply hdd
        ext i
        have hi := Finsupp.ext_iff.mp heq i.succ
        simp only [exp0, Finsupp.add_apply, Finsupp.single_apply, Ne.symm (Fin.succ_ne_zero i),
          ↓reduceIte, zero_add, Finsupp.mapDomain_apply (Fin.succ_injective m)] at hi
        exact hi
    simp only [hterm]
    rw [Finset.sum_ite_eq' P.support d₀, if_pos hd₀]
  rw [hcalcF] at hcoeffF
  exact hRn₀_ne hcoeffF

private lemma isAlgebraic_trans_sf {L : Type*} [Field L] {F₁ F₂ : Subfield L}
    (hle : F₁ ≤ F₂) (h12 : ∀ y : F₂, IsAlgebraic F₁ (y : L))
    {x : L} (hx : IsAlgebraic F₂ x) : IsAlgebraic F₁ x := by
  letI : Algebra F₁ F₂ := (Subfield.inclusion hle).toAlgebra
  haveI : IsScalarTower F₁ F₂ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral F₁ F₂ := ⟨fun y => by
    rw [← isAlgebraic_iff_isIntegral]
    obtain ⟨P, hP0, hPy⟩ := h12 y
    refine ⟨P, hP0, ?_⟩
    apply Subtype.ext
    rw [Polynomial.aeval_def] at hPy
    change algebraMap F₂ L (Polynomial.eval₂ (algebraMap F₁ F₂) y P) = 0
    have hhom : ∀ q : Polynomial F₁, algebraMap F₂ L (Polynomial.eval₂ (algebraMap F₁ F₂) y q) =
        Polynomial.eval₂ (algebraMap F₁ L) (y : L) q := by
      intro q
      induction q using Polynomial.induction_on' with
      | h_add q₁ q₂ h₁ h₂ => rw [Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, h₁, h₂]
      | h_monomial d c => rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]; rfl
    rw [hhom]
    exact hPy⟩
  exact isAlgebraic_iff_isIntegral.mpr
    (isIntegral_trans (R := F₁) (A := F₂) x (isAlgebraic_iff_isIntegral.mp hx))

private lemma exchange_step_sf {L : Type*} [Field L] (F : Subfield L)
    {m : ℕ} (s : Finset L) (w : Fin (m + 1) → L) (hw : AlgebraicIndependent F w)
    (halg : ∀ i : Fin (m + 1), IsAlgebraic (adjSF F (s : Set L)) (w i)) :
    ∃ s' : Finset L, s'.card + 1 = s.card ∧
      ∀ i : Fin m, IsAlgebraic (adjSF (adjSF F {w 0}) (s' : Set L)) (w i.succ) := by
  classical
  have hw0_not_alg : ¬ IsAlgebraic F (w 0) := fun h => by
    obtain ⟨p, hp0, hpe⟩ := h
    let f0 : MvPolynomial (Fin (m + 1)) F := Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) p
    have hmv : MvPolynomial.aeval w f0 = 0 := by
      have hcomm : ∀ g : Polynomial F,
          MvPolynomial.aeval w (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) g) =
          Polynomial.aeval (w 0) g := by
        intro g
        induction g using Polynomial.induction_on' with
        | h_add g₁ g₂ h₁ h₂ => simp [Polynomial.eval₂_add, h₁, h₂]
        | h_monomial d c => simp [Polynomial.eval₂_monomial]
      rw [hcomm]; exact hpe
    have hzero : f0 = 0 := (algebraicIndependent_iff.mp hw) f0 hmv
    obtain ⟨d, hd⟩ : p.support.Nonempty := Polynomial.support_nonempty.mpr hp0
    have hc0 : f0.coeff (Finsupp.single 0 d) = 0 := by rw [hzero]; simp
    have hcalc : f0.coeff (Finsupp.single 0 d) = p.coeff d := by
      have hsum : f0 =
          ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 k) (p.coeff k) := by
        dsimp [f0]
        conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
        rw [Polynomial.eval₂_finset_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
          MvPolynomial.monomial_eq, Finsupp.prod_single_index]
      rw [hsum, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
      · simp
      · intro k _ hkd
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        exact hkd (by simpa using Finsupp.ext_iff.mp heq 0)
      · intro hnd; exact False.elim (hnd hd)
    rw [hcalc] at hc0
    exact Polynomial.mem_support_iff.mp hd hc0
  let S : Finset (Finset L) :=
    s.powerset.filter (fun t => IsAlgebraic (adjSF F (t : Set L)) (w 0))
  have hS_ne : S.Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl s), halg 0⟩⟩
  obtain ⟨t, htS, ht_min⟩ := Finset.exists_min_image S Finset.card hS_ne
  have hts : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp htS).1
  have ht_alg : IsAlgebraic (adjSF F (t : Set L)) (w 0) := (Finset.mem_filter.mp htS).2
  have ht_ne : t.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    rw [Finset.coe_empty, adjSF_empty] at ht_alg
    exact hw0_not_alg ht_alg
  obtain ⟨a₀, ha₀t⟩ := ht_ne
  have ha₀s : a₀ ∈ s := hts ha₀t
  let t' : Finset L := t.erase a₀
  have ht'_not_alg : ¬ IsAlgebraic (adjSF F (t' : Set L)) (w 0) := by
    intro halg'
    have ht'S : t' ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a₀ t).trans hts), halg'⟩
    have hle := ht_min t' ht'S
    have hlt : t'.card < t.card := Finset.card_erase_lt_of_mem ha₀t
    omega
  have ht_eq : adjSF F (t : Set L) = adjSF (adjSF F (t' : Set L)) {a₀} := by
    rw [adjSF_adjSF]
    congr 1
    ext x
    simp only [Finset.mem_coe, Set.mem_union, Set.mem_singleton_iff, t', Finset.mem_erase]
    constructor
    · intro hx
      by_cases hxa : x = a₀
      · exact Or.inr hxa
      · exact Or.inl ⟨hxa, hx⟩
    · rintro (⟨_, hx⟩ | rfl)
      · exact hx
      · exact ha₀t
  rw [ht_eq] at ht_alg
  have ha₀_alg_tw : IsAlgebraic (adjSF (adjSF F (t' : Set L)) {w 0}) a₀ :=
    isAlgebraic_exchange_sf (adjSF F (t' : Set L)) ht_alg ht'_not_alg
  let E' : Subfield L := adjSF (adjSF F {w 0}) ((s.erase a₀) : Set L)
  have htw_le : adjSF (adjSF F (t' : Set L)) {w 0} ≤ E' := by
    rw [adjSF_adjSF]
    dsimp [E']
    rw [adjSF_adjSF]
    refine adjSF_mono le_rfl ?_
    rintro x (hx | rfl)
    · right
      have hxe := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxe.1, hts hxe.2⟩)
    · left; exact Set.mem_singleton (w 0)
  have ha₀_alg_E' : IsAlgebraic E' a₀ := isAlgebraic_of_le_subfield htw_le ha₀_alg_tw
  have hs_le : adjSF F (s : Set L) ≤ adjSF E' {a₀} := by
    dsimp [E']
    rw [adjSF_adjSF, adjSF_adjSF]
    refine adjSF_mono le_rfl ?_
    intro x hx
    by_cases hxa : x = a₀
    · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr hxa))
    · exact Or.inr (Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxa, Finset.mem_coe.mp hx⟩)))
  have hE'a₀_alg : ∀ y : adjSF E' {a₀}, IsAlgebraic E' (y : L) := by
    intro y
    have hle : adjSF E' {a₀} ≤ (algebraicClosure E' L).toSubfield := by
      rw [adjSF, Subfield.closure_le]
      rintro z (hz | rfl)
      · exact (mem_algebraicClosure_iff).mpr
          ⟨Polynomial.X - Polynomial.C ⟨z, hz⟩, Polynomial.X_sub_C_ne_zero _,
            by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self z⟩
      · exact (mem_algebraicClosure_iff).mpr ha₀_alg_E'
    exact (mem_algebraicClosure_iff).mp (hle y.2)
  refine ⟨s.erase a₀, Finset.card_erase_add_one ha₀s, fun i => ?_⟩
  exact isAlgebraic_trans_sf (le_adjSF E' {a₀}) hE'a₀_alg
    (isAlgebraic_of_le_subfield hs_le (halg i.succ))

private lemma algebraicIndependent_card_le_sf {m : ℕ} :
    ∀ {L : Type*} [Field L] (F : Subfield L) (s : Finset L) (w : Fin m → L),
      AlgebraicIndependent F w →
      (∀ i : Fin m, IsAlgebraic (adjSF F (s : Set L)) (w i)) →
      m ≤ s.card := by
  induction m with
  | zero => intro _ _ _ _ _ _ _; exact Nat.zero_le _
  | succ m ih =>
    intro L _ F s w hw halg
    obtain ⟨s', hs_card, htail_alg⟩ := exchange_step_sf F s w hw halg
    have htail_indep := algebraicIndependent_tail_adjSF F w hw
    have hm_le := ih (adjSF F {w 0}) s' (fun i => w i.succ) htail_indep htail_alg
    omega

private lemma algebraicIndependent_card_le_of_gen
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (s : Finset L) (hgen : adjSF (algebraMap K L).fieldRange (s : Set L) = ⊤)
    {m : ℕ} (w : Fin m → L) (hw : AlgebraicIndependent K w) :
    m ≤ s.card := by
  let F : Subfield L := (algebraMap K L).fieldRange
  have hwF : AlgebraicIndependent F w := by
    rw [algebraicIndependent_iff]
    intro P hP
    let e : K ≃+* F := RingEquiv.ofBijective (algebraMap K L).rangeRestrict
      ⟨fun x y h => (algebraMap K L).injective (congrArg Subtype.val h),
       (algebraMap K L).rangeRestrict_surjective⟩
    let Q : MvPolynomial (Fin m) K := MvPolynomial.map e.symm.toRingHom P
    have hQ_eval : MvPolynomial.aeval w Q = 0 := by
      have hcomm : MvPolynomial.aeval w Q = MvPolynomial.aeval w P := by
        dsimp [Q]
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        congr 1
        ext c
        change algebraMap K L (e.symm c) = (c : L)
        have h1 : e (e.symm c) = c := e.apply_symm_apply c
        exact congrArg Subtype.val h1
      rw [hcomm]; exact hP
    have hQ0 : Q = 0 := (algebraicIndependent_iff.mp hw) Q hQ_eval
    have hP_eq : P = MvPolynomial.map e.toRingHom Q := by
      dsimp [Q]
      rw [MvPolynomial.map_map]
      have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id F := RingHom.ext fun c =>
        e.apply_symm_apply c
      change P = MvPolynomial.map (e.toRingHom.comp e.symm.toRingHom) P
      rw [hcomp, MvPolynomial.map_id]
    rw [hP_eq, hQ0, map_zero]
  refine algebraicIndependent_card_le_sf F s w hwF fun i => ?_
  have hmem : w i ∈ adjSF F (s : Set L) := by rw [hgen]; trivial
  exact ⟨Polynomial.X - Polynomial.C ⟨w i, hmem⟩, Polynomial.X_sub_C_ne_zero _,
    by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self (w i)⟩

/-! ### Module 2: Lifting Prime Chains to Valuation Subrings -/

private lemma comap_maximalIdeal_of_isLocalHom {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] :
    (IsLocalRing.maximalIdeal S).comap f = IsLocalRing.maximalIdeal R := by
  ext x
  simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact ⟨fun h hu => h (hu.map f), fun h hu => h (isUnit_of_map_unit f x hu)⟩

private lemma exists_valuationSubring_lifting_chain_aux :
    ∀ (m : ℕ) {L : Type*} [Field L] (S : Subring L)
      (P : Fin (m + 1) → PrimeSpectrum S), StrictMono P → (P 0).asIdeal = ⊥ →
      ∃ (W : ValuationSubring L) (hSW : S ≤ W.toSubring)
        (Q : Fin (m + 1) → PrimeSpectrum W),
        StrictMono Q ∧
        ∀ i : Fin (m + 1), (Q i).asIdeal.comap (Subring.inclusion hSW) = (P i).asIdeal := by
  intro m
  induction m with
  | zero =>
    intro L _ S P _ h0
    refine ⟨⊤, fun _ _ => trivial, fun _ => ⟨⊥, Ideal.bot_prime⟩,
      fun i j hij => False.elim (by have := i.2; have := j.2; omega), fun i => ?_⟩
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    rw [h0]
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun hx => Subtype.ext (show (x : L) = 0 from congrArg Subtype.val hx),
      fun hx => hx ▸ map_zero _⟩
  | succ m ih =>
    intro L _ S P hP_strict h0
    let P1 : Ideal S := (P 1).asIdeal
    haveI : P1.IsPrime := (P 1).isPrime
    have hP0_lt_P1 : (⊥ : Ideal S) < P1 := by
      rw [← h0]
      exact hP_strict (Fin.mk_lt_mk.mpr (by show 0 < 1 % (m + 2); rw [Nat.mod_eq_of_lt (by omega)]; omega))
    obtain ⟨W₁, hdom⟩ := (LocalSubring.ofPrime S P1).exists_le_valuationSubring
    have hSW₁ : S ≤ W₁.toSubring := (LocalSubring.le_ofPrime S P1).trans hdom.1
    let M₁ : Ideal W₁ := IsLocalRing.maximalIdeal W₁
    have hM₁_comap : M₁.comap (Subring.inclusion hSW₁) = P1 := by
      haveI : IsLocalHom (Subring.inclusion hdom.1) := hdom.2
      have hcomp : Subring.inclusion hSW₁ =
          (Subring.inclusion hdom.1).comp (Subring.inclusion (LocalSubring.le_ofPrime S P1)) := rfl
      rw [hcomp, ← Ideal.comap_comap, comap_maximalIdeal_of_isLocalHom]
      exact IsLocalization.AtPrime.comap_maximalIdeal (LocalSubring.ofPrime S P1).toSubring P1
    let k₁ := W₁ ⧸ M₁
    haveI : M₁.IsMaximal := IsLocalRing.maximalIdeal.isMaximal W₁
    letI : Field k₁ := Ideal.Quotient.field M₁
    let π : W₁ →+* k₁ := Ideal.Quotient.mk M₁
    let fS : S →+* k₁ := π.comp (Subring.inclusion hSW₁)
    have hfS_ker : RingHom.ker fS = P1 := by
      ext x
      rw [RingHom.mem_ker, ← hM₁_comap, Ideal.mem_comap]
      exact Ideal.Quotient.eq_zero_iff_mem
    let Sbar : Subring k₁ := fS.range
    let fSr : S →+* Sbar := fS.rangeRestrict
    have hfSr_surj : Function.Surjective fSr := fS.rangeRestrict_surjective
    have hfSr_ker : RingHom.ker fSr = P1 := by
      ext x
      simp only [RingHom.mem_ker, ← hfS_ker]
      exact Subtype.ext_iff
    have hP1_le : ∀ j : Fin (m + 1), P1 ≤ (P j.succ).asIdeal := fun j =>
      hP_strict.monotone (Fin.mk_le_mk.mpr (by simp))
    let Pbar : Fin (m + 1) → PrimeSpectrum Sbar := fun j =>
      ⟨(P j.succ).asIdeal.map fSr,
        Ideal.map_isPrime_of_surjective hfSr_surj (by rw [hfSr_ker]; exact hP1_le j)⟩
    have hPbar_strict : StrictMono Pbar := fun j₁ j₂ hlt => by
      have hPlt : (P j₁.succ).asIdeal < (P j₂.succ).asIdeal :=
        hP_strict (Fin.succ_lt_succ_iff.mpr hlt)
      change (P j₁.succ).asIdeal.map fSr < (P j₂.succ).asIdeal.map fSr
      rw [lt_iff_le_and_ne]
      refine ⟨Ideal.map_mono hPlt.le, fun heq => hPlt.ne ?_⟩
      have h1 := Ideal.comap_map_of_surjective fSr hfSr_surj (P j₁.succ).asIdeal
      have h2 := Ideal.comap_map_of_surjective fSr hfSr_surj (P j₂.succ).asIdeal
      have hker : Ideal.comap fSr ⊥ = P1 := hfSr_ker
      rw [hker, sup_eq_left.mpr (hP1_le j₁)] at h1
      rw [hker, sup_eq_left.mpr (hP1_le j₂)] at h2
      rw [← h1, ← h2, heq]
    have hPbar0 : (Pbar 0).asIdeal = ⊥ := by
      change (P 1).asIdeal.map fSr = ⊥
      rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
      change P1 ≤ RingHom.ker fSr
      rw [hfSr_ker]
    obtain ⟨Wbar, hSbarWbar, Qbar, hQbar_strict, hQbarComap⟩ := ih Sbar Pbar hPbar_strict hPbar0
    let WSub : Subring L :=
      { carrier := {x : L | ∃ hx : x ∈ W₁, π ⟨x, hx⟩ ∈ Wbar}
        mul_mem' := by
          rintro x y ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩
          refine ⟨mul_mem hx₁ hy₁, ?_⟩
          have : (⟨x * y, mul_mem hx₁ hy₁⟩ : W₁) = ⟨x, hx₁⟩ * ⟨y, hy₁⟩ := rfl
          rw [this, map_mul]
          exact mul_mem hx₂ hy₂
        one_mem' := ⟨W₁.one_mem, by
          have : (⟨1, W₁.one_mem⟩ : W₁) = 1 := rfl
          rw [this, map_one]; exact Wbar.one_mem⟩
        add_mem' := by
          rintro x y ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩
          refine ⟨add_mem hx₁ hy₁, ?_⟩
          have : (⟨x + y, add_mem hx₁ hy₁⟩ : W₁) = ⟨x, hx₁⟩ + ⟨y, hy₁⟩ := rfl
          rw [this, map_add]
          exact add_mem hx₂ hy₂
        zero_mem' := ⟨W₁.zero_mem, by
          have : (⟨0, W₁.zero_mem⟩ : W₁) = 0 := rfl
          rw [this, map_zero]; exact Wbar.zero_mem⟩
        neg_mem' := by
          rintro x ⟨hx₁, hx₂⟩
          refine ⟨neg_mem hx₁, ?_⟩
          have : (⟨-x, neg_mem hx₁⟩ : W₁) = -⟨x, hx₁⟩ := rfl
          rw [this, map_neg]
          exact neg_mem hx₂ }
    let W : ValuationSubring L :=
      { WSub with
        mem_or_inv_mem' := fun x => by
          by_cases hx₁ : x ∈ W₁
          · by_cases hx₂ : π ⟨x, hx₁⟩ ∈ Wbar
            · exact Or.inl ⟨hx₁, hx₂⟩
            · right
              have hx_ne0 : π ⟨x, hx₁⟩ ≠ 0 := fun h0 => hx₂ (h0 ▸ Wbar.zero_mem)
              have hx_nmemM : (⟨x, hx₁⟩ : W₁) ∉ M₁ := fun hm =>
                hx_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
              have hx_unit : IsUnit (⟨x, hx₁⟩ : W₁) :=
                (IsLocalRing.not_mem_maximalIdeal).mp hx_nmemM
              obtain ⟨u, hu⟩ := hx_unit
              have hxinv₁ : x⁻¹ ∈ W₁ := by
                have hx0 : x ≠ 0 := fun h0 => hx_ne0 (by
                  have : (⟨x, hx₁⟩ : W₁) = 0 := Subtype.ext h0
                  rw [this, map_zero])
                have huv : (u⁻¹ : W₁ˣ).1.1 = x⁻¹ := by
                  have hmul : (u : W₁).1 * (u⁻¹ : W₁ˣ).1.1 = 1 :=
                    congrArg Subtype.val (Units.mul_inv u)
                  rw [hu] at hmul
                  exact (inv_eq_of_mul_eq_one_right hmul).symm
                rw [← huv]
                exact (u⁻¹ : W₁ˣ).1.2
              refine ⟨hxinv₁, ?_⟩
              have hinv_eq : π ⟨x⁻¹, hxinv₁⟩ = (π ⟨x, hx₁⟩)⁻¹ := by
                have hx0 : x ≠ 0 := fun h0 => hx_ne0 (by
                  have : (⟨x, hx₁⟩ : W₁) = 0 := Subtype.ext h0
                  rw [this, map_zero])
                have h1 : π ⟨x, hx₁⟩ * π ⟨x⁻¹, hxinv₁⟩ = 1 := by
                  rw [← map_mul]
                  have : (⟨x, hx₁⟩ : W₁) * ⟨x⁻¹, hxinv₁⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
                  rw [this, map_one]
                exact (inv_eq_of_mul_eq_one_right h1).symm
              rw [hinv_eq]
              exact (Wbar.mem_or_inv_mem (π ⟨x, hx₁⟩)).resolve_left hx₂
          · right
            have hxinv₁ : x⁻¹ ∈ W₁ := (W₁.mem_or_inv_mem x).resolve_left hx₁
            have hxinv_memM : (⟨x⁻¹, hxinv₁⟩ : W₁) ∈ M₁ := by
              rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
              intro hu
              obtain ⟨u, hu⟩ := hu
              have hx0 : x ≠ 0 := fun h0 => hx₁ (h0 ▸ W₁.zero_mem)
              have h1 : x⁻¹ * (u⁻¹ : W₁ˣ).1.1 = 1 := by
                have := congrArg Subtype.val (Units.mul_inv u)
                rwa [hu] at this
              have hx_eq : x = (u⁻¹ : W₁ˣ).1.1 := by
                calc x = x * (x⁻¹ * (u⁻¹ : W₁ˣ).1.1) := by rw [h1, mul_one]
                  _ = (x * x⁻¹) * (u⁻¹ : W₁ˣ).1.1 := by ring
                  _ = (u⁻¹ : W₁ˣ).1.1 := by rw [mul_inv_cancel₀ hx0, one_mul]
              exact hx₁ (hx_eq ▸ (u⁻¹ : W₁ˣ).1.2)
            refine ⟨hxinv₁, ?_⟩
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hxinv_memM]
            exact Wbar.zero_mem }
    have hSW : S ≤ W.toSubring := fun x hx =>
      ⟨hSW₁ hx, hSbarWbar ⟨⟨x, hx⟩, rfl⟩⟩
    let πW : W →+* Wbar :=
      { toFun := fun z => ⟨π ⟨z.1, z.2.1⟩, z.2.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y => Subtype.ext (map_mul π ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩)
        map_zero' := Subtype.ext (map_zero π)
        map_add' := fun x y => Subtype.ext (map_add π ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩) }
    have hπW_surj : Function.Surjective πW := by
      intro y
      obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective y.1
      refine ⟨⟨w.1, w.2, hw.symm ▸ y.2⟩, Subtype.ext hw⟩
    have hcomap_step : ∀ j : Fin (m + 1),
        ((Qbar j).asIdeal.comap πW).comap (Subring.inclusion hSW) = (P j.succ).asIdeal := by
      intro j
      have hcomp : πW.comp (Subring.inclusion hSW) = (Subring.inclusion hSbarWbar).comp fSr := by
        ext x; rfl
      rw [Ideal.comap_comap, hcomp, ← Ideal.comap_comap, hQbarComap j]
      change ((P j.succ).asIdeal.map fSr).comap fSr = (P j.succ).asIdeal
      rw [Ideal.comap_map_of_surjective fSr hfSr_surj]
      have hker : Ideal.comap fSr ⊥ = P1 := hfSr_ker
      rw [hker, sup_eq_left.mpr (hP1_le j)]
    let Q : Fin (m + 2) → PrimeSpectrum W :=
      Fin.cases ⟨⊥, Ideal.bot_prime⟩ (fun j => ⟨(Qbar j).asIdeal.comap πW, Ideal.IsPrime.comap _⟩)
    have hQ_strict : StrictMono Q := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      refine Fin.cases ?_ ?_ i
      · change (⊥ : Ideal W) < (Qbar 0).asIdeal.comap πW
        rw [bot_lt_iff_ne_bot]
        intro hbot
        have h1 := hcomap_step 0
        rw [hbot] at h1
        have hbot_comap : (⊥ : Ideal W).comap (Subring.inclusion hSW) = ⊥ := by
          ext x
          simp only [Ideal.mem_comap, Ideal.mem_bot]
          exact ⟨fun hx => Subtype.ext (show (x : L) = 0 from congrArg Subtype.val hx),
            fun hx => hx ▸ map_zero _⟩
        rw [hbot_comap] at h1
        exact hP0_lt_P1.ne h1
      · intro j
        change (Qbar j.castSucc).asIdeal.comap πW < (Qbar j.succ).asIdeal.comap πW
        have hlt_bar : (Qbar j.castSucc).asIdeal < (Qbar j.succ).asIdeal :=
          hQbar_strict (Fin.castSucc_lt_succ j)
        rw [lt_iff_le_and_ne]
        exact ⟨Ideal.comap_mono hlt_bar.le,
          fun heq => hlt_bar.ne (Ideal.comap_injective_of_surjective πW hπW_surj heq)⟩
    refine ⟨W, hSW, Q, hQ_strict, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · change (⊥ : Ideal W).comap (Subring.inclusion hSW) = (P 0).asIdeal
      rw [h0]
      ext x
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      exact ⟨fun hx => Subtype.ext (show (x : L) = 0 from congrArg Subtype.val hx),
        fun hx => hx ▸ map_zero _⟩
    · intro j
      exact hcomap_step j

private lemma exists_valuationSubring_lifting_chain
    {L : Type*} [Field L] (S : Subring L)
    (P : LTSeries (PrimeSpectrum S)) (h0 : P.head.asIdeal = ⊥) :
    ∃ (W : ValuationSubring L) (_ : S ≤ W.toSubring)
      (Q : LTSeries (PrimeSpectrum W)), Q.length = P.length := by
  obtain ⟨W, hSW, Qfun, hQ_strict, _⟩ :=
    exists_valuationSubring_lifting_chain_aux P.length S P.toFun P.strictMono h0
  exact ⟨W, hSW, ⟨P.length, Qfun, fun i => hQ_strict (Fin.castSucc_lt_succ i)⟩, rfl⟩

/-! ### Module 3: Abhyankar's Rank Inequality -/

private def ValuationSubring.comapField {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : ValuationSubring L) : ValuationSubring K where
  toSubring := W.toSubring.comap (algebraMap K L)
  mem_or_inv_mem' x := by
    rcases W.mem_or_inv_mem (algebraMap K L x) with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [map_inv₀] using h)

private def ValuationSubring.comapHom {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : ValuationSubring L) : W.comapField (K := K) →+* W where
  toFun x := ⟨algebraMap K L x.1, x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private lemma exists_min_val_in_finset {K : Type*} [Field K] (V : ValuationSubring K)
    {ι : Type*} (s : Finset ι) (f : ι → K) (hs : s.Nonempty) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ i₀ ∈ s, ∀ i ∈ s, f i / f i₀ ∈ V := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · obtain ⟨i₀, hi₀s, hi₀⟩ := ih hs' (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
      have hi₀0 : f i₀ ≠ 0 := hf i₀ (Finset.mem_insert_of_mem hi₀s)
      rcases V.mem_or_inv_mem (f a / f i₀) with hle | hge
      · refine ⟨i₀, Finset.mem_insert_of_mem hi₀s, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hle
        · exact hi₀ i his
      · have hge' : f i₀ / f a ∈ V := by simpa [inv_div] using hge
        refine ⟨a, Finset.mem_insert_self a s, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [div_self ha0]; exact V.one_mem
        · have hmul : f i / f a = (f i / f i₀) * (f i₀ / f a) := by field_simp [ha0, hi₀0]
          rw [hmul]
          exact mul_mem (hi₀ i his) hge'
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      refine ⟨a, Finset.mem_singleton_self a, fun i hi => ?_⟩
      rw [Finset.mem_singleton.mp hi, div_self (hf a (Finset.mem_singleton_self a))]
      exact V.one_mem

private lemma eval₂_finset_sum {R S σ ι : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (g : σ → S) (s : Finset ι) (p : ι → MvPolynomial σ R) :
    MvPolynomial.eval₂ f g (∑ i ∈ s, p i) = ∑ i ∈ s, MvPolynomial.eval₂ f g (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MvPolynomial.eval₂_add, ih]

private lemma valuation_no_rel_aux :
    ∀ (r : ℕ) {K L : Type*} [Field K] [Field L] [Algebra K L]
      (W : ValuationSubring L)
      (P₀ P₁ : Fin r → PrimeSpectrum W),
      (∀ t : Fin r, (P₀ t).asIdeal ≤ (P₁ t).asIdeal) →
      (∀ (t : Fin r) (ht : t.1 + 1 < r), (P₁ t).asIdeal ≤ (P₀ ⟨t.1 + 1, ht⟩).asIdeal) →
      (∀ t : Fin r, (P₀ t).asIdeal.comap (W.comapHom (K := K)) =
        (P₁ t).asIdeal.comap (W.comapHom (K := K))) →
      ∀ (w : Fin r → W), (∀ t, w t ∈ (P₁ t).asIdeal) → (∀ t, w t ∉ (P₀ t).asIdeal) →
      ∀ (Pinit : PrimeSpectrum W), (∀ t : Fin r, Pinit ≤ P₀ t) →
      ∀ (F : MvPolynomial (Fin r) (W.comapField (K := K))),
      (∃ m : Fin r →₀ ℕ, IsUnit (F.coeff m)) →
      MvPolynomial.eval₂ (W.comapHom (K := K)) w F ∈ Pinit.asIdeal →
      False := by
  intro r
  induction r with
  | zero =>
    intro K L _ _ _ W _ _ _ _ _ w _ _ Pinit _ F ⟨m, hm⟩ hval
    have hm0 : m = 0 := by ext i; exact i.elim0
    subst hm0
    have hF : F = MvPolynomial.C (F.coeff 0) := by
      ext d
      have hd : d = 0 := by ext i; exact i.elim0
      subst hd
      simp
    rw [hF, MvPolynomial.eval₂_C] at hval
    exact Pinit.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hval (hm.map (W.comapHom (K := K))))
  | succ r ih =>
    intro K L _ _ _ W P₀ P₁ hle hchain hcomap w hw_mem hw_nmem Pinit hinit F ⟨m₀, hm₀⟩ hval
    classical
    let V := W.comapField (K := K)
    let fVW : V →+* W := W.comapHom (K := K)
    have hval0 : MvPolynomial.eval₂ fVW w F ∈ (P₀ 0).asIdeal := hinit 0 hval
    let p : Polynomial (MvPolynomial (Fin r) V) := MvPolynomial.finSuccEquiv V r F
    let q0V : Ideal V := (P₁ 0).asIdeal.comap fVW
    have hex_d : ∃ d : ℕ, ∃ m : Fin r →₀ ℕ, (p.coeff d).coeff m ∉ q0V := by
      refine ⟨m₀ 0, m₀.comapDomain Fin.succ (Fin.succ_injective r).injOn, ?_⟩
      have hcoeff_eq : (p.coeff (m₀ 0)).coeff (m₀.comapDomain Fin.succ (Fin.succ_injective r).injOn) =
          F.coeff m₀ := by
        rw [MvPolynomial.finSuccEquiv_coeff_coeff]
        congr 1
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [Finsupp.cons]
        · intro j; simp [Finsupp.cons]
      rw [hcoeff_eq]
      intro hmem
      exact (P₁ 0).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (hm₀.map fVW))
    let d₀ : ℕ := Nat.find hex_d
    have hd₀_spec : ∃ m : Fin r →₀ ℕ, (p.coeff d₀).coeff m ∉ q0V := Nat.find_spec hex_d
    have hd₀_min : ∀ d < d₀, ∀ m : Fin r →₀ ℕ, (p.coeff d).coeff m ∈ q0V := by
      intro d hd m
      by_contra hnm
      exact Nat.find_min hex_d hd ⟨m, hnm⟩
    let evalTail : MvPolynomial (Fin r) V →+* W := MvPolynomial.eval₂Hom fVW (fun j => w j.succ)
    have heval_eq : MvPolynomial.eval₂ fVW w F =
        ∑ d ∈ p.support, evalTail (p.coeff d) * (w 0) ^ d := by
      have h1 : MvPolynomial.eval₂ fVW w F = Polynomial.eval₂ evalTail (w 0) p := by
        have hcomp : MvPolynomial.eval₂Hom fVW w =
            (Polynomial.eval₂RingHom evalTail (w 0)).comp (MvPolynomial.finSuccEquiv V r).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c
            have hC : (MvPolynomial.finSuccEquiv V r) (MvPolynomial.C c) =
                Polynomial.C (MvPolynomial.C c) := by
              have hsymm : (MvPolynomial.finSuccEquiv V r).symm (Polynomial.C (MvPolynomial.C c)) =
                  MvPolynomial.C c := by
                simpa using RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := V) r) c
              rw [← hsymm, AlgEquiv.apply_symm_apply]
            rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
            change fVW c = Polynomial.eval₂ evalTail (w 0) ((MvPolynomial.finSuccEquiv V r) (MvPolynomial.C c))
            rw [hC, Polynomial.eval₂_C]
            simp [evalTail]
          · intro i
            refine Fin.cases ?_ ?_ i
            · simp [evalTail, MvPolynomial.finSuccEquiv_X_zero]
            · intro j; simp [evalTail, MvPolynomial.finSuccEquiv_X_succ]
        exact congrFun (congrArg DFunLike.coe hcomp) F
      rw [h1, Polynomial.eval₂_eq_sum]
      rfl
    rw [heval_eq] at hval0
    have hlt_mem : ∑ d ∈ p.support.filter (· < d₀), evalTail (p.coeff d) * (w 0) ^ d ∈ (P₀ 0).asIdeal := by
      refine Ideal.sum_mem _ fun d hd => ?_
      have hdlt : d < d₀ := (Finset.mem_filter.mp hd).2
      apply Ideal.mul_mem_right
      have hsum : evalTail (p.coeff d) =
          ∑ m ∈ (p.coeff d).support, evalTail (MvPolynomial.monomial m ((p.coeff d).coeff m)) := by
        conv_lhs => rw [(p.coeff d).as_sum]
        exact eval₂_finset_sum fVW (fun j : Fin r => w j.succ) _ _
      rw [hsum]
      refine Ideal.sum_mem _ fun m _ => ?_
      rw [MvPolynomial.monomial_eq]
      have hmul : evalTail (MvPolynomial.C ((p.coeff d).coeff m) *
          (m.prod fun n e => MvPolynomial.X n ^ e)) =
          fVW ((p.coeff d).coeff m) * evalTail (m.prod fun n e => MvPolynomial.X n ^ e) := by
        rw [map_mul, MvPolynomial.eval₂Hom_C]
      rw [hmul]
      apply Ideal.mul_mem_right
      have hm_q0 : (p.coeff d).coeff m ∈ (P₀ 0).asIdeal.comap fVW := by
        rw [hcomap 0]
        exact hd₀_min d hdlt m
      exact hm_q0
    have hge_mem : ∑ d ∈ p.support.filter (fun d => ¬ d < d₀),
        evalTail (p.coeff d) * (w 0) ^ d ∈ (P₀ 0).asIdeal := by
      have hsplit : ∑ d ∈ p.support, evalTail (p.coeff d) * (w 0) ^ d =
          (∑ d ∈ p.support.filter (· < d₀), evalTail (p.coeff d) * (w 0) ^ d) +
          (∑ d ∈ p.support.filter (fun d => ¬ d < d₀), evalTail (p.coeff d) * (w 0) ^ d) :=
        (Finset.sum_filter_add_sum_filter_not p.support (· < d₀) _).symm
      rw [hsplit] at hval0
      exact (Ideal.add_mem_iff_right _ hlt_mem).mp hval0
    have hfactor : ∑ d ∈ p.support.filter (fun d => ¬ d < d₀),
        evalTail (p.coeff d) * (w 0) ^ d =
        (w 0) ^ d₀ * ∑ d ∈ p.support.filter (fun d => ¬ d < d₀),
          evalTail (p.coeff d) * (w 0) ^ (d - d₀) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdge : d₀ ≤ d := not_lt.mp (Finset.mem_filter.mp hd).2
      calc evalTail (p.coeff d) * (w 0) ^ d
          = evalTail (p.coeff d) * ((w 0) ^ d₀ * (w 0) ^ (d - d₀)) := by
            rw [← pow_add, Nat.add_sub_of_le hdge]
        _ = (w 0) ^ d₀ * (evalTail (p.coeff d) * (w 0) ^ (d - d₀)) := by ring
    rw [hfactor] at hge_mem
    have hw0_pow_nmem : (w 0) ^ d₀ ∉ (P₀ 0).asIdeal :=
      fun h => hw_nmem 0 ((P₀ 0).isPrime.mem_of_pow_mem d₀ h)
    have hsum_P1 : ∑ d ∈ p.support.filter (fun d => ¬ d < d₀),
        evalTail (p.coeff d) * (w 0) ^ (d - d₀) ∈ (P₁ 0).asIdeal :=
      hle 0 (((P₀ 0).isPrime.mem_or_mem hge_mem).resolve_left hw0_pow_nmem)
    have hgt_P1 : ∑ d ∈ (p.support.filter (fun d => ¬ d < d₀)).erase d₀,
        evalTail (p.coeff d) * (w 0) ^ (d - d₀) ∈ (P₁ 0).asIdeal := by
      refine Ideal.sum_mem _ fun d hd => ?_
      have hne : d ≠ d₀ := (Finset.mem_erase.mp hd).1
      have hge : d₀ ≤ d := not_lt.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).2
      have hpos : 0 < d - d₀ := by omega
      have hpow_mem : (w 0) ^ (d - d₀) ∈ (P₁ 0).asIdeal := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
        rw [hk, pow_succ]
        exact Ideal.mul_mem_left _ _ (hw_mem 0)
      exact Ideal.mul_mem_left _ _ hpow_mem
    have hd₀_mem_supp : d₀ ∈ p.support := by
      obtain ⟨m, hm⟩ := hd₀_spec
      rw [Polynomial.mem_support_iff]
      intro h0
      rw [h0] at hm
      exact hm (by simp [q0V])
    have hd₀_in_filt : d₀ ∈ p.support.filter (fun d => ¬ d < d₀) :=
      Finset.mem_filter.mpr ⟨hd₀_mem_supp, lt_irrefl d₀⟩
    have hG_P1 : evalTail (p.coeff d₀) ∈ (P₁ 0).asIdeal := by
      have hsplit : ∑ d ∈ p.support.filter (fun d => ¬ d < d₀),
          evalTail (p.coeff d) * (w 0) ^ (d - d₀) =
          evalTail (p.coeff d₀) * (w 0) ^ (d₀ - d₀) +
          ∑ d ∈ (p.support.filter (fun d => ¬ d < d₀)).erase d₀,
            evalTail (p.coeff d) * (w 0) ^ (d - d₀) :=
        (Finset.add_sum_erase _ _ hd₀_in_filt).symm
      rw [hsplit, Nat.sub_self, pow_zero, mul_one] at hsum_P1
      exact (Ideal.add_mem_iff_left _ hgt_P1).mp hsum_P1
    -- Rescale G = p.coeff d₀ by minimal valuation coefficient in V
    let G : MvPolynomial (Fin r) V := p.coeff d₀
    have hG_supp_ne : G.support.Nonempty := by
      obtain ⟨m, hm⟩ := hd₀_spec
      refine ⟨m, MvPolynomial.mem_support_iff.mpr fun h0 => hm (h0 ▸ q0V.zero_mem)⟩
    obtain ⟨m₁, hm₁_supp, hm₁_min⟩ := exists_min_val_in_finset V G.support
      (fun m => ((G.coeff m : V) : K)) hG_supp_ne
      (fun m hm => fun h0 => MvPolynomial.mem_support_iff.mp hm (Subtype.ext h0))
    let c₀ : V := G.coeff m₁
    have hc₀_ne : (c₀ : K) ≠ 0 := fun h0 => MvPolynomial.mem_support_iff.mp hm₁_supp (Subtype.ext h0)
    have hc₀_nmem : c₀ ∉ q0V := by
      intro hc₀_mem
      obtain ⟨m, hm⟩ := hd₀_spec
      apply hm
      by_cases hm0 : G.coeff m = 0
      · rw [hm0]; exact q0V.zero_mem
      · have hms : m ∈ G.support := MvPolynomial.mem_support_iff.mpr hm0
        let ratio : V := ⟨((G.coeff m : V) : K) / (c₀ : K), hm₁_min m hms⟩
        have hmul_eq : G.coeff m = c₀ * ratio := Subtype.ext (by
          change ((G.coeff m : V) : K) = (c₀ : K) * (((G.coeff m : V) : K) / (c₀ : K))
          field_simp [hc₀_ne])
        rw [hmul_eq]
        exact Ideal.mul_mem_right ratio q0V hc₀_mem
    let coeffTilde : (Fin r →₀ ℕ) → V := fun m =>
      if hm : m ∈ G.support then ⟨((G.coeff m : V) : K) / (c₀ : K), hm₁_min m hm⟩ else 0
    let G' : MvPolynomial (Fin r) V :=
      ∑ m ∈ G.support, MvPolynomial.monomial m (coeffTilde m)
    have hG_eq : G = MvPolynomial.C c₀ * G' := by
      apply MvPolynomial.ext
      intro m
      rw [MvPolynomial.coeff_C_mul]
      dsimp [G']
      rw [MvPolynomial.coeff_sum]
      by_cases hm : m ∈ G.support
      · rw [Finset.sum_eq_single m]
        · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, coeffTilde, dif_pos hm]
          exact Subtype.ext (by
            change ((G.coeff m : V) : K) = (c₀ : K) * (((G.coeff m : V) : K) / (c₀ : K))
            field_simp [hc₀_ne])
        · intro b _ hbm; rw [MvPolynomial.coeff_monomial, if_neg hbm]
        · intro hnm; exact False.elim (hnm hm)
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.not_mem_support_iff.mp hm, mul_zero]
        · intro b hb
          rw [MvPolynomial.coeff_monomial, if_neg (fun (h : b = m) => hm (h ▸ hb))]
    have hG'_unit : IsUnit (G'.coeff m₁) := by
      have h1 : G'.coeff m₁ = 1 := by
        dsimp [G']
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m₁]
        · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, coeffTilde, dif_pos hm₁_supp]
          exact Subtype.ext (div_self hc₀_ne)
        · intro b _ hbm; rw [MvPolynomial.coeff_monomial, if_neg hbm]
        · intro hnm; exact False.elim (hnm hm₁_supp)
      rw [h1]; exact isUnit_one
    have hG'_P1 : evalTail G' ∈ (P₁ 0).asIdeal := by
      have hmul_P1 : fVW c₀ * evalTail G' ∈ (P₁ 0).asIdeal := by
        have : evalTail G = fVW c₀ * evalTail G' := by
          conv_lhs => rw [hG_eq]
          simp [evalTail]
        rwa [← this]
      exact ((P₁ 0).isPrime.mem_or_mem hmul_P1).resolve_left hc₀_nmem
    exact ih W (fun j => P₀ j.succ) (fun j => P₁ j.succ)
      (fun j => hle j.succ)
      (fun j hj => hchain j.succ (by dsimp; omega))
      (fun j => hcomap j.succ)
      (fun j => w j.succ) (fun j => hw_mem j.succ) (fun j => hw_nmem j.succ)
      (P₁ 0)
      (fun j => by
        rcases j with ⟨jv, hjv⟩
        induction jv with
        | zero => exact hchain 0 (Nat.succ_lt_succ hjv)
        | succ k ihk =>
          have hk : k < r := Nat.lt_of_succ_lt hjv
          exact le_trans (ihk hk) (le_trans (hle ⟨k + 1, Nat.succ_lt_succ hk⟩)
            (hchain ⟨k + 1, Nat.succ_lt_succ hk⟩ (Nat.succ_lt_succ hjv))))
      G' ⟨m₁, hG'_unit⟩ hG'_P1

private lemma valuationSubring_chain_le_add_trdeg
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (s : Finset L) (hgen : adjSF (algebraMap K L).fieldRange (s : Set L) = ⊤)
    (W : ValuationSubring L) (Q : LTSeries (PrimeSpectrum W)) :
    (Q.length : WithBot ℕ∞) ≤ ringKrullDim (W.comapField (K := K)) + s.card := by
  classical
  let V := W.comapField (K := K)
  let fVW : V →+* W := W.comapHom (K := K)
  let f : Fin (Q.length + 1) → PrimeSpectrum V := fun i =>
    ⟨(Q i).asIdeal.comap fVW, Ideal.IsPrime.comap _⟩
  have hf_mono : Monotone f := fun i j hij => Ideal.comap_mono (Q.monotone hij)
  let I : Finset (Fin Q.length) := Finset.univ.filter (fun i => f i.castSucc = f i.succ)
  let J : Finset (Fin Q.length) := Finset.univ.filter (fun i => f i.castSucc ≠ f i.succ)
  have hIJ_card : I.card + J.card = Q.length := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin Q.length)))
      (p := fun i => f i.castSucc = f i.succ)
    simpa [I, J] using h
  -- Step 1: J.card ≤ ringKrullDim V
  have hJ_le : (J.card : WithBot ℕ∞) ≤ ringKrullDim V := by
    by_cases hJ0 : J.card = 0
    · rw [hJ0]; exact ringKrullDim_nonneg_of_nontrivial
    · let r := J.card
      let emb : Fin r ↪o Fin Q.length := J.orderEmbOfFin rfl
      have hemb_lt : ∀ t : Fin r, f (emb t).castSucc < f (emb t).succ := fun t => by
        have hmem : emb t ∈ J := J.orderEmbOfFin_mem rfl t
        have hne : f (emb t).castSucc ≠ f (emb t).succ := (Finset.mem_filter.mp hmem).2
        exact lt_of_le_of_ne (hf_mono (Fin.castSucc_le_succ _)) hne
      let QV : LTSeries (PrimeSpectrum V) :=
        { length := r
          toFun := fun j =>
            if hj : j.1 = 0 then f (emb ⟨0, Nat.pos_of_ne_zero hJ0⟩).castSucc
            else f (emb ⟨j.1 - 1, by omega⟩).succ
          step := fun j => by
            by_cases hj : j.1 = 0
            · have hj0 : j.castSucc.1 = 0 := hj
              have hj1 : j.succ.1 ≠ 0 := by simp [hj]
              change (if h : j.castSucc.1 = 0 then _ else _ : PrimeSpectrum V) <
                (if h : j.succ.1 = 0 then _ else _ : PrimeSpectrum V)
              rw [dif_pos hj0, dif_neg hj1]
              have hidx : (⟨j.succ.1 - 1, by omega⟩ : Fin r) = ⟨0, Nat.pos_of_ne_zero hJ0⟩ :=
                Fin.ext (by simp [hj])
              rw [hidx]
              exact hemb_lt ⟨0, Nat.pos_of_ne_zero hJ0⟩
            · have hj0 : j.castSucc.1 ≠ 0 := hj
              have hj1 : j.succ.1 ≠ 0 := by simp
              change (if h : j.castSucc.1 = 0 then _ else _ : PrimeSpectrum V) <
                (if h : j.succ.1 = 0 then _ else _ : PrimeSpectrum V)
              rw [dif_neg hj0, dif_neg hj1]
              have hlt_emb : emb ⟨j.castSucc.1 - 1, by omega⟩ < emb ⟨j.succ.1 - 1, by omega⟩ :=
                emb.strictMono (Fin.mk_lt_mk.mpr (by dsimp; omega))
              have hle_succ : (emb ⟨j.castSucc.1 - 1, by omega⟩).succ ≤
                  (emb ⟨j.succ.1 - 1, by omega⟩).castSucc := by
                change (emb _).1 + 1 ≤ (emb _).1
                exact hlt_emb
              exact lt_of_le_of_lt (hf_mono hle_succ) (hemb_lt ⟨j.succ.1 - 1, by omega⟩) }
      exact le_iSup (fun q : LTSeries (PrimeSpectrum V) => (q.length : WithBot ℕ∞)) QV
  -- Step 2: I.card ≤ s.card
  have hI_le : I.card ≤ s.card := by
    let r := I.card
    let emb : Fin r ↪o Fin Q.length := I.orderEmbOfFin rfl
    have hex_w : ∀ t : Fin r, ∃ x : W, x ∈ (Q (emb t).succ).asIdeal ∧ x ∉ (Q (emb t).castSucc).asIdeal := by
      intro t
      have hlt : (Q (emb t).castSucc).asIdeal < (Q (emb t).succ).asIdeal := Q.step (emb t)
      by_contra hall
      push_neg at hall
      exact hlt.ne (le_antisymm hlt.le fun x hx => hall x hx)
    choose w hw_mem hw_nmem using hex_w
    have hindep : AlgebraicIndependent K (fun t : Fin r => (w t : L)) := by
      rw [algebraicIndependent_iff]
      intro F₀ hF₀
      by_contra hF₀_ne
      have hsupp_ne : F₀.support.Nonempty := Finsupp.support_nonempty_iff.mpr hF₀_ne
      obtain ⟨m₁, hm₁_supp, hm₁_min⟩ := exists_min_val_in_finset V F₀.support
        (fun m => F₀.coeff m) hsupp_ne (fun m hm => MvPolynomial.mem_support_iff.mp hm)
      let c₀ : K := F₀.coeff m₁
      have hc₀_ne : c₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₁_supp
      let coeffV : (Fin r →₀ ℕ) → V := fun m =>
        if hm : m ∈ F₀.support then ⟨F₀.coeff m / c₀, hm₁_min m hm⟩ else 0
      let F : MvPolynomial (Fin r) V := ∑ m ∈ F₀.support, MvPolynomial.monomial m (coeffV m)
      have hF_unit : IsUnit (F.coeff m₁) := by
        have h1 : F.coeff m₁ = 1 := by
          dsimp [F]
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m₁]
          · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, coeffV, dif_pos hm₁_supp]
            exact Subtype.ext (div_self hc₀_ne)
          · intro b _ hbm; rw [MvPolynomial.coeff_monomial, if_neg hbm]
          · intro hnm; exact False.elim (hnm hm₁_supp)
        rw [h1]; exact isUnit_one
      have hF_val0 : MvPolynomial.eval₂ fVW w F = 0 := by
        apply Subtype.ext
        have hval_L : ((MvPolynomial.eval₂ fVW w F : W) : L) =
            (algebraMap K L c₀)⁻¹ * MvPolynomial.aeval (fun t : Fin r => (w t : L)) F₀ := by
          have h1 : ((MvPolynomial.eval₂ fVW w F : W) : L) =
              ∑ m ∈ F₀.support, algebraMap K L (F₀.coeff m / c₀) * (m.prod fun t k => (w t : L) ^ k) := by
            dsimp [F]
            rw [eval₂_finset_sum]
            push_cast
            refine Finset.sum_congr rfl fun m hm => ?_
            simp only [MvPolynomial.eval₂_monomial, coeffV, dif_pos hm]
            rw [Subring.coe_mul]
            congr 1
            · exact map_div₀ (algebraMap K L) (F₀.coeff m) c₀
            · simp only [Finsupp.prod]
              push_cast
              rfl
          rw [h1, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [div_eq_inv_mul, map_mul, map_inv₀, mul_assoc, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rw [hval_L, hF₀, mul_zero]
        rfl
      have hr0 : 0 < r := by
        by_contra hr_le
        have hr_eq : r = 0 := by omega
        have hm₁0 : m₁ = 0 := by ext i; exact False.elim (by have := i.2; omega)
        subst hm₁0
        have hF0_eq : F₀ = MvPolynomial.C c₀ := by
          ext d
          have hd : d = 0 := by ext i; exact False.elim (by have := i.2; omega)
          subst hd; simp [c₀]
        rw [hF0_eq, MvPolynomial.aeval_C] at hF₀
        exact hc₀_ne ((map_eq_zero (algebraMap K L)).mp hF₀)
      have hPinit_le : ∀ t : Fin r, Q (emb ⟨0, hr0⟩).castSucc ≤ Q (emb t).castSucc := fun t =>
        Q.monotone (Fin.castSucc_le_castSucc_iff.mpr (emb.monotone (show (⟨0, hr0⟩ : Fin r) ≤ t from Nat.zero_le t.1)))
      exact valuation_no_rel_aux r W
        (fun t => Q (emb t).castSucc) (fun t => Q (emb t).succ)
        (fun t => (Q.step (emb t)).le)
        (fun t ht => by
          have hlt : emb t < emb ⟨t.1 + 1, ht⟩ := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
          have hle : (emb t).succ ≤ (emb ⟨t.1 + 1, ht⟩).castSucc := hlt
          exact Q.monotone hle)
        (fun t => congrArg (PrimeSpectrum.asIdeal (R := V))
          (Finset.mem_filter.mp (I.orderEmbOfFin_mem rfl t)).2)
        w hw_mem hw_nmem
        (Q (emb ⟨0, hr0⟩).castSucc) hPinit_le
        F ⟨m₁, hF_unit⟩ (hF_val0 ▸ Ideal.zero_mem _)
    exact algebraicIndependent_card_le_of_gen s hgen (fun t => (w t : L)) hindep
  calc (Q.length : WithBot ℕ∞)
      = ((I.card + J.card : ℕ) : WithBot ℕ∞) := by rw [hIJ_card]
    _ = (J.card : WithBot ℕ∞) + (I.card : WithBot ℕ∞) := by push_cast; rw [add_comm]
    _ ≤ ringKrullDim V + (s.card : WithBot ℕ∞) := by
        gcongr

/-! ### Module 4: Exact Dimension Formula for 1-Dimensional Integral Domains -/

private def valDim (D : Type) [CommRing D] [IsDomain D] : ℕ∞ :=
  ⨆ (V : ValuationSubring (FractionRing D))
    (_ : (algebraMap D (FractionRing D)).range ≤ V.toSubring)
    (Q : LTSeries (PrimeSpectrum V)), (Q.length : ℕ∞)

private lemma ringKrullDim_top_valuationSubring (K : Type*) [Field K] :
    ringKrullDim (⊤ : ValuationSubring K) = 0 := by
  let e : (⊤ : ValuationSubring K) ≃+* K :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  rw [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_field]

private lemma mvPoly_explicit_chain (K : Type*) [Field K] (n : ℕ) :
    ∃ P : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) K)),
      P.length = n ∧ P.head.asIdeal = ⊥ := by
  let ev : Fin (n + 1) → MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K := fun j =>
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i.1 < j.1 then 0 else MvPolynomial.X i)
  let P : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) K)) :=
    { length := n
      toFun := fun j => ⟨RingHom.ker (ev j), RingHom.ker_isPrime (ev j)⟩
      step := fun j => by
        change RingHom.ker (ev j.castSucc) < RingHom.ker (ev j.succ)
        rw [lt_iff_le_and_ne]
        constructor
        · intro f hf
          rw [RingHom.mem_ker] at hf ⊢
          let st : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
            MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i.1 = j.1 then 0 else MvPolynomial.X i)
          have hcomp : ev j.succ = st.comp (ev j.castSucc) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [ev, st]
            · intro i
              simp only [RingHom.comp_apply, ev, st, MvPolynomial.eval₂Hom_X']
              by_cases hlt : i.1 < j.1
              · have hlt' : i.1 < j.1 + 1 := by omega
                simp [hlt, hlt']
              · by_cases heq : i.1 = j.1
                · have hlt' : i.1 < j.1 + 1 := by omega
                  simp [hlt, hlt', heq]
                · have hnlt' : ¬ i.1 < j.1 + 1 := by omega
                  simp [hlt, hnlt', heq]
          rw [hcomp, RingHom.comp_apply, hf, map_zero]
        · intro heq
          have hmem : MvPolynomial.X j ∈ RingHom.ker (ev j.succ) := by
            simp [ev]
          rw [← heq, RingHom.mem_ker] at hmem
          simp only [ev, MvPolynomial.eval₂Hom_X', Fin.coe_castSucc, lt_irrefl, ↓reduceIte] at hmem
          exact MvPolynomial.X_ne_zero j hmem }
  refine ⟨P, rfl, ?_⟩
  change RingHom.ker (ev 0) = ⊥
  have hev0 : ev 0 = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ev]
    · intro i; simp [ev]
  rw [hev0]
  ext x; simp [RingHom.mem_ker]

private lemma exists_valSubring_for_mvPoly_chain
    {R K : Type} [CommRing R] [Field K]
    (n : ℕ) (P : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) R)))
    (D₀ : Type) [CommRing D₀] [IsDomain D₀]
    (π : MvPolynomial (Fin n) R →+* D₀) (hπ_surj : Function.Surjective π)
    (hπ_ker : RingHom.ker π = (P 0).asIdeal)
    (L : Type) [Field L] [Algebra D₀ L] [IsFractionRing D₀ L]
    [Algebra K L]
    (hC : ∀ r : R, ∃ c : K, algebraMap K L c = algebraMap D₀ L (π (MvPolynomial.C r))) :
    ∃ (W : ValuationSubring L) (Q : LTSeries (PrimeSpectrum W)),
      Q.length = P.length ∧
      (∀ r : R, algebraMap D₀ L (π (MvPolynomial.C r)) ∈ W) ∧
      (Q.length : WithBot ℕ∞) ≤ ringKrullDim (W.comapField (K := K)) + (n : WithBot ℕ∞) := by
  classical
  let φ : MvPolynomial (Fin n) R →+* L := (algebraMap D₀ L).comp π
  have hφ_ker : RingHom.ker φ = (P 0).asIdeal := by
    ext f
    simp only [RingHom.mem_ker, φ, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective D₀ L), ← RingHom.mem_ker, hπ_ker]
  let S : Subring L := φ.range
  let φr : MvPolynomial (Fin n) R →+* S := φ.rangeRestrict
  have hφr_surj : Function.Surjective φr := φ.rangeRestrict_surjective
  have hφr_ker : RingHom.ker φr = (P 0).asIdeal := by
    ext f; simp only [RingHom.mem_ker, ← hφ_ker]; exact Subtype.ext_iff
  have hp0_le : ∀ i : Fin (P.length + 1), (P 0).asIdeal ≤ (P i).asIdeal := fun i =>
    P.monotone (Fin.zero_le i)
  let PS : LTSeries (PrimeSpectrum S) :=
    { length := P.length
      toFun := fun i => ⟨(P i).asIdeal.map φr,
        Ideal.map_isPrime_of_surjective hφr_surj (by rw [hφr_ker]; exact hp0_le i)⟩
      step := fun i => by
        have hlt : (P i.castSucc).asIdeal < (P i.succ).asIdeal := P.step i
        change (P i.castSucc).asIdeal.map φr < (P i.succ).asIdeal.map φr
        rw [lt_iff_le_and_ne]
        refine ⟨Ideal.map_mono hlt.le, fun heq => hlt.ne ?_⟩
        have h1 := Ideal.comap_map_of_surjective φr hφr_surj (P i.castSucc).asIdeal
        have h2 := Ideal.comap_map_of_surjective φr hφr_surj (P i.succ).asIdeal
        have hker : Ideal.comap φr ⊥ = (P 0).asIdeal := hφr_ker
        rw [hker, sup_eq_left.mpr (hp0_le i.castSucc)] at h1
        rw [hker, sup_eq_left.mpr (hp0_le i.succ)] at h2
        rw [← h1, ← h2, heq] }
  have hPS0 : PS.head.asIdeal = ⊥ := by
    change (P 0).asIdeal.map φr = ⊥
    rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
    change (P 0).asIdeal ≤ RingHom.ker φr; rw [hφr_ker]
  obtain ⟨W, hSW, Q, hQLen⟩ := exists_valuationSubring_lifting_chain S PS hPS0
  let s : Finset L := Finset.univ.image (fun i : Fin n => φ (MvPolynomial.X i))
  have hs_card : s.card ≤ n := (Finset.card_image_le).trans (by simp)
  have hgen : adjSF (algebraMap K L).fieldRange (s : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, ⟨b, hb⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors D₀) z
    have hφ_mem : ∀ f : MvPolynomial (Fin n) R, φ f ∈ adjSF (algebraMap K L).fieldRange (s : Set L) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | h_C r =>
        obtain ⟨c, hc⟩ := hC r
        exact le_adjSF _ _ ⟨c, hc⟩
      | h_add p q hp hq => rw [map_add]; exact add_mem hp hq
      | h_X p i hp =>
        rw [map_mul]
        exact mul_mem hp (subset_adjSF _ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
    obtain ⟨pa, hpa⟩ := hπ_surj a
    obtain ⟨pb, hpb⟩ := hπ_surj b
    have hz_eq : z = φ pa / φ pb := by
      have hb_val : (⟨b, hb⟩ : nonZeroDivisors D₀).1 = π pb := hpb.symm
      rw [← hab, IsFractionRing.mk'_eq_div, ← hpa, hb_val]; rfl
    rw [hz_eq]
    exact div_mem (hφ_mem pa) (hφ_mem pb)
  have hbound := valuationSubring_chain_le_add_trdeg (K := K) s hgen W Q
  refine ⟨W, Q, hQLen, fun r => hSW ⟨MvPolynomial.C r, rfl⟩, ?_⟩
  calc (Q.length : WithBot ℕ∞) ≤ ringKrullDim (W.comapField (K := K)) + (s.card : WithBot ℕ∞) := hbound
    _ ≤ ringKrullDim (W.comapField (K := K)) + (n : WithBot ℕ∞) := by gcongr

private lemma ringKrullDim_mvPolynomial_field (K : Type) [Field K] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) K) = n := by
  classical
  apply le_antisymm
  · refine iSup_le fun P => ?_
    haveI : (P 0).asIdeal.IsPrime := (P 0).isPrime
    letI : Algebra K (FractionRing (MvPolynomial (Fin n) K ⧸ (P 0).asIdeal)) :=
      (((algebraMap (MvPolynomial (Fin n) K ⧸ (P 0).asIdeal)
          (FractionRing (MvPolynomial (Fin n) K ⧸ (P 0).asIdeal))).comp
        (Ideal.Quotient.mk (P 0).asIdeal)).comp MvPolynomial.C).toAlgebra
    obtain ⟨W, Q, hQLen, hWC, hbound⟩ :=
      exists_valSubring_for_mvPoly_chain (R := K) (K := K) n P
        (MvPolynomial (Fin n) K ⧸ (P 0).asIdeal)
        (Ideal.Quotient.mk (P 0).asIdeal) Ideal.Quotient.mk_surjective (Ideal.mk_ker (I := (P 0).asIdeal))
        (FractionRing (MvPolynomial (Fin n) K ⧸ (P 0).asIdeal))
        (fun c => ⟨c, rfl⟩)
    have hcomap_top : W.comapField (K := K) = ⊤ := by
      ext c
      simp only [ValuationSubring.mem_top, iff_true]
      exact hWC c
    rw [hQLen, hcomap_top, ringKrullDim_top_valuationSubring, zero_add] at hbound
    exact hbound
  · obtain ⟨P, hPlen, _⟩ := mvPoly_explicit_chain K n
    have hle : (P.length : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K) :=
      le_iSup (fun q : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) K)) => (q.length : WithBot ℕ∞)) P
    rwa [hPlen] at hle

private lemma mvPoly_clear_denom {D : Type} [CommRing D] [IsDomain D] {n : ℕ}
    (g : MvPolynomial (Fin n) (FractionRing D)) :
    ∃ (d : D) (_ : d ≠ 0) (f : MvPolynomial (Fin n) D),
      MvPolynomial.C (algebraMap D (FractionRing D) d) * g = MvPolynomial.map (algebraMap D (FractionRing D)) f := by
  classical
  have hrep : ∀ m : Fin n →₀ ℕ, ∃ a : D, ∃ b : nonZeroDivisors D,
      IsLocalization.mk' (FractionRing D) a b = g.coeff m :=
    fun m => IsLocalization.mk'_surjective (nonZeroDivisors D) (g.coeff m)
  choose a b hab using hrep
  let d : D := ∏ m ∈ g.support, (b m : D)
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ =>
    mem_nonZeroDivisors_iff_ne_zero.mp (b m).2
  let f : MvPolynomial (Fin n) D :=
    ∑ m ∈ g.support, MvPolynomial.monomial m (a m * ∏ k ∈ g.support.erase m, (b k : D))
  refine ⟨d, hd_ne, f, ?_⟩
  ext m
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  dsimp [f]
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ g.support
  · rw [Finset.sum_eq_single m]
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
      have hgm : g.coeff m = algebraMap D (FractionRing D) (a m) / algebraMap D (FractionRing D) (b m : D) := by
        rw [← hab m, IsFractionRing.mk'_eq_div]
      have hbm_ne : algebraMap D (FractionRing D) (b m : D) ≠ 0 := by
        intro h0
        exact mem_nonZeroDivisors_iff_ne_zero.mp (b m).2
          (IsFractionRing.injective D (FractionRing D) (by rw [h0, map_zero]))
      have hd_split : d = (b m : D) * ∏ k ∈ g.support.erase m, (b k : D) :=
        (Finset.mul_prod_erase g.support (fun k => (b k : D)) hm).symm
      rw [hgm, hd_split, map_mul, map_mul]
      field_simp [hbm_ne]
      ring
    · intro k _ hkm; rw [MvPolynomial.coeff_monomial, if_neg hkm]
    · intro hnm; exact False.elim (hnm hm)
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.not_mem_support_iff.mp hm, mul_zero, map_zero]
    · intro k hk; rw [MvPolynomial.coeff_monomial, if_neg (fun (h : k = m) => hm (h ▸ hk))]

private lemma mvPoly_map_ideal_clear {D : Type} [CommRing D] [IsDomain D] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) D))
    (g : MvPolynomial (Fin n) (FractionRing D))
    (hg : g ∈ I.map (MvPolynomial.map (algebraMap D (FractionRing D)))) :
    ∃ (d : D) (_ : d ≠ 0) (f : MvPolynomial (Fin n) D),
      f ∈ I ∧ MvPolynomial.C (algebraMap D (FractionRing D) d) * g =
        MvPolynomial.map (algebraMap D (FractionRing D)) f := by
  let emb := MvPolynomial.map (σ := Fin n) (algebraMap D (FractionRing D))
  refine Submodule.span_induction
    (p := fun x _ => ∃ (d : D) (_ : d ≠ 0) (f : MvPolynomial (Fin n) D),
      f ∈ I ∧ MvPolynomial.C (algebraMap D (FractionRing D) d) * x = emb f)
    ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨f, hfI, rfl⟩
    exact ⟨1, one_ne_zero, f, hfI, by simp [emb]⟩
  · exact ⟨1, one_ne_zero, 0, I.zero_mem, by simp⟩
  · rintro x y _ _ ⟨d₁, hd₁, f₁, hf₁, h₁⟩ ⟨d₂, hd₂, f₂, hf₂, h₂⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, MvPolynomial.C d₂ * f₁ + MvPolynomial.C d₁ * f₂,
      I.add_mem (I.mul_mem_left _ hf₁) (I.mul_mem_left _ hf₂), ?_⟩
    calc MvPolynomial.C (algebraMap D (FractionRing D) (d₁ * d₂)) * (x + y)
        = MvPolynomial.C (algebraMap D (FractionRing D) d₂) *
            (MvPolynomial.C (algebraMap D (FractionRing D) d₁) * x) +
          MvPolynomial.C (algebraMap D (FractionRing D) d₁) *
            (MvPolynomial.C (algebraMap D (FractionRing D) d₂) * y) := by
          rw [map_mul, map_mul]; ring
      _ = MvPolynomial.C (algebraMap D (FractionRing D) d₂) * emb f₁ +
          MvPolynomial.C (algebraMap D (FractionRing D) d₁) * emb f₂ := by rw [h₁, h₂]
      _ = emb (MvPolynomial.C d₂ * f₁ + MvPolynomial.C d₁ * f₂) := by
          simp [emb, map_add, map_mul]
  · rintro a x _ ⟨d₁, hd₁, f₁, hf₁, h₁⟩
    obtain ⟨d₂, hd₂, fa, hfa⟩ := mvPoly_clear_denom a
    refine ⟨d₂ * d₁, mul_ne_zero hd₂ hd₁, fa * f₁, I.mul_mem_left _ hf₁, ?_⟩
    calc MvPolynomial.C (algebraMap D (FractionRing D) (d₂ * d₁)) * (a • x)
        = (MvPolynomial.C (algebraMap D (FractionRing D) d₂) * a) *
          (MvPolynomial.C (algebraMap D (FractionRing D) d₁) * x) := by
          rw [smul_eq_mul, map_mul, map_mul]; ring
      _ = emb fa * emb f₁ := by rw [hfa, h₁]
      _ = emb (fa * f₁) := by rw [map_mul]

private lemma chain_len_le_n_of_last_comap_bot
    {D : Type} [CommRing D] [IsDomain D] {n : ℕ}
    (P : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) D)))
    (hlast : P.last.asIdeal.comap MvPolynomial.C = ⊥) :
    P.length ≤ n := by
  let K := FractionRing D
  let emb : MvPolynomial (Fin n) D →+* MvPolynomial (Fin n) K :=
    MvPolynomial.map (algebraMap D K)
  have hemb_inj : Function.Injective emb :=
    MvPolynomial.map_injective _ (IsFractionRing.injective D K)
  have hcomap_bot : ∀ i : Fin (P.length + 1), (P i).asIdeal.comap MvPolynomial.C = ⊥ := fun i =>
    le_bot_iff.mp ((Ideal.comap_mono (P.monotone (Fin.le_last i))).trans (le_of_eq hlast))
  have hprime : ∀ i : Fin (P.length + 1), ((P i).asIdeal.map emb).IsPrime := by
    intro i
    haveI : (P i).asIdeal.IsPrime := (P i).isPrime
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial (Fin n) K) ∈ (P i).asIdeal.map emb := htop ▸ Submodule.mem_top
      obtain ⟨d, hd0, f, hfI, hfeq⟩ := mvPoly_map_ideal_clear (P i).asIdeal 1 h1
      rw [mul_one] at hfeq
      have hf_eq : f = MvPolynomial.C d := hemb_inj (by simpa [emb] using hfeq.symm)
      have hd_mem : d ∈ (P i).asIdeal.comap MvPolynomial.C := by
        change MvPolynomial.C d ∈ (P i).asIdeal; rwa [← hf_eq]
      rw [hcomap_bot i, Ideal.mem_bot] at hd_mem
      exact hd0 hd_mem
    · intro g₁ g₂ hg
      obtain ⟨d₁, hd₁, f₁, hf₁⟩ := mvPoly_clear_denom g₁
      obtain ⟨d₂, hd₂, f₂, hf₂⟩ := mvPoly_clear_denom g₂
      obtain ⟨d₃, hd₃, h, hhI, hheq⟩ := mvPoly_map_ideal_clear (P i).asIdeal (g₁ * g₂) hg
      have hmul_eq : MvPolynomial.C d₃ * (f₁ * f₂) = MvPolynomial.C (d₁ * d₂) * h := by
        apply hemb_inj
        simp only [emb, map_mul, MvPolynomial.map_C]
        calc MvPolynomial.C (algebraMap D K d₃) * (emb f₁ * emb f₂)
            = MvPolynomial.C (algebraMap D K d₃) *
              ((MvPolynomial.C (algebraMap D K d₁) * g₁) * (MvPolynomial.C (algebraMap D K d₂) * g₂)) := by
              rw [hf₁, hf₂]
          _ = MvPolynomial.C (algebraMap D K d₁) * MvPolynomial.C (algebraMap D K d₂) *
              (MvPolynomial.C (algebraMap D K d₃) * (g₁ * g₂)) := by ring
          _ = MvPolynomial.C (algebraMap D K d₁) * MvPolynomial.C (algebraMap D K d₂) * emb h := by
              rw [hheq]
      have hmemI : MvPolynomial.C d₃ * (f₁ * f₂) ∈ (P i).asIdeal := by
        rw [hmul_eq]; exact Ideal.mul_mem_left _ _ hhI
      have hd₃_nmem : MvPolynomial.C d₃ ∉ (P i).asIdeal := fun hm =>
        hd₃ (by simpa [hcomap_bot i] using (show d₃ ∈ (P i).asIdeal.comap MvPolynomial.C from hm))
      have hf12 : f₁ * f₂ ∈ (P i).asIdeal := ((P i).isPrime.mem_or_mem hmemI).resolve_left hd₃_nmem
      rcases (P i).isPrime.mem_or_mem hf12 with h1 | h2
      · left
        have hd₁_ne : algebraMap D K d₁ ≠ 0 := fun h0 =>
          hd₁ (IsFractionRing.injective D K (by simpa using h0))
        have hg1 : g₁ = MvPolynomial.C (algebraMap D K d₁)⁻¹ * emb f₁ := by
          rw [← hf₁, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd₁_ne, map_one, one_mul]
        rw [hg1]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem emb h1)
      · right
        have hd₂_ne : algebraMap D K d₂ ≠ 0 := fun h0 =>
          hd₂ (IsFractionRing.injective D K (by simpa using h0))
        have hg2 : g₂ = MvPolynomial.C (algebraMap D K d₂)⁻¹ * emb f₂ := by
          rw [← hf₂, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd₂_ne, map_one, one_mul]
        rw [hg2]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem emb h2)
  have hcomap_map : ∀ i : Fin (P.length + 1), ((P i).asIdeal.map emb).comap emb = (P i).asIdeal := by
    intro i
    apply le_antisymm
    · intro f hf
      obtain ⟨d, hd0, h, hhI, hheq⟩ := mvPoly_map_ideal_clear (P i).asIdeal (emb f) hf
      have hcf : MvPolynomial.C d * f = h := hemb_inj (by simpa [emb, map_mul] using hheq)
      have hmem : MvPolynomial.C d * f ∈ (P i).asIdeal := hcf ▸ hhI
      have hd_nmem : MvPolynomial.C d ∉ (P i).asIdeal := fun hm =>
        hd0 (by simpa [hcomap_bot i] using (show d ∈ (P i).asIdeal.comap MvPolynomial.C from hm))
      exact ((P i).isPrime.mem_or_mem hmem).resolve_left hd_nmem
    · exact Ideal.le_comap_map
  let Q : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) K)) :=
    { length := P.length
      toFun := fun i => ⟨(P i).asIdeal.map emb, hprime i⟩
      step := fun i => by
        have hlt : (P i.castSucc).asIdeal < (P i.succ).asIdeal := P.step i
        change (P i.castSucc).asIdeal.map emb < (P i.succ).asIdeal.map emb
        rw [lt_iff_le_and_ne]
        refine ⟨Ideal.map_mono hlt.le, fun heq => hlt.ne ?_⟩
        rw [← hcomap_map i.castSucc, ← hcomap_map i.succ, heq] }
  have hle : (Q.length : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K) :=
    le_iSup (fun q : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) K)) => (q.length : WithBot ℕ∞)) Q
  rw [ringKrullDim_mvPolynomial_field K n] at hle
  exact Nat.cast_le.mp (WithBot.coe_le_coe.mp hle)

private lemma isField_of_isDomain_ringKrullDim_eq_zero
    (D : Type) [CommRing D] [IsDomain D] (h0 : ringKrullDim D = 0) :
    IsField D := by
  refine ⟨exists_pair_ne D, mul_comm, fun {x} hx => ?_⟩
  by_contra hnu
  have hspan_ne_top : Ideal.span {x} ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨u, hu⟩ := htop
    exact hnu ⟨(↑u⁻¹ : D), by rw [← hu, Units.mul_inv]⟩
  obtain ⟨m, hm_max, hxm⟩ := Ideal.exists_le_maximal (Ideal.span {x}) hspan_ne_top
  have hm_ne_bot : m ≠ ⊥ := by
    intro hbot
    have hx_mem : x ∈ m := hxm (Ideal.subset_span (Set.mem_singleton x))
    rw [hbot, Ideal.mem_bot] at hx_mem
    exact hx hx_mem
  let p : LTSeries (PrimeSpectrum D) :=
    { length := 1
      toFun := ![⟨⊥, Ideal.bot_prime⟩, ⟨m, hm_max.isPrime⟩]
      step := fun i => by
        fin_cases i
        change (⊥ : Ideal D) < m
        exact bot_lt_iff_ne_bot.mpr hm_ne_bot }
  have hle : (p.length : WithBot ℕ∞) ≤ ringKrullDim D :=
    le_iSup (fun q : LTSeries (PrimeSpectrum D) => (q.length : WithBot ℕ∞)) p
  rw [h0] at hle
  change ((1 : ℕ∞) : WithBot ℕ∞) ≤ ((0 : ℕ∞) : WithBot ℕ∞) at hle
  exact absurd (WithBot.coe_le_coe.mp hle) (by decide)

private lemma isField_quotient_of_dim_one_ne_bot
    {D : Type} [CommRing D] [IsDomain D] (hD : ringKrullDim D = 1)
    {p : Ideal D} [p.IsPrime] (hp0 : p ≠ ⊥) :
    IsField (D ⧸ p) := by
  have hdim0 : ringKrullDim (D ⧸ p) = 0 := by
    apply le_antisymm _ ringKrullDim_nonneg_of_nontrivial
    refine iSup_le fun Q => ?_
    by_contra hgt
    have hQ1 : 1 ≤ Q.length := by
      have : ¬ (Q.length : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) := hgt
      have : ¬ Q.length ≤ 0 := fun h => this (by exact_mod_cast h)
      omega
    let q0 : Ideal D := (Q 0).asIdeal.comap (Ideal.Quotient.mk p)
    let q1 : Ideal D := (Q ⟨1, by omega⟩).asIdeal.comap (Ideal.Quotient.mk p)
    have hlt01 : (Q 0).asIdeal < (Q ⟨1, by omega⟩).asIdeal :=
      Q.strictMono (Fin.mk_lt_mk.mpr (by show 0 < 1; omega))
    have hq0_lt_q1 : q0 < q1 := lt_of_le_of_ne (Ideal.comap_mono hlt01.le)
      (fun heq => hlt01.ne (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective heq))
    have hp_le_q0 : p ≤ q0 := by
      rw [← Ideal.mk_ker (I := p)]; exact Ideal.comap_mono bot_le
    have hbot_lt_q0 : (⊥ : Ideal D) < q0 := lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hp0) hp_le_q0
    let R : LTSeries (PrimeSpectrum D) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.bot_prime⟩, ⟨q0, Ideal.IsPrime.comap _⟩, ⟨q1, Ideal.IsPrime.comap _⟩]
        step := fun i => by
          fin_cases i
          · exact hbot_lt_q0
          · exact hq0_lt_q1 }
    have hle2 : (R.length : WithBot ℕ∞) ≤ ringKrullDim D :=
      le_iSup (fun r : LTSeries (PrimeSpectrum D) => (r.length : WithBot ℕ∞)) R
    rw [hD] at hle2
    have h21 : (2 : ℕ∞) ≤ 1 := WithBot.coe_le_coe.mp hle2
    exact absurd h21 (by decide)
  exact isField_of_isDomain_ringKrullDim_eq_zero (D ⧸ p) hdim0

private lemma chain_len_le_n_of_head_comap_ne_bot
    {D : Type} [CommRing D] [IsDomain D] (hD : ringKrullDim D = 1) {n : ℕ}
    (P : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) D)))
    (hhead : (P 0).asIdeal.comap MvPolynomial.C ≠ ⊥) :
    P.length ≤ n := by
  let p : Ideal D := (P 0).asIdeal.comap MvPolynomial.C
  haveI : p.IsPrime := Ideal.IsPrime.comap _
  letI : Field (D ⧸ p) := (isField_quotient_of_dim_one_ne_bot hD hhead).toField
  let φ : MvPolynomial (Fin n) D →+* MvPolynomial (Fin n) (D ⧸ p) :=
    MvPolynomial.map (Ideal.Quotient.mk p)
  have hφ_surj : Function.Surjective φ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker_le : ∀ i : Fin (P.length + 1), RingHom.ker φ ≤ (P i).asIdeal := by
    intro i f hf
    have hmem0 : f ∈ (P 0).asIdeal := by
      rw [f.as_sum]
      refine Ideal.sum_mem _ fun d _ => ?_
      rw [MvPolynomial.monomial_eq]
      apply Ideal.mul_mem_right
      have hcd : (φ f).coeff d = 0 := by rw [RingHom.mem_ker.mp hf]; simp
      rw [MvPolynomial.coeff_map] at hcd
      change f.coeff d ∈ p
      exact Ideal.Quotient.eq_zero_iff_mem.mp hcd
    exact P.monotone (Fin.zero_le i) hmem0
  let Q : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) (D ⧸ p))) :=
    { length := P.length
      toFun := fun i => ⟨(P i).asIdeal.map φ,
        Ideal.map_isPrime_of_surjective hφ_surj (hker_le i)⟩
      step := fun i => by
        have hlt : (P i.castSucc).asIdeal < (P i.succ).asIdeal := P.step i
        change (P i.castSucc).asIdeal.map φ < (P i.succ).asIdeal.map φ
        rw [lt_iff_le_and_ne]
        refine ⟨Ideal.map_mono hlt.le, fun heq => hlt.ne ?_⟩
        have h1 := Ideal.comap_map_of_surjective φ hφ_surj (P i.castSucc).asIdeal
        have h2 := Ideal.comap_map_of_surjective φ hφ_surj (P i.succ).asIdeal
        have hbot : Ideal.comap φ ⊥ = RingHom.ker φ := rfl
        rw [hbot, sup_eq_left.mpr (hker_le i.castSucc)] at h1
        rw [hbot, sup_eq_left.mpr (hker_le i.succ)] at h2
        rw [← h1, ← h2, heq] }
  have hle : (Q.length : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) (D ⧸ p)) :=
    le_iSup (fun q : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) (D ⧸ p))) => (q.length : WithBot ℕ∞)) Q
  rw [ringKrullDim_mvPolynomial_field (D ⧸ p) n] at hle
  exact Nat.cast_le.mp (WithBot.coe_le_coe.mp hle)

private lemma chain_len_le_two_mul_add_one
    {D : Type} [CommRing D] [IsDomain D] (hD : ringKrullDim D = 1) {n : ℕ}
    (P : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) D))) :
    P.length ≤ 2 * n + 1 := by
  classical
  by_cases hlast : P.last.asIdeal.comap MvPolynomial.C = ⊥
  · have := chain_len_le_n_of_last_comap_bot P hlast; omega
  · by_cases hhead : (P 0).asIdeal.comap MvPolynomial.C ≠ ⊥
    · have := chain_len_le_n_of_head_comap_ne_bot hD P hhead; omega
    · push_neg at hhead
      have hex : ∃ k : ℕ, ∃ hk : k ≤ P.length, (P ⟨k, by omega⟩).asIdeal.comap MvPolynomial.C ≠ ⊥ :=
        ⟨P.length, le_rfl, hlast⟩
      let k := Nat.find hex
      have hk_spec : ∃ hk : k ≤ P.length, (P ⟨k, by omega⟩).asIdeal.comap MvPolynomial.C ≠ ⊥ :=
        Nat.find_spec hex
      obtain ⟨hk_le, hk_ne⟩ := hk_spec
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have h0_eq : (⟨k, by omega⟩ : Fin (P.length + 1)) = 0 := Fin.ext hk0
        rw [h0_eq] at hk_ne
        exact hk_ne hhead
      have hk_prev : (P ⟨k - 1, by omega⟩).asIdeal.comap MvPolynomial.C = ⊥ := by
        by_contra hne
        exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hne⟩
      let P1 : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) D)) :=
        { length := k - 1
          toFun := fun i => P ⟨i.1, by omega⟩
          step := fun i => P.strictMono (Fin.mk_lt_mk.mpr (by dsimp; omega)) }
      let P2 : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) D)) :=
        { length := P.length - k
          toFun := fun i => P ⟨k + i.1, by omega⟩
          step := fun i => P.strictMono (Fin.mk_lt_mk.mpr (by dsimp; omega)) }
      have h1 : P1.length ≤ n := chain_len_le_n_of_last_comap_bot P1 hk_prev
      have h2 : P2.length ≤ n := chain_len_le_n_of_head_comap_ne_bot hD P2 hk_ne
      dsimp [P1, P2] at h1 h2
      omega

private lemma chain_len_le_add_valDim
    {D : Type} [CommRing D] [IsDomain D] (hD : ringKrullDim D = 1) {n : ℕ}
    (P : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) D))) :
    (P.length : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) + (valDim D : WithBot ℕ∞) := by
  classical
  by_cases hhead : (P 0).asIdeal.comap MvPolynomial.C ≠ ⊥
  · have hle : P.length ≤ n := chain_len_le_n_of_head_comap_ne_bot hD P hhead
    have hle' : (P.length : ℕ∞) ≤ (n : ℕ∞) + valDim D :=
      le_trans (Nat.cast_le.mpr hle) le_self_add
    exact WithBot.coe_le_coe.mpr hle'
  · push_neg at hhead
    haveI : (P 0).asIdeal.IsPrime := (P 0).isPrime
    have hDL_inj : Function.Injective
        (((algebraMap (MvPolynomial (Fin n) D ⧸ (P 0).asIdeal)
            (FractionRing (MvPolynomial (Fin n) D ⧸ (P 0).asIdeal))).comp
          (Ideal.Quotient.mk (P 0).asIdeal)).comp MvPolynomial.C) := by
      intro x y hxy
      have h1 : Ideal.Quotient.mk (P 0).asIdeal (MvPolynomial.C x) =
          Ideal.Quotient.mk (P 0).asIdeal (MvPolynomial.C y) :=
        IsFractionRing.injective (MvPolynomial (Fin n) D ⧸ (P 0).asIdeal) _ hxy
      have h2 : MvPolynomial.C (x - y) ∈ (P 0).asIdeal := by
        rw [map_sub]; exact Ideal.Quotient.eq.mp h1
      have h3 : x - y ∈ (P 0).asIdeal.comap MvPolynomial.C := h2
      rw [hhead, Ideal.mem_bot] at h3
      exact sub_eq_zero.mp h3
    let fKL : FractionRing D →+* FractionRing (MvPolynomial (Fin n) D ⧸ (P 0).asIdeal) :=
      IsFractionRing.lift hDL_inj
    letI : Algebra (FractionRing D) (FractionRing (MvPolynomial (Fin n) D ⧸ (P 0).asIdeal)) :=
      fKL.toAlgebra
    obtain ⟨W, Q, hQLen, hWC, hbound⟩ :=
      exists_valSubring_for_mvPoly_chain (R := D) (K := FractionRing D) n P
        (MvPolynomial (Fin n) D ⧸ (P 0).asIdeal)
        (Ideal.Quotient.mk (P 0).asIdeal) Ideal.Quotient.mk_surjective (Ideal.mk_ker (I := (P 0).asIdeal))
        (FractionRing (MvPolynomial (Fin n) D ⧸ (P 0).asIdeal))
        (fun d => ⟨algebraMap D (FractionRing D) d, IsFractionRing.lift_algebraMap hDL_inj d⟩)
    let V : ValuationSubring (FractionRing D) := W.comapField (K := FractionRing D)
    have hDV : (algebraMap D (FractionRing D)).range ≤ V.toSubring := by
      rintro _ ⟨d, rfl⟩
      change fKL (algebraMap D (FractionRing D) d) ∈ W
      rw [IsFractionRing.lift_algebraMap hDL_inj d]
      exact hWC d
    have hV_le : ringKrullDim V ≤ (valDim D : WithBot ℕ∞) := by
      refine iSup_le fun QV => ?_
      have h1 : (QV.length : ℕ∞) ≤ valDim D :=
        le_iSup_of_le V (le_iSup_of_le hDV (le_iSup (fun q : LTSeries (PrimeSpectrum V) => (q.length : ℕ∞)) QV))
      exact WithBot.coe_le_coe.mpr h1
    rw [hQLen] at hbound
    calc (P.length : WithBot ℕ∞) ≤ ringKrullDim V + (n : WithBot ℕ∞) := hbound
      _ ≤ (valDim D : WithBot ℕ∞) + (n : WithBot ℕ∞) := by gcongr
      _ = (n : WithBot ℕ∞) + (valDim D : WithBot ℕ∞) := add_comm _ _

private lemma one_le_valDim_of_dim_one {D : Type} [CommRing D] [IsDomain D] (hD : ringKrullDim D = 1) :
    1 ≤ valDim D := by
  have hex : ∃ P : LTSeries (PrimeSpectrum D), 1 ≤ P.length := by
    by_contra hall
    push_neg at hall
    have hle0 : ringKrullDim D ≤ 0 := iSup_le fun P => by
      have : P.length = 0 := by have := hall P; omega
      simp [this]
    rw [hD] at hle0
    exact absurd (WithBot.coe_le_coe.mp hle0) (by decide)
  obtain ⟨P, hP1⟩ := hex
  have hP0_bot : (P 0).asIdeal = ⊥ := by
    by_contra hne
    have hlt1 : (P 0).asIdeal < (P ⟨1, by omega⟩).asIdeal :=
      P.strictMono (Fin.mk_lt_mk.mpr (by show 0 < 1; omega))
    let P2 : LTSeries (PrimeSpectrum D) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.bot_prime⟩, P 0, P ⟨1, by omega⟩]
        step := fun i => by
          fin_cases i
          · change (⊥ : Ideal D) < (P 0).asIdeal
            exact bot_lt_iff_ne_bot.mpr hne
          · exact hlt1 }
    have hle2 : (P2.length : WithBot ℕ∞) ≤ ringKrullDim D :=
      le_iSup (fun q : LTSeries (PrimeSpectrum D) => (q.length : WithBot ℕ∞)) P2
    rw [hD] at hle2
    have h21 : (2 : ℕ∞) ≤ 1 := WithBot.coe_le_coe.mp hle2
    exact absurd h21 (by decide)
  let K := FractionRing D
  let S : Subring K := (algebraMap D K).range
  let e : D ≃+* S := RingEquiv.ofBijective (algebraMap D K).rangeRestrict
    ⟨fun x y h => IsFractionRing.injective D K (congrArg Subtype.val h),
     (algebraMap D K).rangeRestrict_surjective⟩
  let PS : LTSeries (PrimeSpectrum S) :=
    { length := P.length
      toFun := fun i => ⟨(P i).asIdeal.map e.toRingHom,
        Ideal.map_isPrime_of_equiv e⟩
      step := fun i => by
        have hlt : (P i.castSucc).asIdeal < (P i.succ).asIdeal := P.step i
        change (P i.castSucc).asIdeal.map e.toRingHom < (P i.succ).asIdeal.map e.toRingHom
        rw [lt_iff_le_and_ne]
        refine ⟨Ideal.map_mono hlt.le, fun heq => hlt.ne ?_⟩
        have h1 := Ideal.comap_map_of_surjective e.toRingHom e.surjective (P i.castSucc).asIdeal
        have h2 := Ideal.comap_map_of_surjective e.toRingHom e.surjective (P i.succ).asIdeal
        have hker : Ideal.comap e.toRingHom ⊥ = ⊥ := by
          ext x; simp only [Ideal.mem_comap, Ideal.mem_bot]
          exact ⟨fun h => e.injective (by simpa using h), fun h => h ▸ map_zero _⟩
        rw [hker, sup_bot_eq] at h1 h2
        rw [← h1, ← h2, heq] }
  have hPS0 : PS.head.asIdeal = ⊥ := by
    change (P 0).asIdeal.map e.toRingHom = ⊥
    rw [hP0_bot, Ideal.map_bot]
  obtain ⟨V, hSV, Q, hQLen⟩ := exists_valuationSubring_lifting_chain S PS hPS0
  have h1 : (Q.length : ℕ∞) ≤ valDim D :=
    le_iSup_of_le V (le_iSup_of_le hSV (le_iSup (fun q : LTSeries (PrimeSpectrum V) => (q.length : ℕ∞)) Q))
  rw [hQLen] at h1
  exact le_trans (by exact_mod_cast hP1) h1

private lemma lower_bound_psi_step
    {D K : Type} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (n : ℕ) (u : Fin n → K) (j : Fin n) :
    RingHom.ker (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap D K))
      (fun i : Fin n => if i.1 < j.castSucc.1 then MvPolynomial.C (u i) else MvPolynomial.X i)) <
    RingHom.ker (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap D K))
      (fun i : Fin n => if i.1 < j.succ.1 then MvPolynomial.C (u i) else MvPolynomial.X i)) := by
  let ψ : Fin (n + 1) → MvPolynomial (Fin n) D →+* MvPolynomial (Fin n) K := fun k =>
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap D K))
      (fun i => if i.1 < k.1 then MvPolynomial.C (u i) else MvPolynomial.X i)
  change RingHom.ker (ψ j.castSucc) < RingHom.ker (ψ j.succ)
  rw [lt_iff_le_and_ne]
  constructor
  · intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    let st : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if i.1 = j.1 then MvPolynomial.C (u i) else MvPolynomial.X i)
    have hcomp : ψ j.succ = st.comp (ψ j.castSucc) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ψ, st]
      · intro i
        simp only [RingHom.comp_apply, ψ, st, MvPolynomial.eval₂Hom_X']
        by_cases hlt : i.1 < j.1
        · have hlt' : i.1 < j.1 + 1 := by omega
          simp [hlt, hlt']
        · by_cases heq : i.1 = j.1
          · have hlt' : i.1 < j.1 + 1 := by omega
            simp [hlt, hlt', heq]
          · have hnlt' : ¬ i.1 < j.1 + 1 := by omega
            simp [hlt, hnlt', heq]
    rw [hcomp, RingHom.comp_apply, hf, map_zero]
  · intro heq
    obtain ⟨a, ⟨b, hb⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors D) (u j)
    have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hmb_ne : algebraMap D K b ≠ 0 := fun h0 =>
      hb_ne (IsFractionRing.injective D K (by rw [h0, map_zero]))
    have hu_eq : u j = algebraMap D K a / algebraMap D K b := by
      rw [← hab, IsFractionRing.mk'_eq_div]
    let g : MvPolynomial (Fin n) D := MvPolynomial.C b * MvPolynomial.X j - MvPolynomial.C a
    have hg_in : g ∈ RingHom.ker (ψ j.succ) := by
      rw [RingHom.mem_ker]
      simp only [g, map_sub, map_mul, ψ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        RingHom.comp_apply, Fin.val_succ, Nat.lt_succ_self, ↓reduceIte, hu_eq, ← MvPolynomial.C_mul,
        mul_div_cancel₀ _ hmb_ne, sub_self]
    rw [← heq, RingHom.mem_ker] at hg_in
    have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single j 1)) hg_in
    simp only [g, map_sub, map_mul, ψ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      RingHom.comp_apply, Fin.coe_castSucc, lt_irrefl, ↓reduceIte, MvPolynomial.coeff_zero,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', MvPolynomial.coeff_C] at hcoeff
    have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single j 1 := by
      intro h0; exact Nat.one_ne_zero (by simpa using (Finsupp.ext_iff.mp h0 j).symm)
    simp [hne0] at hcoeff
    exact hb_ne hcoeff

private lemma lower_bound_comap_step
    {D K : Type} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (n r : ℕ) (hr_n : r ≤ n)
    (V : ValuationSubring K) (hDV : (algebraMap D K).range ≤ V.toSubring)
    (Q' : Fin (r + 2) → PrimeSpectrum V) (hQ'_strict : StrictMono Q') (hQ'0 : (Q' 0).asIdeal = ⊥)
    (u : Fin n → V)
    (hu : ∀ i : Fin n, if hi : i.1 < r then
        u i ∈ (Q' ⟨i.1 + 2, by omega⟩).asIdeal ∧ u i ∉ (Q' ⟨i.1 + 1, by omega⟩).asIdeal
      else u i = 0)
    (t : Fin (r + 1)) :
    let embDV : D →+* V :=
      { toFun := fun d => ⟨algebraMap D K d, hDV ⟨d, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x y)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ x y) }
    let φ : MvPolynomial (Fin n) D →+* V := MvPolynomial.eval₂Hom embDV u
    (Q' t.castSucc).asIdeal.comap φ < (Q' t.succ).asIdeal.comap φ := by
  intro embDV φ
  have hlt : (Q' t.castSucc).asIdeal < (Q' t.succ).asIdeal := hQ'_strict (Fin.castSucc_lt_succ t)
  rw [lt_iff_le_and_ne]
  refine ⟨Ideal.comap_mono hlt.le, fun heq => ?_⟩
  by_cases ht0 : t.1 = 0
  · have ht_zero : t.castSucc = 0 := Fin.ext ht0
    have ht_one : t.succ = ⟨1, by omega⟩ := Fin.ext (by simp [ht0])
    rw [ht_zero, ht_one, hQ'0] at heq
    have hQ1_ne : (Q' ⟨1, by omega⟩).asIdeal ≠ ⊥ := by
      intro hbot
      have hlt01 : (Q' 0).asIdeal < (Q' ⟨1, by omega⟩).asIdeal :=
        hQ'_strict (show (0 : Fin (r + 2)) < ⟨1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by show 0 < 1; omega))
      rw [hbot] at hlt01
      exact not_lt_of_ge bot_le hlt01
    have hex_v : ∃ v : V, v ∈ (Q' ⟨1, by omega⟩).asIdeal ∧ v ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hQ1_ne
      ext x; simp only [Ideal.mem_bot]
      exact ⟨fun hx => hall x hx, fun hx => by rw [hx]; exact Ideal.zero_mem _⟩
    obtain ⟨v, hv_mem, hv_ne⟩ := hex_v
    obtain ⟨a, ⟨b, hb⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors D) (v : K)
    have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hmb_ne : algebraMap D K b ≠ 0 := fun h0 =>
      hb_ne (IsFractionRing.injective D K (by rw [h0, map_zero]))
    have ha_ne : a ≠ 0 := by
      intro ha0
      apply hv_ne
      apply Subtype.ext
      change (v : K) = 0
      rw [← hab, IsFractionRing.mk'_eq_div, ha0, map_zero, zero_div]
    have ha_eq : embDV a = embDV b * v := by
      apply Subtype.ext
      change algebraMap D K a = algebraMap D K b * (v : K)
      rw [← hab, IsFractionRing.mk'_eq_div, mul_div_cancel₀ _ hmb_ne]
    have hCa_in : MvPolynomial.C a ∈ (Q' ⟨1, by omega⟩).asIdeal.comap φ := by
      change φ (MvPolynomial.C a) ∈ (Q' ⟨1, by omega⟩).asIdeal
      simp only [φ, MvPolynomial.eval₂Hom_C, ha_eq]
      exact Ideal.mul_mem_left _ _ hv_mem
    rw [← heq] at hCa_in
    change φ (MvPolynomial.C a) = 0 at hCa_in
    simp only [φ, MvPolynomial.eval₂Hom_C] at hCa_in
    have hma0 : algebraMap D K a = 0 := congrArg Subtype.val hCa_in
    exact ha_ne (IsFractionRing.injective D K (by rw [hma0, map_zero]))
  · let idx : Fin n := ⟨t.1 - 1, by omega⟩
    have hidx_lt : idx.1 < r := by dsimp [idx]; have := t.2; omega
    have hu_idx := hu idx
    simp only [hidx_lt, ↓reduceDIte] at hu_idx
    have hidx1 : (⟨idx.1 + 1, by omega⟩ : Fin (r + 2)) = t.castSucc := Fin.ext (by dsimp [idx]; omega)
    have hidx2 : (⟨idx.1 + 2, by omega⟩ : Fin (r + 2)) = t.succ := Fin.ext (by dsimp [idx]; omega)
    rw [hidx1, hidx2] at hu_idx
    have hX_in : MvPolynomial.X idx ∈ (Q' t.succ).asIdeal.comap φ := by
      change φ (MvPolynomial.X idx) ∈ (Q' t.succ).asIdeal
      simpa [φ] using hu_idx.1
    rw [← heq] at hX_in
    exact hu_idx.2 (by simpa [φ] using hX_in)

private lemma ltSeries_glue {α : Type*} [Preorder α]
    {m k : ℕ} (f : Fin (m + 1) → α) (hf : ∀ i : Fin m, f i.castSucc < f i.succ)
    (g : Fin (k + 1) → α) (hg : ∀ i : Fin k, g i.castSucc < g i.succ)
    (hfg : f (Fin.last m) = g 0) :
    ∃ P : LTSeries α, P.length = m + k := by
  let h : Fin (m + k + 1) → α := fun j =>
    if hj : j.1 ≤ m then f ⟨j.1, by omega⟩ else g ⟨j.1 - m, by omega⟩
  refine ⟨⟨m + k, h, fun j => ?_⟩, rfl⟩
  by_cases hj : j.1 < m
  · have h1 : j.castSucc.1 ≤ m := by simp; omega
    have h2 : j.succ.1 ≤ m := by simp; omega
    change h j.castSucc < h j.succ
    simp only [h, dif_pos h1, dif_pos h2]
    exact hf ⟨j.1, hj⟩
  · by_cases hjeq : j.1 = m
    · have hk : 0 < k := by have := j.2; omega
      have h1 : j.castSucc.1 ≤ m := by simp [hjeq]
      have h2 : ¬ j.succ.1 ≤ m := by simp [hjeq]
      change h j.castSucc < h j.succ
      simp only [h, dif_pos h1, dif_neg h2]
      let z : Fin k := ⟨0, hk⟩
      have hl : (⟨j.castSucc.1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [hjeq])
      have hr : (⟨j.succ.1 - m, by omega⟩ : Fin (k + 1)) = z.succ := Fin.ext (by simp [hjeq, z])
      have hz0 : z.castSucc = (0 : Fin (k + 1)) := Fin.ext rfl
      rw [hl, hr, hfg, ← hz0]
      exact hg z
    · have h1 : ¬ j.castSucc.1 ≤ m := by simp; omega
      have h2 : ¬ j.succ.1 ≤ m := by simp; omega
      change h j.castSucc < h j.succ
      simp only [h, dif_neg h1, dif_neg h2]
      let t : Fin k := ⟨j.1 - m, by have := j.2; omega⟩
      have ht1 : (⟨j.castSucc.1 - m, by omega⟩ : Fin (k + 1)) = t.castSucc := Fin.ext (by simp [t])
      have ht2 : (⟨j.succ.1 - m, by omega⟩ : Fin (k + 1)) = t.succ := Fin.ext (by simp [t]; omega)
      rw [ht1, ht2]
      exact hg t

private lemma lower_bound_of_valuationOverring
    {D K : Type} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K] (n : ℕ)
    (V : ValuationSubring K)
    (hDV : (algebraMap D K).range ≤ V.toSubring)
    (Q : LTSeries (PrimeSpectrum V)) (hQ1 : 1 ≤ Q.length) :
    ((n + min n (Q.length - 1) + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) D) := by
  classical
  let r : ℕ := min n (Q.length - 1)
  have hr_n : r ≤ n := min_le_left _ _
  have hr_Q : r + 1 ≤ Q.length := by omega
  let Q' : Fin (r + 2) → PrimeSpectrum V := fun t =>
    if ht : t.1 = 0 then ⟨⊥, Ideal.bot_prime⟩ else Q ⟨t.1, by omega⟩
  have hQ'_strict : StrictMono Q' := by
    refine Fin.strictMono_iff_lt_succ.mpr fun t => ?_
    by_cases ht : t.1 = 0
    · have ht0 : t.castSucc.1 = 0 := ht
      have ht1 : t.succ.1 ≠ 0 := by simp [ht]
      simp only [Q', dif_pos ht0, dif_neg ht1]
      change (⊥ : Ideal V) < (Q ⟨t.succ.1, by omega⟩).asIdeal
      have h0lt : (0 : Fin (Q.length + 1)) < ⟨t.succ.1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by show 0 < t.succ.1; omega)
      exact lt_of_le_of_lt bot_le (Q.strictMono h0lt)
    · have ht0 : t.castSucc.1 ≠ 0 := ht
      have ht1 : t.succ.1 ≠ 0 := by simp
      simp only [Q', dif_neg ht0, dif_neg ht1]
      exact Q.strictMono (Fin.mk_lt_mk.mpr (by simp))
  have hex_u : ∀ i : Fin n, ∃ x : V,
      if hi : i.1 < r then x ∈ (Q' ⟨i.1 + 2, by omega⟩).asIdeal ∧ x ∉ (Q' ⟨i.1 + 1, by omega⟩).asIdeal
      else x = 0 := by
    intro i
    by_cases hi : i.1 < r
    · have hlt : (Q' ⟨i.1 + 1, by omega⟩).asIdeal < (Q' ⟨i.1 + 2, by omega⟩).asIdeal :=
        hQ'_strict (Fin.mk_lt_mk.mpr (by omega))
      have hex : ∃ x : V, x ∈ (Q' ⟨i.1 + 2, by omega⟩).asIdeal ∧ x ∉ (Q' ⟨i.1 + 1, by omega⟩).asIdeal := by
        by_contra hall
        push_neg at hall
        exact hlt.ne (le_antisymm hlt.le fun x hx => hall x hx)
      obtain ⟨x, hx1, hx2⟩ := hex
      exact ⟨x, by simp [hi, hx1, hx2]⟩
    · exact ⟨0, by simp [hi]⟩
  choose u hu using hex_u
  let embDV : D →+* V :=
    { toFun := fun d => ⟨algebraMap D K d, hDV ⟨d, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  let φ : MvPolynomial (Fin n) D →+* V := MvPolynomial.eval₂Hom embDV u
  let ψ : Fin (n + 1) → MvPolynomial (Fin n) D →+* MvPolynomial (Fin n) K := fun j =>
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap D K))
      (fun i => if i.1 < j.1 then MvPolynomial.C (u i : K) else MvPolynomial.X i)
  have hψ_step : ∀ j : Fin n, RingHom.ker (ψ j.castSucc) < RingHom.ker (ψ j.succ) := fun j =>
    lower_bound_psi_step n (fun i => (u i : K)) j
  have hQ'0 : (Q' 0).asIdeal = ⊥ := by simp [Q']
  have hψn_eq : RingHom.ker (ψ (Fin.last n)) = (Q' 0).asIdeal.comap φ := by
    rw [hQ'0]
    have hcomp : ψ (Fin.last n) = (MvPolynomial.C.comp V.subtype).comp φ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, RingHom.comp_apply]
        simp [ψ, φ, embDV]
        rfl
      · intro i
        rw [RingHom.comp_apply, RingHom.comp_apply]
        simp [ψ, φ, i.2]
        rfl
    ext f
    simp only [RingHom.mem_ker, Ideal.mem_comap, Ideal.mem_bot, hcomp, RingHom.comp_apply]
    have hinj : Function.Injective (MvPolynomial.C.comp V.subtype : V →+* MvPolynomial (Fin n) K) :=
      fun x y hxy => Subtype.ext (MvPolynomial.C_injective (Fin n) K hxy)
    exact map_eq_zero_iff (MvPolynomial.C.comp V.subtype) hinj
  have hQ'_comap_lt : ∀ t : Fin (r + 1),
      (Q' t.castSucc).asIdeal.comap φ < (Q' t.succ).asIdeal.comap φ := fun t =>
    lower_bound_comap_step n r hr_n V hDV Q' hQ'_strict hQ'0 u hu t
  obtain ⟨PChain, hPChain_len⟩ := ltSeries_glue
    (fun j : Fin (n + 1) => (⟨RingHom.ker (ψ j), RingHom.ker_isPrime _⟩ : PrimeSpectrum (MvPolynomial (Fin n) D)))
    (fun j => hψ_step j)
    (fun t : Fin (r + 2) => (⟨(Q' t).asIdeal.comap φ, Ideal.IsPrime.comap _⟩ : PrimeSpectrum (MvPolynomial (Fin n) D)))
    (fun t => hQ'_comap_lt t)
    (PrimeSpectrum.ext hψn_eq)
  have hle : (PChain.length : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) D) :=
    le_iSup (fun q : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) D)) => (q.length : WithBot ℕ∞)) PChain
  have hlen_eq : PChain.length = n + r + 1 := by rw [hPChain_len]; omega
  rwa [hlen_eq] at hle

private lemma ringKrullDim_mvPolynomial_one_dim_domain
    (D : Type) [CommRing D] [IsDomain D] (hD : ringKrullDim D = 1) (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) D) = a (valDim D - 1) n := by
  have h1_le : 1 ≤ valDim D := one_le_valDim_of_dim_one hD
  have hadd_sub : (valDim D - 1) + 1 = valDim D := by
    cases hv : valDim D with
    | top => simp
    | coe m =>
      rw [hv] at h1_le
      have hm : 1 ≤ m := Nat.cast_le.mp h1_le
      norm_cast; omega
  apply le_antisymm
  · refine iSup_le fun P => ?_
    have hle1 : (P.length : WithBot ℕ∞) ≤ ((2 * n + 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast chain_len_le_two_mul_add_one hD P
    have hle2 : (P.length : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) + (valDim D : WithBot ℕ∞) :=
      chain_len_le_add_valDim hD P
    have hmin_eq : ((a (valDim D - 1) n : ℕ) : ℕ∞) =
        min ((2 * n + 1 : ℕ) : ℕ∞) ((n : ℕ∞) + valDim D) := by
      rw [a_coe_eq_min, add_assoc, hadd_sub]
    change (P.length : WithBot ℕ∞) ≤ (((a (valDim D - 1) n : ℕ) : ℕ∞) : WithBot ℕ∞)
    rw [hmin_eq]
    have hle1' : (P.length : ℕ∞) ≤ ((2 * n + 1 : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp hle1
    have hle2' : (P.length : ℕ∞) ≤ (n : ℕ∞) + valDim D := WithBot.coe_le_coe.mp hle2
    exact WithBot.coe_le_coe.mpr (le_min hle1' hle2')
  · -- Lower bound: show a (valDim D - 1) n ≤ ringKrullDim (MvPolynomial (Fin n) D)
    cases hv : valDim D with
    | top =>
      have ha_eq : a (⊤ - 1) n = 2 * n + 1 := by simp [a]
      rw [ha_eq]
      have hex : ∃ V : ValuationSubring (FractionRing D),
          ∃ _ : (algebraMap D (FractionRing D)).range ≤ V.toSubring,
          ∃ Q : LTSeries (PrimeSpectrum V), n + 1 ≤ Q.length := by
        by_contra hall
        push_neg at hall
        have hle_n : valDim D ≤ n :=
          iSup₂_le fun V hDV => iSup_le fun Q => by
            have := hall V hDV Q; exact_mod_cast (show Q.length ≤ n by omega)
        rw [hv] at hle_n
        exact not_le_of_gt (WithTop.coe_lt_top n) hle_n
      obtain ⟨V, hDV, Q, hQn⟩ := hex
      have hlow := lower_bound_of_valuationOverring n V hDV Q (by omega)
      have hmin : n + min n (Q.length - 1) + 1 = 2 * n + 1 := by
        rw [min_eq_left (by omega)]; omega
      rwa [hmin] at hlow
    | coe d =>
      rw [hv] at h1_le
      have hd1 : 1 ≤ d := Nat.cast_le.mp h1_le
      have hex : ∃ V : ValuationSubring (FractionRing D),
          ∃ _ : (algebraMap D (FractionRing D)).range ≤ V.toSubring,
          ∃ Q : LTSeries (PrimeSpectrum V), Q.length = d := by
        by_contra hall
        push_neg at hall
        have hle_pred : valDim D ≤ (d - 1 : ℕ) :=
          iSup₂_le fun V hDV => iSup_le fun Q => by
            have hle_d : (Q.length : ℕ∞) ≤ d := by
              rw [← hv]
              exact le_iSup_of_le V (le_iSup_of_le hDV (le_iSup (fun q : LTSeries (PrimeSpectrum V) => (q.length : ℕ∞)) Q))
            have hqd : Q.length ≤ d := Nat.cast_le.mp hle_d
            have hne := hall V hDV Q
            exact_mod_cast (show Q.length ≤ d - 1 by omega)
        rw [hv] at hle_pred
        have : d ≤ d - 1 := Nat.cast_le.mp hle_pred
        omega
      obtain ⟨V, hDV, Q, hQd⟩ := hex
      have hsub : ((d : ℕ∞) - 1) = ((d - 1 : ℕ) : ℕ∞) := by norm_cast
      rw [hsub, a_coe, ← hQd]
      exact lower_bound_of_valuationOverring n V hDV Q (by omega)

/-! ### Module 5: General 1-Dimensional Commutative Rings -/

private lemma ringKrullDim_mvPolynomial_eq_iSup_quotient
    (A : Type) [CommRing A] [Nontrivial A] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) A) =
      ⨆ p : PrimeSpectrum A, ringKrullDim (MvPolynomial (Fin n) (A ⧸ p.asIdeal)) := by
  apply le_antisymm
  · refine iSup_le fun P => ?_
    let p : PrimeSpectrum A := ⟨(P 0).asIdeal.comap MvPolynomial.C, Ideal.IsPrime.comap _⟩
    let φ : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) (A ⧸ p.asIdeal) :=
      MvPolynomial.map (Ideal.Quotient.mk p.asIdeal)
    have hφ_surj : Function.Surjective φ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
    have hker_le : ∀ i : Fin (P.length + 1), RingHom.ker φ ≤ (P i).asIdeal := by
      intro i f hf
      have hf0 : ∀ d : Fin n →₀ ℕ, f.coeff d ∈ p.asIdeal := by
        intro d
        have hcd : (φ f).coeff d = 0 := by rw [RingHom.mem_ker.mp hf]; simp
        rw [MvPolynomial.coeff_map] at hcd
        exact Ideal.Quotient.eq_zero_iff_mem.mp hcd
      have hmem0 : f ∈ (P 0).asIdeal := by
        rw [f.as_sum]
        refine Ideal.sum_mem _ fun d _ => ?_
        rw [MvPolynomial.monomial_eq]
        exact Ideal.mul_mem_right _ _ (hf0 d)
      exact P.monotone (Fin.zero_le i) hmem0
    let Q : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) (A ⧸ p.asIdeal))) :=
      { length := P.length
        toFun := fun i => ⟨(P i).asIdeal.map φ,
          Ideal.map_isPrime_of_surjective hφ_surj (hker_le i)⟩
        step := fun i => by
          have hlt : (P i.castSucc).asIdeal < (P i.succ).asIdeal := P.step i
          change (P i.castSucc).asIdeal.map φ < (P i.succ).asIdeal.map φ
          rw [lt_iff_le_and_ne]
          refine ⟨Ideal.map_mono hlt.le, fun heq => hlt.ne ?_⟩
          have h1 := Ideal.comap_map_of_surjective φ hφ_surj (P i.castSucc).asIdeal
          have h2 := Ideal.comap_map_of_surjective φ hφ_surj (P i.succ).asIdeal
          have hbot : Ideal.comap φ ⊥ = RingHom.ker φ := rfl
          rw [hbot, sup_eq_left.mpr (hker_le i.castSucc)] at h1
          rw [hbot, sup_eq_left.mpr (hker_le i.succ)] at h2
          rw [← h1, ← h2, heq] }
    calc (P.length : WithBot ℕ∞) = (Q.length : WithBot ℕ∞) := rfl
      _ ≤ ringKrullDim (MvPolynomial (Fin n) (A ⧸ p.asIdeal)) :=
          le_iSup (fun q : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) (A ⧸ p.asIdeal))) =>
            (q.length : WithBot ℕ∞)) Q
      _ ≤ ⨆ q : PrimeSpectrum A, ringKrullDim (MvPolynomial (Fin n) (A ⧸ q.asIdeal)) :=
          le_iSup (fun q : PrimeSpectrum A => ringKrullDim (MvPolynomial (Fin n) (A ⧸ q.asIdeal))) p
  · refine iSup_le fun p => ?_
    exact ringKrullDim_le_of_surjective (MvPolynomial.map (Ideal.Quotient.mk p.asIdeal))
      (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)

private lemma part1_one_dim_ring
    (A : Type) [CommRing A] (h : ringKrullDim A = 1) :
    ∃ k : ℕ∞, ∀ n : ℕ, ringKrullDim (MvPolynomial (Fin n) A) = a k n := by
  haveI : Nontrivial A := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    rw [ringKrullDim_eq_bot_of_subsingleton] at h
    exact WithBot.bot_ne_coe h
  have hex_one : ∃ p : PrimeSpectrum A, ringKrullDim (A ⧸ p.asIdeal) = 1 := by
    have hex_chain : ∃ P : LTSeries (PrimeSpectrum A), 1 ≤ P.length := by
      by_contra hall
      push_neg at hall
      have hle0 : ringKrullDim A ≤ 0 := iSup_le fun P => by
        have : P.length = 0 := by have := hall P; omega
        simp [this]
      rw [h] at hle0
      exact absurd (WithBot.coe_le_coe.mp hle0) (by decide)
    obtain ⟨P, hP1⟩ := hex_chain
    let p : PrimeSpectrum A := P 0
    refine ⟨p, le_antisymm (h ▸ ringKrullDim_quotient_le p.asIdeal) ?_⟩
    let i1 : Fin (P.length + 1) := ⟨1, by omega⟩
    have hlt : (P 0).asIdeal < (P i1).asIdeal := P.strictMono (by
      show (0 : Fin (P.length + 1)).val < i1.val
      simp [i1])
    let q1 : Ideal (A ⧸ p.asIdeal) := (P i1).asIdeal.map (Ideal.Quotient.mk p.asIdeal)
    have hq1_prime : q1.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hlt.le)
    have hq1_ne_bot : q1 ≠ ⊥ := by
      intro hbot
      have hcomap := Ideal.comap_map_of_surjective (Ideal.Quotient.mk p.asIdeal)
        Ideal.Quotient.mk_surjective (P i1).asIdeal
      have hker : Ideal.comap (Ideal.Quotient.mk p.asIdeal) ⊥ = p.asIdeal := Ideal.mk_ker
      rw [hker, sup_eq_left.mpr hlt.le, show Ideal.map (Ideal.Quotient.mk p.asIdeal) (P i1).asIdeal = ⊥ from hbot,
        hker] at hcomap
      exact hlt.ne hcomap
    let Q : LTSeries (PrimeSpectrum (A ⧸ p.asIdeal)) :=
      { length := 1
        toFun := ![⟨⊥, Ideal.bot_prime⟩, ⟨q1, hq1_prime⟩]
        step := fun i => by
          fin_cases i
          change (⊥ : Ideal (A ⧸ p.asIdeal)) < q1
          exact bot_lt_iff_ne_bot.mpr hq1_ne_bot }
    exact le_iSup (fun q : LTSeries (PrimeSpectrum (A ⧸ p.asIdeal)) => (q.length : WithBot ℕ∞)) Q
  let k : ℕ∞ := ⨆ (p : PrimeSpectrum A) (_ : ringKrullDim (A ⧸ p.asIdeal) = 1),
    (valDim (A ⧸ p.asIdeal) - 1)
  refine ⟨k, fun n => ?_⟩
  rw [ringKrullDim_mvPolynomial_eq_iSup_quotient A n]
  apply le_antisymm
  · refine iSup_le fun p => ?_
    have hle1 : ringKrullDim (A ⧸ p.asIdeal) ≤ 1 := by
      rw [← h]; exact ringKrullDim_quotient_le p.asIdeal
    have hnn : 0 ≤ ringKrullDim (A ⧸ p.asIdeal) := ringKrullDim_nonneg_of_nontrivial
    by_cases hp1 : ringKrullDim (A ⧸ p.asIdeal) = 1
    · rw [ringKrullDim_mvPolynomial_one_dim_domain (A ⧸ p.asIdeal) hp1 n]
      have hk_ge : valDim (A ⧸ p.asIdeal) - 1 ≤ k :=
        le_iSup₂ (f := fun (q : PrimeSpectrum A) (_ : ringKrullDim (A ⧸ q.asIdeal) = 1) =>
          valDim (A ⧸ q.asIdeal) - 1) p hp1
      exact_mod_cast a_mono hk_ge n
    · have hp0 : ringKrullDim (A ⧸ p.asIdeal) = 0 := by
        cases hd : ringKrullDim (A ⧸ p.asIdeal) with
        | bot => rw [hd] at hnn; exact False.elim (not_le_of_gt (WithBot.bot_lt_coe 0) hnn)
        | coe d =>
          rw [hd] at hle1 hp1
          cases d with
          | top =>
            exact False.elim (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 1)) hle1)
          | coe m =>
            have hm1 : m ≤ 1 := Nat.cast_le.mp (WithBot.coe_le_coe.mp hle1)
            have hmne : m ≠ 1 := fun hm => hp1 (by rw [hm]; rfl)
            have hm0 : m = 0 := by omega
            rw [hm0]; rfl
      have hfld : IsField (A ⧸ p.asIdeal) := isField_of_isDomain_ringKrullDim_eq_zero _ hp0
      letI : Field (A ⧸ p.asIdeal) := hfld.toField
      rw [ringKrullDim_mvPolynomial_field (A ⧸ p.asIdeal) n]
      have hge : n ≤ a k n := le_trans (Nat.le_succ n) (a_ge_add_one k n)
      exact_mod_cast hge
  · cases hk : k with
    | top =>
      rw [a_top]
      have hsup_top : ∃ p : PrimeSpectrum A, ∃ hp1 : ringKrullDim (A ⧸ p.asIdeal) = 1,
          (n : ℕ∞) ≤ valDim (A ⧸ p.asIdeal) - 1 := by
        by_contra hall
        push_neg at hall
        have hle_n : k ≤ n := iSup₂_le fun p hp1 => le_of_lt (hall p hp1)
        rw [hk] at hle_n
        exact not_le_of_gt (WithTop.coe_lt_top n) hle_n
      obtain ⟨p, hp1, hpn⟩ := hsup_top
      calc ((2 * n + 1 : ℕ) : WithBot ℕ∞)
          = (a (valDim (A ⧸ p.asIdeal) - 1) n : ℕ) := by
            congr 1; unfold a; simp [hpn]
        _ = ringKrullDim (MvPolynomial (Fin n) (A ⧸ p.asIdeal)) :=
            (ringKrullDim_mvPolynomial_one_dim_domain (A ⧸ p.asIdeal) hp1 n).symm
        _ ≤ ⨆ q : PrimeSpectrum A, ringKrullDim (MvPolynomial (Fin n) (A ⧸ q.asIdeal)) :=
            le_iSup (fun q : PrimeSpectrum A => ringKrullDim (MvPolynomial (Fin n) (A ⧸ q.asIdeal))) p
    | coe m =>
      have hex_m : ∃ p : PrimeSpectrum A, ∃ hp1 : ringKrullDim (A ⧸ p.asIdeal) = 1,
          valDim (A ⧸ p.asIdeal) - 1 = m := by
        cases m with
        | zero =>
          obtain ⟨p, hp1⟩ := hex_one
          have hle0 : valDim (A ⧸ p.asIdeal) - 1 ≤ 0 := by
            rw [← Nat.cast_zero, ← hk]
            exact le_iSup₂ (f := fun (q : PrimeSpectrum A) (_ : ringKrullDim (A ⧸ q.asIdeal) = 1) =>
              valDim (A ⧸ q.asIdeal) - 1) p hp1
          exact ⟨p, hp1, le_antisymm hle0 (zero_le _)⟩
        | succ m' =>
          by_contra hall
          push_neg at hall
          have hle_m' : k ≤ (m' : ℕ∞) := by
            refine iSup₂_le fun p hp1 => ?_
            have hle_s : valDim (A ⧸ p.asIdeal) - 1 ≤ (m' + 1 : ℕ) := by
              rw [← hk]
              exact le_iSup₂ (f := fun (q : PrimeSpectrum A) (_ : ringKrullDim (A ⧸ q.asIdeal) = 1) =>
                valDim (A ⧸ q.asIdeal) - 1) p hp1
            have hne := hall p hp1
            cases hv : valDim (A ⧸ p.asIdeal) - 1 with
            | top => rw [hv] at hle_s; exact False.elim (not_le_of_gt (WithTop.coe_lt_top _) hle_s)
            | coe r =>
              rw [hv] at hle_s hne
              have hr : r ≤ m' + 1 := Nat.cast_le.mp hle_s
              have hrne : r ≠ m' + 1 := fun h => hne (by exact_mod_cast h)
              exact_mod_cast (show r ≤ m' by omega)
          rw [hk] at hle_m'
          have : m' + 1 ≤ m' := Nat.cast_le.mp hle_m'
          omega
      obtain ⟨p, hp1, hpm⟩ := hex_m
      calc ((a (m : ℕ∞) n : ℕ) : WithBot ℕ∞)
          = (a (valDim (A ⧸ p.asIdeal) - 1) n : ℕ) := by rw [hpm]
        _ = ringKrullDim (MvPolynomial (Fin n) (A ⧸ p.asIdeal)) :=
            (ringKrullDim_mvPolynomial_one_dim_domain (A ⧸ p.asIdeal) hp1 n).symm
        _ ≤ ⨆ q : PrimeSpectrum A, ringKrullDim (MvPolynomial (Fin n) (A ⧸ q.asIdeal)) :=
            le_iSup (fun q : PrimeSpectrum A => ringKrullDim (MvPolynomial (Fin n) (A ⧸ q.asIdeal))) p

/-! ### Module 6: Part 2 (`D + M` Construction for each `k : ℕ`) -/

private lemma poly_coeff_zero_pow {E : Type*} [Field E] (p : Polynomial E) (n : ℕ) :
    (p ^ n).coeff 0 = (p.coeff 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Polynomial.mul_coeff_zero, ih]

private lemma poly_factor_X {E : Type*} [Field E] (p : Polynomial E) (hp : p ≠ 0) :
    ∃ (e : ℕ) (p' : Polynomial E), p'.coeff 0 ≠ 0 ∧ p = Polynomial.X ^ e * p' := by
  suffices ∀ d : ℕ, ∀ p : Polynomial E, p.natDegree = d → p ≠ 0 →
      ∃ (e : ℕ) (p' : Polynomial E), p'.coeff 0 ≠ 0 ∧ p = Polynomial.X ^ e * p' from
    this p.natDegree p rfl hp
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hn hp
    by_cases h0 : p.coeff 0 ≠ 0
    · exact ⟨0, p, h0, by simp⟩
    · push_neg at h0
      have hdvd : Polynomial.X ∣ p := by
        rw [Polynomial.X_dvd_iff]; exact h0
      obtain ⟨q, hq⟩ := hdvd
      have hq_ne : q ≠ 0 := fun hq0 => hp (by rw [hq, hq0, mul_zero])
      have hq_deg : q.natDegree < d := by
        rw [← hn, hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hq_ne, Polynomial.natDegree_X]
        omega
      obtain ⟨e, p', hp', hqp⟩ := ih q.natDegree hq_deg q rfl hq_ne
      refine ⟨e + 1, p', hp', ?_⟩
      rw [hq, hqp, pow_succ', mul_assoc]

private lemma valDim_eq_of_isFractionRing {D : Type} [CommRing D] [IsDomain D]
    (L : Type) [Field L] [Algebra D L] [IsFractionRing D L] :
    valDim D =
      ⨆ (W : ValuationSubring L)
        (_ : (algebraMap D L).range ≤ W.toSubring)
        (Q : LTSeries (PrimeSpectrum W)), (Q.length : ℕ∞) := by
  let e : FractionRing D ≃+* L :=
    (IsLocalization.algEquiv (nonZeroDivisors D) (FractionRing D) L).toRingEquiv
  have he_alg : ∀ d : D, e (algebraMap D (FractionRing D) d) = algebraMap D L d := fun d =>
    AlgEquiv.commutes (IsLocalization.algEquiv (nonZeroDivisors D) (FractionRing D) L) d
  have he_symm_alg : ∀ d : D, e.symm (algebraMap D L d) = algebraMap D (FractionRing D) d := fun d =>
    e.injective (by rw [e.apply_symm_apply, he_alg])
  apply le_antisymm
  · refine iSup₂_le fun V hDV => iSup_le fun Q => ?_
    let W : ValuationSubring L :=
      { toSubring := V.toSubring.comap e.symm.toRingHom
        mem_or_inv_mem' := fun x => by
          rcases V.mem_or_inv_mem (e.symm x) with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [map_inv₀] using h) }
    have hDW : (algebraMap D L).range ≤ W.toSubring := by
      rintro _ ⟨d, rfl⟩
      change e.symm (algebraMap D L d) ∈ V
      rw [he_symm_alg d]
      exact hDV ⟨d, rfl⟩
    let eVW : V ≃+* W :=
      { toFun := fun x => ⟨e x.1, by change e.symm (e x.1) ∈ V; simp [x.2]⟩
        invFun := fun y => ⟨e.symm y.1, y.2⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        map_mul' := fun _ _ => Subtype.ext (map_mul e _ _)
        map_add' := fun _ _ => Subtype.ext (map_add e _ _) }
    let QW : LTSeries (PrimeSpectrum W) :=
      { length := Q.length
        toFun := fun i => ⟨(Q i).asIdeal.map eVW.toRingHom, Ideal.map_isPrime_of_equiv eVW⟩
        step := fun i => by
          have hlt := Q.step i
          change (Q i.castSucc).asIdeal.map eVW.toRingHom < (Q i.succ).asIdeal.map eVW.toRingHom
          rw [lt_iff_le_and_ne]
          refine ⟨Ideal.map_mono hlt.le, fun heq => hlt.ne ?_⟩
          have h1 := Ideal.comap_map_of_surjective eVW.toRingHom eVW.surjective (Q i.castSucc).asIdeal
          have h2 := Ideal.comap_map_of_surjective eVW.toRingHom eVW.surjective (Q i.succ).asIdeal
          have hker : Ideal.comap eVW.toRingHom ⊥ = ⊥ := by
            ext x; simp only [Ideal.mem_comap, Ideal.mem_bot]
            exact ⟨fun h => eVW.injective (h.trans (map_zero eVW).symm), fun h => h ▸ map_zero _⟩
          rw [hker, sup_bot_eq] at h1 h2
          exact PrimeSpectrum.ext (by rw [← h1, ← h2, heq]) }
    exact le_iSup_of_le W (le_iSup_of_le hDW (le_iSup (fun q : LTSeries (PrimeSpectrum W) => (q.length : ℕ∞)) QW))
  · refine iSup₂_le fun W hDW => iSup_le fun Q => ?_
    let V : ValuationSubring (FractionRing D) :=
      { toSubring := W.toSubring.comap e.toRingHom
        mem_or_inv_mem' := fun x => by
          rcases W.mem_or_inv_mem (e x) with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [map_inv₀] using h) }
    have hDV : (algebraMap D (FractionRing D)).range ≤ V.toSubring := by
      rintro _ ⟨d, rfl⟩
      change e (algebraMap D (FractionRing D) d) ∈ W
      rw [he_alg d]
      exact hDW ⟨d, rfl⟩
    let eWV : W ≃+* V :=
      { toFun := fun y => ⟨e.symm y.1, by change e (e.symm y.1) ∈ W; simp [y.2]⟩
        invFun := fun x => ⟨e x.1, x.2⟩
        left_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        right_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        map_mul' := fun _ _ => Subtype.ext (map_mul e.symm _ _)
        map_add' := fun _ _ => Subtype.ext (map_add e.symm _ _) }
    let QV : LTSeries (PrimeSpectrum V) :=
      { length := Q.length
        toFun := fun i => ⟨(Q i).asIdeal.map eWV.toRingHom, Ideal.map_isPrime_of_equiv eWV⟩
        step := fun i => by
          have hlt := Q.step i
          change (Q i.castSucc).asIdeal.map eWV.toRingHom < (Q i.succ).asIdeal.map eWV.toRingHom
          rw [lt_iff_le_and_ne]
          refine ⟨Ideal.map_mono hlt.le, fun heq => hlt.ne ?_⟩
          have h1 := Ideal.comap_map_of_surjective eWV.toRingHom eWV.surjective (Q i.castSucc).asIdeal
          have h2 := Ideal.comap_map_of_surjective eWV.toRingHom eWV.surjective (Q i.succ).asIdeal
          have hker : Ideal.comap eWV.toRingHom ⊥ = ⊥ := by
            ext x; simp only [Ideal.mem_comap, Ideal.mem_bot]
            exact ⟨fun h => eWV.injective (h.trans (map_zero eWV).symm), fun h => h ▸ map_zero _⟩
          rw [hker, sup_bot_eq] at h1 h2
          exact PrimeSpectrum.ext (by rw [← h1, ← h2, heq]) }
    exact le_iSup_of_le V (le_iSup_of_le hDV (le_iSup (fun q : LTSeries (PrimeSpectrum V) => (q.length : ℕ∞)) QV))

private lemma dvr_embP_ne_zero {E L : Type} [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L]
    {q : Polynomial E} (hq0 : q.coeff 0 ≠ 0) :
    algebraMap (Polynomial E) L q ≠ 0 := by
  intro h0
  have hq : q = 0 := IsFractionRing.injective (Polynomial E) L (by rw [h0, map_zero])
  exact hq0 (by simp [hq])

private def dvrSubringAux (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L] : Subring L where
  carrier := {z : L | ∃ p q : Polynomial E, q.coeff 0 ≠ 0 ∧
    z = algebraMap (Polynomial E) L p / algebraMap (Polynomial E) L q}
  mul_mem' := by
    rintro x y ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂, by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hq₁ hq₂, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * q₂ + q₁ * p₂, q₁ * q₂, by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hq₁ hq₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ (dvr_embP_ne_zero hq₁) (dvr_embP_ne_zero hq₂)]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

private lemma dvrSubring_mem_or_inv_mem (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L] (z : L) :
    z ∈ dvrSubringAux E L ∨ z⁻¹ ∈ dvrSubringAux E L := by
  obtain ⟨a, ⟨b, hb⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial E)) z
  have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hz_eq : z = algebraMap (Polynomial E) L a / algebraMap (Polynomial E) L b := by
    rw [← hab, IsFractionRing.mk'_eq_div]
  by_cases ha : a = 0
  · left
    have hz0 : z = 0 := by rw [hz_eq, ha, map_zero, zero_div]
    exact ⟨0, 1, by simp, by simp [hz0]⟩
  · obtain ⟨ea, a', ha', ha_eq⟩ := poly_factor_X a ha
    obtain ⟨eb, b', hb', hb_eq⟩ := poly_factor_X b hb_ne
    have hX_ne : algebraMap (Polynomial E) L Polynomial.X ≠ 0 := fun h0 =>
      Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial E) L (by rw [h0, map_zero]))
    rcases le_total eb ea with hle | hle
    · left
      refine ⟨Polynomial.X ^ (ea - eb) * a', b', hb', ?_⟩
      rw [hz_eq, ha_eq, hb_eq, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      have hpow : algebraMap (Polynomial E) L Polynomial.X ^ ea =
          algebraMap (Polynomial E) L Polynomial.X ^ eb *
            algebraMap (Polynomial E) L Polynomial.X ^ (ea - eb) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero eb hX_ne) (dvr_embP_ne_zero hb')) (dvr_embP_ne_zero hb'), hpow]
      ring
    · right
      refine ⟨Polynomial.X ^ (eb - ea) * b', a', ha', ?_⟩
      rw [hz_eq, inv_div, ha_eq, hb_eq, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      have hpow : algebraMap (Polynomial E) L Polynomial.X ^ eb =
          algebraMap (Polynomial E) L Polynomial.X ^ ea *
            algebraMap (Polynomial E) L Polynomial.X ^ (eb - ea) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero ea hX_ne) (dvr_embP_ne_zero ha')) (dvr_embP_ne_zero ha'), hpow]
      ring

private def dvrSubring (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L] : ValuationSubring L :=
  { toSubring := dvrSubringAux E L
    mem_or_inv_mem' := dvrSubring_mem_or_inv_mem E L }

private lemma dvrEval0_wd {E L : Type} [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L]
    {p₁ q₁ p₂ q₂ : Polynomial E} (hq₁ : q₁.coeff 0 ≠ 0) (hq₂ : q₂.coeff 0 ≠ 0)
    (hdiv : algebraMap (Polynomial E) L p₁ / algebraMap (Polynomial E) L q₁ =
      algebraMap (Polynomial E) L p₂ / algebraMap (Polynomial E) L q₂) :
    p₁.coeff 0 / q₁.coeff 0 = p₂.coeff 0 / q₂.coeff 0 := by
  have hmul : p₁ * q₂ = p₂ * q₁ := by
    apply IsFractionRing.injective (Polynomial E) L
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (dvr_embP_ne_zero hq₁) (dvr_embP_ne_zero hq₂)).mp hdiv
  have hc0 := congrArg (fun g : Polynomial E => g.coeff 0) hmul
  dsimp only at hc0
  rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero] at hc0
  exact (div_eq_div_iff hq₁ hq₂).mpr hc0

private def dvrEval0Fun (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L]
    (z : dvrSubring E L) : E :=
  let p := Classical.choose z.2
  let q := Classical.choose (Classical.choose_spec z.2)
  p.coeff 0 / q.coeff 0

private lemma dvrEval0Fun_eq {E L : Type} [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L]
    (z : dvrSubring E L) (p q : Polynomial E) (hq : q.coeff 0 ≠ 0)
    (hz : (z : L) = algebraMap (Polynomial E) L p / algebraMap (Polynomial E) L q) :
    dvrEval0Fun E L z = p.coeff 0 / q.coeff 0 := by
  dsimp [dvrEval0Fun]
  have hspec := Classical.choose_spec (Classical.choose_spec z.2)
  exact dvrEval0_wd hspec.1 hq (hspec.2.symm.trans hz)

private def dvrEval0 (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L] :
    dvrSubring E L →+* E where
  toFun := dvrEval0Fun E L
  map_one' := by rw [dvrEval0Fun_eq 1 1 1 (by simp) (by simp)]; simp
  map_mul' := fun x y => by
    change dvrEval0Fun E L (x * y) = dvrEval0Fun E L x * dvrEval0Fun E L y
    obtain ⟨p₁, q₁, hq₁, hx⟩ := x.2
    obtain ⟨p₂, q₂, hq₂, hy⟩ := y.2
    rw [dvrEval0Fun_eq x p₁ q₁ hq₁ hx, dvrEval0Fun_eq y p₂ q₂ hq₂ hy]
    have hxy : ((x * y : dvrSubring E L) : L) =
        algebraMap (Polynomial E) L (p₁ * p₂) / algebraMap (Polynomial E) L (q₁ * q₂) := by
      change (x : L) * (y : L) = _
      rw [hx, hy, map_mul, map_mul, div_mul_div_comm]
    rw [dvrEval0Fun_eq (x * y) (p₁ * p₂) (q₁ * q₂)
      (by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hq₁ hq₂) hxy]
    rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, div_mul_div_comm]
  map_zero' := by
    change dvrEval0Fun E L 0 = 0
    rw [dvrEval0Fun_eq 0 0 1 (by simp) (by simp)]; simp
  map_add' := fun x y => by
    change dvrEval0Fun E L (x + y) = dvrEval0Fun E L x + dvrEval0Fun E L y
    obtain ⟨p₁, q₁, hq₁, hx⟩ := x.2
    obtain ⟨p₂, q₂, hq₂, hy⟩ := y.2
    rw [dvrEval0Fun_eq x p₁ q₁ hq₁ hx, dvrEval0Fun_eq y p₂ q₂ hq₂ hy]
    have hxy : ((x + y : dvrSubring E L) : L) =
        algebraMap (Polynomial E) L (p₁ * q₂ + q₁ * p₂) / algebraMap (Polynomial E) L (q₁ * q₂) := by
      change (x : L) + (y : L) = _
      rw [hx, hy, map_add, map_mul, map_mul, map_mul,
        div_add_div _ _ (dvr_embP_ne_zero hq₁) (dvr_embP_ne_zero hq₂)]
    rw [dvrEval0Fun_eq (x + y) (p₁ * q₂ + q₁ * p₂) (q₁ * q₂)
      (by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hq₁ hq₂) hxy]
    rw [Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
      Polynomial.mul_coeff_zero, div_add_div _ _ hq₁ hq₂]

private lemma dvrEval0_eq {E L : Type} [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L]
    (z : dvrSubring E L) (p q : Polynomial E) (hq : q.coeff 0 ≠ 0)
    (hz : (z : L) = algebraMap (Polynomial E) L p / algebraMap (Polynomial E) L q) :
    dvrEval0 E L z = p.coeff 0 / q.coeff 0 :=
  dvrEval0Fun_eq z p q hq hz

private lemma dvrEval0_surj (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L] :
    Function.Surjective (dvrEval0 E L) := by
  intro e
  have heV : algebraMap (Polynomial E) L (Polynomial.C e) ∈ dvrSubring E L :=
    ⟨Polynomial.C e, 1, by simp, by simp⟩
  refine ⟨⟨algebraMap (Polynomial E) L (Polynomial.C e), heV⟩, ?_⟩
  rw [dvrEval0_eq ⟨algebraMap (Polynomial E) L (Polynomial.C e), heV⟩ (Polynomial.C e) 1 (by simp) (by simp)]
  simp

private def dmSubring (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L]
    (embQE : ℚ →+* E) : Subring L where
  carrier := {z : L | ∃ hz : z ∈ dvrSubring E L, dvrEval0 E L ⟨z, hz⟩ ∈ embQE.range}
  mul_mem' := by
    rintro x y ⟨hxV, hxQ⟩ ⟨hyV, hyQ⟩
    refine ⟨mul_mem hxV hyV, ?_⟩
    have : (⟨x * y, mul_mem hxV hyV⟩ : dvrSubring E L) = ⟨x, hxV⟩ * ⟨y, hyV⟩ := rfl
    rw [this, map_mul]; exact mul_mem hxQ hyQ
  one_mem' := ⟨(dvrSubring E L).one_mem, by
    have : (⟨1, (dvrSubring E L).one_mem⟩ : dvrSubring E L) = 1 := rfl
    rw [this, map_one]; exact one_mem _⟩
  add_mem' := by
    rintro x y ⟨hxV, hxQ⟩ ⟨hyV, hyQ⟩
    refine ⟨add_mem hxV hyV, ?_⟩
    have : (⟨x + y, add_mem hxV hyV⟩ : dvrSubring E L) = ⟨x, hxV⟩ + ⟨y, hyV⟩ := rfl
    rw [this, map_add]; exact add_mem hxQ hyQ
  zero_mem' := ⟨(dvrSubring E L).zero_mem, by
    have : (⟨0, (dvrSubring E L).zero_mem⟩ : dvrSubring E L) = 0 := rfl
    rw [this, map_zero]; exact zero_mem _⟩
  neg_mem' := by
    rintro x ⟨hxV, hxQ⟩
    refine ⟨neg_mem hxV, ?_⟩
    have : (⟨-x, neg_mem hxV⟩ : dvrSubring E L) = -⟨x, hxV⟩ := rfl
    rw [this, map_neg]; exact neg_mem hxQ

private lemma dmSubring_le_dvr (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L] (embQE : ℚ →+* E) :
    dmSubring E L embQE ≤ (dvrSubring E L).toSubring := fun _ hx => hx.1

private lemma dmSubring_X_mem (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L] (embQE : ℚ →+* E) :
    algebraMap (Polynomial E) L Polynomial.X ∈ dmSubring E L embQE := by
  have hXV : algebraMap (Polynomial E) L Polynomial.X ∈ dvrSubring E L :=
    ⟨Polynomial.X, 1, by simp, by simp⟩
  refine ⟨hXV, ?_⟩
  have h0 : dvrEval0 E L ⟨algebraMap (Polynomial E) L Polynomial.X, hXV⟩ = 0 := by
    rw [dvrEval0_eq ⟨algebraMap (Polynomial E) L Polynomial.X, hXV⟩ Polynomial.X 1 (by simp) (by simp)]
    simp
  rw [h0]; exact zero_mem _

private lemma ringKrullDim_dmSubring (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L] (embQE : ℚ →+* E) :
    ringKrullDim (dmSubring E L embQE) = 1 := by
  let V := dvrSubring E L
  let D := dmSubring E L embQE
  let evD : D →+* E := (dvrEval0 E L).comp (Subring.inclusion (dmSubring_le_dvr E L embQE))
  let M_D : Ideal D := RingHom.ker evD
  have hMD_prime : M_D.IsPrime := RingHom.ker_isPrime evD
  have hX_mem_D : algebraMap (Polynomial E) L Polynomial.X ∈ D := dmSubring_X_mem E L embQE
  have hX_mem_MD : (⟨algebraMap (Polynomial E) L Polynomial.X, hX_mem_D⟩ : D) ∈ M_D := by
    change dvrEval0 E L ⟨algebraMap (Polynomial E) L Polynomial.X, hX_mem_D.1⟩ = 0
    rw [dvrEval0_eq ⟨algebraMap (Polynomial E) L Polynomial.X, hX_mem_D.1⟩ Polynomial.X 1 (by simp) (by simp)]
    simp
  have hMD_ne_bot : M_D ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hX_mem_MD
    have h0 : algebraMap (Polynomial E) L Polynomial.X = 0 := congrArg Subtype.val hX_mem_MD
    exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial E) L (by rw [h0, map_zero]))
  have hunit_of_not_MD : ∀ x : D, x ∉ M_D → IsUnit x := by
    intro x hxM
    have hx_ev_ne : evD x ≠ 0 := fun h0 => hxM h0
    obtain ⟨c, hc⟩ := x.2.2
    obtain ⟨p, q, hq0, hxeq⟩ := x.2.1
    have hp0 : p.coeff 0 ≠ 0 := by
      intro hpz
      apply hx_ev_ne
      change dvrEval0 E L ⟨x.1, x.2.1⟩ = 0
      rw [dvrEval0_eq ⟨x.1, x.2.1⟩ p q hq0 hxeq, hpz, zero_div]
    have hxinvV : (x : L)⁻¹ ∈ V := ⟨q, p, hp0, by rw [hxeq, inv_div]⟩
    have hxinv_eq : (⟨(x : L)⁻¹, hxinvV⟩ : dvrSubring E L).1 =
        algebraMap (Polynomial E) L q / algebraMap (Polynomial E) L p := by
      change (x : L)⁻¹ = _; rw [hxeq, inv_div]
    have hxinv_ev : dvrEval0 E L ⟨(x : L)⁻¹, hxinvV⟩ = embQE c⁻¹ := by
      rw [dvrEval0_eq ⟨(x : L)⁻¹, hxinvV⟩ q p hp0 hxinv_eq]
      have h1 : p.coeff 0 / q.coeff 0 = embQE c := by
        rw [← dvrEval0_eq ⟨x.1, x.2.1⟩ p q hq0 hxeq]; exact hc.symm
      rw [map_inv₀, ← h1, inv_div]
    have hxinvD : (x : L)⁻¹ ∈ D := ⟨hxinvV, ⟨c⁻¹, hxinv_ev.symm⟩⟩
    have hx_ne : (x : L) ≠ 0 := fun h0 => hp0 (by
      have hdiv0 : algebraMap (Polynomial E) L p / algebraMap (Polynomial E) L q = 0 := hxeq.symm.trans h0
      have hp0' : p = 0 := IsFractionRing.injective (Polynomial E) L
        (by rw [(div_eq_zero_iff.mp hdiv0).resolve_right (dvr_embP_ne_zero hq0), map_zero])
      simp [hp0'])
    exact isUnit_iff_exists_inv.mpr ⟨⟨(x : L)⁻¹, hxinvD⟩, Subtype.ext (mul_inv_cancel₀ hx_ne)⟩
  have hprime_eq_MD : ∀ P : Ideal D, P.IsPrime → P ≠ ⊥ → P = M_D := by
    intro P hP hP0
    apply le_antisymm
    · intro x hxP
      by_contra hxM
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hxP (hunit_of_not_MD x hxM))
    · intro y hyM
      have hex_x : ∃ x : D, x ∈ P ∧ x ≠ 0 := by
        by_contra hall; push_neg at hall
        apply hP0; ext x; simp only [Ideal.mem_bot]
        exact ⟨fun hx => hall x hx, fun hx => hx ▸ P.zero_mem⟩
      obtain ⟨x, hxP, hx_ne⟩ := hex_x
      have hxM : x ∈ M_D := by
        by_contra hnm
        exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hxP (hunit_of_not_MD x hnm))
      obtain ⟨p, q, hq0, hxeq⟩ := x.2.1
      obtain ⟨r, s, hs0, hyeq⟩ := y.2.1
      have hp_ne : p ≠ 0 := fun hp0 => hx_ne (Subtype.ext (by
        change (x : L) = 0; rw [hxeq, hp0, map_zero, zero_div]))
      have hp_c0 : p.coeff 0 = 0 := by
        have h0 : p.coeff 0 / q.coeff 0 = 0 := by
          rw [← dvrEval0_eq ⟨x.1, x.2.1⟩ p q hq0 hxeq]; exact hxM
        exact (div_eq_zero_iff.mp h0).resolve_right hq0
      have hr_c0 : r.coeff 0 = 0 := by
        have h0 : r.coeff 0 / s.coeff 0 = 0 := by
          rw [← dvrEval0_eq ⟨y.1, y.2.1⟩ r s hs0 hyeq]; exact hyM
        exact (div_eq_zero_iff.mp h0).resolve_right hs0
      obtain ⟨e, p', hp'0, hp_fac⟩ := poly_factor_X p hp_ne
      obtain ⟨r', hr_fac⟩ := Polynomial.X_dvd_iff.mpr hr_c0
      have hden0 : (p' * s ^ (e + 1)).coeff 0 ≠ 0 := by
        rw [Polynomial.mul_coeff_zero, poly_coeff_zero_pow]
        exact mul_ne_zero hp'0 (pow_ne_zero _ hs0)
      have hnum0 : (Polynomial.X * r' ^ (e + 1) * q).coeff 0 = 0 := by
        rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, zero_mul]
      let z : L := algebraMap (Polynomial E) L (Polynomial.X * r' ^ (e + 1) * q) /
        algebraMap (Polynomial E) L (p' * s ^ (e + 1))
      have hzV : z ∈ V := ⟨Polynomial.X * r' ^ (e + 1) * q, p' * s ^ (e + 1), hden0, rfl⟩
      have hzD : z ∈ D := ⟨hzV, by
        have h0 : dvrEval0 E L ⟨z, hzV⟩ = 0 := by
          rw [dvrEval0_eq ⟨z, hzV⟩ _ _ hden0 rfl, hnum0, zero_div]
        rw [h0]; exact zero_mem _⟩
      have hy_pow : y ^ (e + 1) = x * ⟨z, hzD⟩ := by
        apply Subtype.ext
        change (y : L) ^ (e + 1) = (x : L) * z
        rw [hxeq, hyeq, hp_fac, hr_fac]
        dsimp [z]
        simp only [map_mul, map_pow, div_pow, mul_pow]
        have hX_ne : algebraMap (Polynomial E) L Polynomial.X ≠ 0 := fun h0 =>
          Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial E) L (by rw [h0, map_zero]))
        have hpow : algebraMap (Polynomial E) L Polynomial.X ^ (e + 1) =
            algebraMap (Polynomial E) L Polynomial.X ^ e * algebraMap (Polynomial E) L Polynomial.X :=
          pow_succ _ e
        rw [hpow]
        field_simp [dvr_embP_ne_zero hq0, dvr_embP_ne_zero hs0, dvr_embP_ne_zero hp'0,
          pow_ne_zero e hX_ne, hX_ne]
        ring
      have hy_pow_mem : y ^ (e + 1) ∈ P := by rw [hy_pow]; exact Ideal.mul_mem_right _ P hxP
      exact hP.mem_of_pow_mem (e + 1) hy_pow_mem
  apply le_antisymm
  · refine iSup_le fun P => ?_
    by_contra hgt
    have hP2 : 2 ≤ P.length := by
      have : ¬ (P.length : WithBot ℕ∞) ≤ ((1 : ℕ) : WithBot ℕ∞) := hgt
      have : ¬ P.length ≤ 1 := fun h => this (by exact_mod_cast h)
      omega
    have h1_ne : (P ⟨1, by omega⟩).asIdeal ≠ ⊥ := by
      intro hbot
      have hlt : (P 0).asIdeal < (P ⟨1, by omega⟩).asIdeal :=
        P.strictMono (show (0 : Fin (P.length + 1)) < ⟨1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by show 0 < 1; omega))
      rw [hbot] at hlt
      exact not_lt_of_ge bot_le hlt
    have h2_ne : (P ⟨2, by omega⟩).asIdeal ≠ ⊥ := by
      intro hbot
      have hlt : (P ⟨1, by omega⟩).asIdeal < (P ⟨2, by omega⟩).asIdeal :=
        P.strictMono (show (⟨1, by omega⟩ : Fin (P.length + 1)) < ⟨2, by omega⟩ from
          Fin.mk_lt_mk.mpr (by omega))
      rw [hbot] at hlt
      exact not_lt_of_ge bot_le hlt
    have heq1 := hprime_eq_MD (P ⟨1, by omega⟩).asIdeal (P ⟨1, by omega⟩).isPrime h1_ne
    have heq2 := hprime_eq_MD (P ⟨2, by omega⟩).asIdeal (P ⟨2, by omega⟩).isPrime h2_ne
    have hlt12 := P.strictMono (show (⟨1, by omega⟩ : Fin (P.length + 1)) < ⟨2, by omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    exact hlt12.ne (PrimeSpectrum.ext (heq1.trans heq2.symm))
  · let P1 : LTSeries (PrimeSpectrum D) :=
      { length := 1
        toFun := ![⟨⊥, Ideal.bot_prime⟩, ⟨M_D, hMD_prime⟩]
        step := fun i => by
          fin_cases i
          change (⊥ : Ideal D) < M_D
          exact bot_lt_iff_ne_bot.mpr hMD_ne_bot }
    exact le_iSup (fun q : LTSeries (PrimeSpectrum D) => (q.length : WithBot ℕ∞)) P1

private lemma isFractionRing_dmSubring (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L] (embQE : ℚ →+* E) :
    IsFractionRing (dmSubring E L embQE) L := by
  let D := dmSubring E L embQE
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨x, hx⟩
    have hx0 : x ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hx
    exact isUnit_iff_ne_zero.mpr (fun h0 => hx0 (Subtype.ext h0))
  · intro z
    obtain ⟨a, ⟨b, hb⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial E)) z
    have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hX_mul_mem : ∀ g : Polynomial E, algebraMap (Polynomial E) L (Polynomial.X * g) ∈ D := fun g => by
      have hgV : algebraMap (Polynomial E) L (Polynomial.X * g) ∈ dvrSubring E L :=
        ⟨Polynomial.X * g, 1, by simp, by simp⟩
      refine ⟨hgV, ?_⟩
      have h0 : dvrEval0 E L ⟨algebraMap (Polynomial E) L (Polynomial.X * g), hgV⟩ = 0 := by
        rw [dvrEval0_eq ⟨algebraMap (Polynomial E) L (Polynomial.X * g), hgV⟩ (Polynomial.X * g) 1 (by simp) (by simp)]
        simp
      rw [h0]; exact zero_mem _
    have hXb_ne : (⟨algebraMap (Polynomial E) L (Polynomial.X * b), hX_mul_mem b⟩ : D) ≠ 0 := by
      intro h0
      have hval : algebraMap (Polynomial E) L (Polynomial.X * b) = 0 := congrArg Subtype.val h0
      have h1 : Polynomial.X * b = 0 := IsFractionRing.injective (Polynomial E) L (by rw [hval, map_zero])
      exact (mul_eq_zero.mp h1).elim Polynomial.X_ne_zero hb_ne
    refine ⟨(⟨algebraMap (Polynomial E) L (Polynomial.X * a), hX_mul_mem a⟩,
      ⟨⟨algebraMap (Polynomial E) L (Polynomial.X * b), hX_mul_mem b⟩, mem_nonZeroDivisors_iff_ne_zero.mpr hXb_ne⟩), ?_⟩
    change z * algebraMap (Polynomial E) L (Polynomial.X * b) = algebraMap (Polynomial E) L (Polynomial.X * a)
    have hmb_ne : algebraMap (Polynomial E) L b ≠ 0 := fun h0 =>
      hb_ne (IsFractionRing.injective (Polynomial E) L (by rw [h0, map_zero]))
    rw [← hab, IsFractionRing.mk'_eq_div, map_mul, map_mul]
    field_simp [hmb_ne]
    ring
  · intro x y hxy
    exact ⟨1, by simp [Subtype.ext hxy]⟩

private lemma valDim_dmSubring_le (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L]
    (embQE : ℚ →+* E) (sE : Finset E)
    (hgenE : adjSF embQE.fieldRange (sE : Set E) = ⊤) :
    valDim (dmSubring E L embQE) ≤ (sE.card + 1 : ℕ) := by
  classical
  haveI : IsFractionRing (dmSubring E L embQE) L := isFractionRing_dmSubring E L embQE
  rw [valDim_eq_of_isFractionRing (D := dmSubring E L embQE) L]
  let fEL : E →+* L := (algebraMap (Polynomial E) L).comp Polynomial.C
  let embQL : ℚ →+* L := fEL.comp embQE
  letI : Algebra ℚ L := embQL.toAlgebra
  refine iSup₂_le fun W hDW => iSup_le fun Q => ?_
  have hQW : W.comapField (K := ℚ) = ⊤ := by
    ext q
    simp only [ValuationSubring.mem_top, iff_true]
    have hq_eq : embQL q = algebraMap (Polynomial E) L (Polynomial.C (embQE q)) / algebraMap (Polynomial E) L 1 := by
      rw [map_one, div_one]; rfl
    have hqV : embQL q ∈ dvrSubring E L := ⟨Polynomial.C (embQE q), 1, by simp, hq_eq⟩
    have hqD : embQL q ∈ dmSubring E L embQE := ⟨hqV, ⟨q, by
      rw [dvrEval0_eq ⟨embQL q, hqV⟩ (Polynomial.C (embQE q)) 1 (by simp) hq_eq]
      simp⟩⟩
    exact hDW ⟨⟨embQL q, hqD⟩, rfl⟩
  let s : Finset L := insert (algebraMap (Polynomial E) L Polynomial.X) (sE.image fEL)
  have hs_card : s.card ≤ sE.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hgen : adjSF (algebraMap ℚ L).fieldRange (s : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hE_mem : ∀ e : E, fEL e ∈ adjSF (algebraMap ℚ L).fieldRange (s : Set L) := by
      let T : Subfield E := (adjSF (algebraMap ℚ L).fieldRange (s : Set L)).comap fEL
      have hle : adjSF embQE.fieldRange (sE : Set E) ≤ T := by
        rw [adjSF, Subfield.closure_le]
        rintro e (⟨q, rfl⟩ | he)
        · exact le_adjSF _ _ ⟨q, rfl⟩
        · exact subset_adjSF _ _ (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, Finset.mem_coe.mp he, rfl⟩)))
      intro e
      have : e ∈ T := hle (by rw [hgenE]; trivial)
      exact this
    have hP_mem : ∀ p : Polynomial E, algebraMap (Polynomial E) L p ∈ adjSF (algebraMap ℚ L).fieldRange (s : Set L) := by
      intro p
      induction p using Polynomial.induction_on' with
      | h_add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | h_monomial d c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        exact mul_mem (hE_mem c) (pow_mem (subset_adjSF _ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))) d)
    obtain ⟨a, ⟨b, hb⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial E)) z
    have hz_eq : z = algebraMap (Polynomial E) L a / algebraMap (Polynomial E) L b := by
      rw [← hab, IsFractionRing.mk'_eq_div]
    rw [hz_eq]
    exact div_mem (hP_mem a) (hP_mem b)
  have hbound := valuationSubring_chain_le_add_trdeg (K := ℚ) s hgen W Q
  rw [hQW, ringKrullDim_top_valuationSubring, zero_add] at hbound
  exact WithBot.coe_le_coe.mp (hbound.trans (by exact_mod_cast hs_card))

private lemma valDim_dmSubring_ge (E L : Type) [Field E] [Field L]
    [Algebra (Polynomial E) L] [IsFractionRing (Polynomial E) L]
    (embQE : ℚ →+* E) (Wbar : ValuationSubring E)
    (hQWbar : embQE.range ≤ Wbar.toSubring)
    (Qbar : LTSeries (PrimeSpectrum Wbar)) :
    ((Qbar.length + 1 : ℕ) : ℕ∞) ≤ valDim (dmSubring E L embQE) := by
  haveI : IsFractionRing (dmSubring E L embQE) L := isFractionRing_dmSubring E L embQE
  rw [valDim_eq_of_isFractionRing (D := dmSubring E L embQE) L]
  let V := dvrSubring E L
  let WSub : Subring L :=
    { carrier := {z : L | ∃ hz : z ∈ V, dvrEval0 E L ⟨z, hz⟩ ∈ Wbar}
      mul_mem' := by
        rintro x y ⟨hxV, hxW⟩ ⟨hyV, hyW⟩
        refine ⟨mul_mem hxV hyV, ?_⟩
        have : (⟨x * y, mul_mem hxV hyV⟩ : V) = ⟨x, hxV⟩ * ⟨y, hyV⟩ := rfl
        rw [this, map_mul]; exact mul_mem hxW hyW
      one_mem' := ⟨V.one_mem, by
        have : (⟨1, V.one_mem⟩ : V) = 1 := rfl
        rw [this, map_one]; exact Wbar.one_mem⟩
      add_mem' := by
        rintro x y ⟨hxV, hxW⟩ ⟨hyV, hyW⟩
        refine ⟨add_mem hxV hyV, ?_⟩
        have : (⟨x + y, add_mem hxV hyV⟩ : V) = ⟨x, hxV⟩ + ⟨y, hyV⟩ := rfl
        rw [this, map_add]; exact add_mem hxW hyW
      zero_mem' := ⟨V.zero_mem, by
        have : (⟨0, V.zero_mem⟩ : V) = 0 := rfl
        rw [this, map_zero]; exact Wbar.zero_mem⟩
      neg_mem' := by
        rintro x ⟨hxV, hxW⟩
        refine ⟨neg_mem hxV, ?_⟩
        have : (⟨-x, neg_mem hxV⟩ : V) = -⟨x, hxV⟩ := rfl
        rw [this, map_neg]; exact neg_mem hxW }
  let W : ValuationSubring L :=
    { WSub with
      mem_or_inv_mem' := fun x => by
        by_cases hxV : x ∈ V
        · by_cases hxW : dvrEval0 E L ⟨x, hxV⟩ ∈ Wbar
          · exact Or.inl ⟨hxV, hxW⟩
          · right
            have hx_ev_ne : dvrEval0 E L ⟨x, hxV⟩ ≠ 0 := fun h0 => hxW (h0 ▸ Wbar.zero_mem)
            have ⟨p, q, hq0, hxeq⟩ : ∃ p q : Polynomial E, q.coeff 0 ≠ 0 ∧
                x = algebraMap (Polynomial E) L p / algebraMap (Polynomial E) L q := hxV
            have hp0 : p.coeff 0 ≠ 0 := by
              intro hpz; apply hx_ev_ne
              rw [dvrEval0_eq ⟨x, hxV⟩ p q hq0 hxeq, hpz, zero_div]
            have hxinvV : x⁻¹ ∈ V := ⟨q, p, hp0, by rw [hxeq, inv_div]⟩
            have hinv_eq : (⟨x⁻¹, hxinvV⟩ : dvrSubring E L).1 =
                algebraMap (Polynomial E) L q / algebraMap (Polynomial E) L p := by
              change x⁻¹ = _; rw [hxeq, inv_div]
            have hinv_ev : dvrEval0 E L ⟨x⁻¹, hxinvV⟩ = (dvrEval0 E L ⟨x, hxV⟩)⁻¹ := by
              rw [dvrEval0_eq ⟨x⁻¹, hxinvV⟩ q p hp0 hinv_eq,
                dvrEval0_eq ⟨x, hxV⟩ p q hq0 hxeq, inv_div]
            refine ⟨hxinvV, ?_⟩
            rw [hinv_ev]
            exact (Wbar.mem_or_inv_mem (dvrEval0 E L ⟨x, hxV⟩)).resolve_left hxW
        · right
          have hxinvV : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hxV
          have hinv_ev0 : dvrEval0 E L ⟨x⁻¹, hxinvV⟩ = 0 := by
            by_contra hne
            have ⟨p, q, hq0, hxeq⟩ : ∃ p q : Polynomial E, q.coeff 0 ≠ 0 ∧
                x⁻¹ = algebraMap (Polynomial E) L p / algebraMap (Polynomial E) L q := hxinvV
            have hp0 : p.coeff 0 ≠ 0 := by
              intro hpz; apply hne
              rw [dvrEval0_eq ⟨x⁻¹, hxinvV⟩ p q hq0 hxeq, hpz, zero_div]
            have hxV' : x ∈ V := ⟨q, p, hp0, by
              have := congrArg Inv.inv hxeq; simpa [inv_div] using this⟩
            exact hxV hxV'
          exact ⟨hxinvV, hinv_ev0 ▸ Wbar.zero_mem⟩ }
  have hDW : (algebraMap (dmSubring E L embQE) L).range ≤ W.toSubring := by
    rintro _ ⟨⟨x, hxV, c, hc⟩, rfl⟩
    refine ⟨hxV, ?_⟩
    change dvrEval0 E L ⟨x, hxV⟩ ∈ Wbar
    rw [← hc]
    exact hQWbar ⟨c, rfl⟩
  let πW : W →+* Wbar :=
    { toFun := fun z => ⟨dvrEval0 E L ⟨z.1, z.2.1⟩, z.2.2⟩
      map_one' := Subtype.ext (map_one (dvrEval0 E L))
      map_mul' := fun x y => Subtype.ext (map_mul (dvrEval0 E L) ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩)
      map_zero' := Subtype.ext (map_zero (dvrEval0 E L))
      map_add' := fun x y => Subtype.ext (map_add (dvrEval0 E L) ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩) }
  have hπW_surj : Function.Surjective πW := by
    intro y
    obtain ⟨v, hv⟩ := dvrEval0_surj E L y.1
    refine ⟨⟨v.1, v.2, hv.symm ▸ y.2⟩, Subtype.ext hv⟩
  let QWFun : Fin (Qbar.length + 2) → PrimeSpectrum W :=
    Fin.cases ⟨⊥, Ideal.bot_prime⟩ (fun j => ⟨(Qbar j).asIdeal.comap πW, Ideal.IsPrime.comap _⟩)
  let QW : LTSeries (PrimeSpectrum W) :=
    { length := Qbar.length + 1
      toFun := QWFun
      step := fun i => by
        refine Fin.cases ?_ ?_ i
        · change (⊥ : Ideal W) < (Qbar 0).asIdeal.comap πW
          rw [bot_lt_iff_ne_bot]
          intro hbot
          have hXW : algebraMap (Polynomial E) L Polynomial.X ∈ W :=
            hDW ⟨⟨algebraMap (Polynomial E) L Polynomial.X, dmSubring_X_mem E L embQE⟩, rfl⟩
          have hX_ker : (⟨algebraMap (Polynomial E) L Polynomial.X, hXW⟩ : W) ∈ (Qbar 0).asIdeal.comap πW := by
            change πW ⟨algebraMap (Polynomial E) L Polynomial.X, hXW⟩ ∈ (Qbar 0).asIdeal
            have h0 : πW ⟨algebraMap (Polynomial E) L Polynomial.X, hXW⟩ = 0 := Subtype.ext (by
              change dvrEval0 E L ⟨algebraMap (Polynomial E) L Polynomial.X, hXW.1⟩ = 0
              rw [dvrEval0_eq ⟨algebraMap (Polynomial E) L Polynomial.X, hXW.1⟩ Polynomial.X 1 (by simp) (by simp)]
              simp)
            rw [h0]; exact Ideal.zero_mem _
          rw [hbot, Ideal.mem_bot] at hX_ker
          have hval : algebraMap (Polynomial E) L Polynomial.X = 0 := congrArg Subtype.val hX_ker
          exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial E) L (by rw [hval, map_zero]))
        · intro j
          change (Qbar j.castSucc).asIdeal.comap πW < (Qbar j.succ).asIdeal.comap πW
          have hlt : (Qbar j.castSucc).asIdeal < (Qbar j.succ).asIdeal :=
            Qbar.strictMono (Fin.castSucc_lt_succ j)
          rw [lt_iff_le_and_ne]
          exact ⟨Ideal.comap_mono hlt.le,
            fun heq => hlt.ne (Ideal.comap_injective_of_surjective πW hπW_surj heq)⟩ }
  exact le_iSup_of_le W (le_iSup_of_le hDW (le_iSup (fun q : LTSeries (PrimeSpectrum W) => (q.length : ℕ∞)) QW))

private lemma baseField_gen_and_valSubring (k : ℕ) :
    let E := FractionRing (MvPolynomial (Fin k) ℚ)
    let embQE : ℚ →+* E := (algebraMap (MvPolynomial (Fin k) ℚ) E).comp MvPolynomial.C
    (∃ sE : Finset E, sE.card ≤ k ∧ adjSF embQE.fieldRange (sE : Set E) = ⊤) ∧
    (∃ (Wbar : ValuationSubring E), embQE.range ≤ Wbar.toSubring ∧
      ∃ Qbar : LTSeries (PrimeSpectrum Wbar), Qbar.length = k) := by
  classical
  dsimp only
  constructor
  · let sE : Finset (FractionRing (MvPolynomial (Fin k) ℚ)) :=
      Finset.univ.image (fun i : Fin k => algebraMap (MvPolynomial (Fin k) ℚ) _ (MvPolynomial.X i))
    refine ⟨sE, (Finset.card_image_le).trans (by simp), ?_⟩
    rw [eq_top_iff]
    intro e _
    obtain ⟨a, ⟨b, hb⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin k) ℚ)) e
    have hmv : ∀ f : MvPolynomial (Fin k) ℚ,
        algebraMap (MvPolynomial (Fin k) ℚ) (FractionRing (MvPolynomial (Fin k) ℚ)) f ∈
          adjSF (((algebraMap (MvPolynomial (Fin k) ℚ) (FractionRing (MvPolynomial (Fin k) ℚ))).comp MvPolynomial.C).fieldRange)
            (sE : Set (FractionRing (MvPolynomial (Fin k) ℚ))) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | h_C c => exact le_adjSF _ _ ⟨c, rfl⟩
      | h_add p q hp hq => rw [map_add]; exact add_mem hp hq
      | h_X p i hp =>
        rw [map_mul]
        exact mul_mem hp (subset_adjSF _ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
    have he_eq : e = algebraMap (MvPolynomial (Fin k) ℚ) (FractionRing (MvPolynomial (Fin k) ℚ)) a /
        algebraMap (MvPolynomial (Fin k) ℚ) (FractionRing (MvPolynomial (Fin k) ℚ)) b := by
      rw [← hab, IsFractionRing.mk'_eq_div]
    rw [he_eq]
    exact div_mem (hmv a) (hmv b)
  · obtain ⟨P_mv, hPmv_len, hPmv0⟩ := mvPoly_explicit_chain ℚ k
    let S_E : Subring (FractionRing (MvPolynomial (Fin k) ℚ)) :=
      (algebraMap (MvPolynomial (Fin k) ℚ) (FractionRing (MvPolynomial (Fin k) ℚ))).range
    let eSE : MvPolynomial (Fin k) ℚ ≃+* S_E :=
      RingEquiv.ofBijective (algebraMap (MvPolynomial (Fin k) ℚ) (FractionRing (MvPolynomial (Fin k) ℚ))).rangeRestrict
        ⟨fun x y h => IsFractionRing.injective _ _ (congrArg Subtype.val h),
         (algebraMap (MvPolynomial (Fin k) ℚ) (FractionRing (MvPolynomial (Fin k) ℚ))).rangeRestrict_surjective⟩
    let PSE : LTSeries (PrimeSpectrum S_E) :=
      { length := P_mv.length
        toFun := fun i => ⟨(P_mv i).asIdeal.map eSE.toRingHom, Ideal.map_isPrime_of_equiv eSE⟩
        step := fun i => by
          have hlt := P_mv.step i
          change (P_mv i.castSucc).asIdeal.map eSE.toRingHom < (P_mv i.succ).asIdeal.map eSE.toRingHom
          rw [lt_iff_le_and_ne]
          refine ⟨Ideal.map_mono hlt.le, fun heq => hlt.ne ?_⟩
          have h1 := Ideal.comap_map_of_surjective eSE.toRingHom eSE.surjective (P_mv i.castSucc).asIdeal
          have h2 := Ideal.comap_map_of_surjective eSE.toRingHom eSE.surjective (P_mv i.succ).asIdeal
          have hker : Ideal.comap eSE.toRingHom ⊥ = ⊥ := by
            ext x; simp only [Ideal.mem_comap, Ideal.mem_bot]
            exact ⟨fun h => eSE.injective (h.trans (map_zero eSE).symm), fun h => h ▸ map_zero _⟩
          rw [hker, sup_bot_eq] at h1 h2
          exact PrimeSpectrum.ext (by rw [← h1, ← h2, heq]) }
    have hPSE0 : PSE.head.asIdeal = ⊥ := by
      change (P_mv.head).asIdeal.map eSE.toRingHom = ⊥
      rw [hPmv0, Ideal.map_bot]
    obtain ⟨Wbar, hSEW, Qbar, hQbarLen⟩ := exists_valuationSubring_lifting_chain S_E PSE hPSE0
    refine ⟨Wbar, ?_, Qbar, hQbarLen.trans hPmv_len⟩
    rintro _ ⟨c, rfl⟩
    exact hSEW ⟨MvPolynomial.C c, rfl⟩

private lemma part2_exists_one_dim_ring (k : ℕ) :
    ∃ (A : Type) (_ : CommRing A) (_ : ringKrullDim A = 1),
      ∀ n : ℕ, ringKrullDim (MvPolynomial (Fin n) A) = a k n := by
  let embQE : ℚ →+* FractionRing (MvPolynomial (Fin k) ℚ) :=
    (algebraMap (MvPolynomial (Fin k) ℚ) (FractionRing (MvPolynomial (Fin k) ℚ))).comp MvPolynomial.C
  let D := dmSubring (FractionRing (MvPolynomial (Fin k) ℚ))
    (FractionRing (Polynomial (FractionRing (MvPolynomial (Fin k) ℚ)))) embQE
  have hdimD : ringKrullDim D = 1 :=
    ringKrullDim_dmSubring (FractionRing (MvPolynomial (Fin k) ℚ))
      (FractionRing (Polynomial (FractionRing (MvPolynomial (Fin k) ℚ)))) embQE
  obtain ⟨⟨sE, hsE_card, hsE_gen⟩, ⟨Wbar, hQWbar, Qbar, hQbar_len⟩⟩ := baseField_gen_and_valSubring k
  have hval_le : valDim D ≤ (k + 1 : ℕ) :=
    (valDim_dmSubring_le (FractionRing (MvPolynomial (Fin k) ℚ))
      (FractionRing (Polynomial (FractionRing (MvPolynomial (Fin k) ℚ))))
      embQE sE hsE_gen).trans (by exact_mod_cast Nat.add_le_add_right hsE_card 1)
  have hval_ge : ((k + 1 : ℕ) : ℕ∞) ≤ valDim D := by
    have h := valDim_dmSubring_ge (FractionRing (MvPolynomial (Fin k) ℚ))
      (FractionRing (Polynomial (FractionRing (MvPolynomial (Fin k) ℚ))))
      embQE Wbar hQWbar Qbar
    rwa [hQbar_len] at h
  have hvalDimD : valDim D = (k + 1 : ℕ) := le_antisymm hval_le hval_ge
  refine ⟨D, inferInstance, hdimD, fun n => ?_⟩
  rw [ringKrullDim_mvPolynomial_one_dim_domain D hdimD n, hvalDimD]
  have hsub : (((k + 1 : ℕ) : ℕ∞) - 1) = (k : ℕ∞) := by norm_cast
  rw [hsub]

end DimSeq

/--
Let $A$ be a commutative ring with identity, $\dim A = 1$.
Then all possible sequences for \(a_n = dim A[x_1, \ldots, x_n] ( n \in \mathbb{N})\) are exactly the sequences of the form:
\(a_n = 2n+1\) if \(n \le k\) else \(a_n = n + k + 1\), for some \(k \in \mathbb{N} \cup \{+\infty\}\).
-/
theorem dimension_sequences_of_one_dimensional_rings :
    (∀ (A : Type) [CommRing A] (h : ringKrullDim A = 1),
      ∃ (k : ℕ∞), (∀ (n : ℕ), ringKrullDim (MvPolynomial (Fin n) A) = a k n)) ∧
    (∀ (k : ℕ), ∃ (A : Type) (_ : CommRing A) (h : ringKrullDim A = 1),
      (∀ (n : ℕ), ringKrullDim (MvPolynomial (Fin n) A) = a k n)):= by
  exact ⟨fun A _ h => part1_one_dim_ring A h, fun k => part2_exists_one_dim_ring k⟩
