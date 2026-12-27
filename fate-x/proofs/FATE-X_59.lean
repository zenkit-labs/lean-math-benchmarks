import Mathlib

namespace FateX59

private def w (α : ℝ) (s : Fin 2 →₀ ℕ) : ℝ :=
  (s 0 : ℝ) + α * (s 1 : ℝ)

private lemma w_add (α : ℝ) (s t : Fin 2 →₀ ℕ) : w α (s + t) = w α s + w α t := by
  simp only [w, Finsupp.coe_add, Pi.add_apply, Nat.cast_add]
  ring

private lemma w_zero (α : ℝ) : w α 0 = 0 := by
  simp [w]

private lemma w_inj {α : ℝ} (h_irr : Irrational α) : Function.Injective (w α) := by
  intro s t hst
  have hst' : (s 0 : ℝ) + α * (s 1 : ℝ) = (t 0 : ℝ) + α * (t 1 : ℝ) := hst
  have h1 : s 1 = t 1 := by
    by_contra hne
    have hden : (s 1 : ℝ) - (t 1 : ℝ) ≠ 0 := by
      intro h0
      have h0' : (s 1 : ℝ) = (t 1 : ℝ) := sub_eq_zero.mp h0
      exact hne (by exact_mod_cast h0')
    let q : ℚ := ((t 0 : ℚ) - (s 0 : ℚ)) / ((s 1 : ℚ) - (t 1 : ℚ))
    have hrat : (q : ℝ) = α := by
      dsimp only [q]
      push_cast
      rw [div_eq_iff hden]
      linarith
    exact h_irr ⟨q, hrat⟩
  have h0 : s 0 = t 0 := by
    rw [h1] at hst'
    have h0' : (s 0 : ℝ) = (t 0 : ℝ) := by linarith
    exact_mod_cast h0'
  ext i
  fin_cases i
  · exact h0
  · exact h1

private noncomputable def v0 (α : ℝ) {k : Type} [Field k] (f : MvPolynomial (Fin 2) k) : WithTop ℝ :=
  Finset.inf (Finset.image (fun s : Fin 2 →₀ ℕ => ((s 0 + α * s 1) : WithTop ℝ)) f.support) id

private lemma v0_eq_w (α : ℝ) {k : Type} [Field k] (f : MvPolynomial (Fin 2) k) :
    v0 α f = Finset.inf (Finset.image (fun s => (w α s : WithTop ℝ)) f.support) id :=
  rfl

private lemma v0_zero (α : ℝ) {k : Type} [Field k] : v0 α (0 : MvPolynomial (Fin 2) k) = ⊤ := by
  simp [v0]

private lemma v0_one (α : ℝ) {k : Type} [Field k] : v0 α (1 : MvPolynomial (Fin 2) k) = 0 := by
  have hsupp : (1 : MvPolynomial (Fin 2) k).support = {0} := by
    ext s
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one, Finset.mem_singleton]
    by_cases hs : s = 0
    · subst hs; simp
    · simp [Ne.symm hs, hs]
  rw [v0_eq_w, hsupp]
  simp [w_zero]

private lemma v0_min (α : ℝ) {k : Type} [Field k] (f : MvPolynomial (Fin 2) k) (hf : f ≠ 0) :
    ∃ s ∈ f.support, v0 α f = (w α s : WithTop ℝ) ∧ ∀ t ∈ f.support, w α s ≤ w α t := by
  classical
  have hne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
  have hne' : (f.support.image (w α)).Nonempty := hne.image (w α)
  let m := (f.support.image (w α)).min' hne'
  have hm_mem : m ∈ f.support.image (w α) := Finset.min'_mem _ hne'
  rcases Finset.mem_image.mp hm_mem with ⟨s, hs, hws⟩
  refine ⟨s, hs, ?_, ?_⟩
  · apply le_antisymm
    · rw [v0_eq_w]
      exact Finset.inf_le (Finset.mem_image_of_mem _ hs)
    · rw [v0_eq_w]
      apply Finset.le_inf
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      exact WithTop.coe_le_coe.mpr (hws ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ ht))
  · intro t ht
    exact hws ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ ht)

private lemma v0_add (α : ℝ) {k : Type} [Field k] (f g : MvPolynomial (Fin 2) k) :
    min (v0 α f) (v0 α g) ≤ v0 α (f + g) := by
  classical
  rw [v0_eq_w]
  apply Finset.le_inf
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
  have hs' : s ∈ f.support ∪ g.support := Finsupp.support_add hs
  rcases Finset.mem_union.mp hs' with hsf | hsg
  · exact le_trans (min_le_left _ _) (Finset.inf_le (Finset.mem_image_of_mem _ hsf))
  · exact le_trans (min_le_right _ _) (Finset.inf_le (Finset.mem_image_of_mem _ hsg))

private lemma v0_mul {α : ℝ} (h_irr : Irrational α) {k : Type} [Field k]
    (f g : MvPolynomial (Fin 2) k) : v0 α (f * g) = v0 α f + v0 α g := by
  classical
  by_cases hf : f = 0
  · subst hf; simp [v0_zero]
  by_cases hg : g = 0
  · subst hg; simp [v0_zero]
  obtain ⟨s, hs, hvs, hmin_f⟩ := v0_min α f hf
  obtain ⟨t, ht, hvt, hmin_g⟩ := v0_min α g hg
  rw [hvs, hvt]
  have hsum_eq : (w α s : WithTop ℝ) + (w α t : WithTop ℝ) = (w α (s + t) : WithTop ℝ) := by
    rw [← WithTop.coe_add, w_add]
  rw [hsum_eq]
  apply le_antisymm
  · have hst_supp : s + t ∈ (f * g).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
      have hsingle : ∑ x ∈ Finset.antidiagonal (s + t), MvPolynomial.coeff x.1 f * MvPolynomial.coeff x.2 g =
          MvPolynomial.coeff s f * MvPolynomial.coeff t g := by
        apply Finset.sum_eq_single_of_mem (s, t) (Finset.mem_antidiagonal.mpr rfl)
        intro x hx hne
        by_contra hnz
        have hx1 : x.1 ∈ f.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
        have hx2 : x.2 ∈ g.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
        have h1 : w α s ≤ w α x.1 := hmin_f x.1 hx1
        have h2 : w α t ≤ w α x.2 := hmin_g x.2 hx2
        have heq : w α x.1 + w α x.2 = w α s + w α t := by
          rw [← w_add, Finset.mem_antidiagonal.mp hx, w_add]
        have h1' : w α x.1 = w α s := by linarith
        have h2' : w α x.2 = w α t := by linarith
        exact hne (Prod.ext (w_inj h_irr h1') (w_inj h_irr h2'))
      rw [hsingle]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hs) (MvPolynomial.mem_support_iff.mp ht)
    rw [v0_eq_w]
    exact Finset.inf_le (Finset.mem_image_of_mem _ hst_supp)
  · rw [v0_eq_w]
    apply Finset.le_inf
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hu
    obtain ⟨p, hp_mem, hp_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have hp1 : p.1 ∈ f.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hp_nz)
    have hp2 : p.2 ∈ g.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hp_nz)
    have hu_eq : p.1 + p.2 = u := Finset.mem_antidiagonal.mp hp_mem
    apply WithTop.coe_le_coe.mpr
    rw [← hu_eq, w_add, w_add]
    linarith [hmin_f p.1 hp1, hmin_g p.2 hp2]

private noncomputable def v0R (α : ℝ) {k : Type} [Field k] (f : MvPolynomial (Fin 2) k) : ℝ :=
  match v0 α f with
  | (r : ℝ) => r
  | ⊤ => 0

private lemma v0_coe (α : ℝ) {k : Type} [Field k] (f : MvPolynomial (Fin 2) k) (hf : f ≠ 0) :
    v0 α f = (v0R α f : WithTop ℝ) := by
  obtain ⟨s, _, hvs, _⟩ := v0_min α f hf
  dsimp only [v0R]
  rw [hvs]

private lemma v0R_mul {α : ℝ} (h_irr : Irrational α) {k : Type} [Field k]
    (f g : MvPolynomial (Fin 2) k) (hf : f ≠ 0) (hg : g ≠ 0) :
    v0R α (f * g) = v0R α f + v0R α g := by
  have h := v0_mul h_irr f g
  rw [v0_coe α (f * g) (mul_ne_zero hf hg), v0_coe α f hf, v0_coe α g hg, ← WithTop.coe_add] at h
  exact WithTop.coe_eq_coe.mp h

private lemma v0R_one (α : ℝ) {k : Type} [Field k] : v0R α (1 : MvPolynomial (Fin 2) k) = 0 := by
  have h : (v0R α (1 : MvPolynomial (Fin 2) k) : WithTop ℝ) = (0 : ℝ) := by
    rw [← v0_coe α 1 one_ne_zero, v0_one]
    rfl
  exact WithTop.coe_eq_coe.mp h

private lemma withTop_add_right_cancel (x y : WithTop ℝ) (r : ℝ)
    (h : x + (r : WithTop ℝ) = y + (r : WithTop ℝ)) : x = y := by
  cases x with
  | top =>
    cases y with
    | top => rfl
    | coe b =>
      rw [WithTop.top_add, ← WithTop.coe_add] at h
      exact absurd h WithTop.top_ne_coe
  | coe a =>
    cases y with
    | top =>
      rw [WithTop.top_add, ← WithTop.coe_add] at h
      exact absurd h.symm WithTop.top_ne_coe
    | coe b =>
      rw [← WithTop.coe_add, ← WithTop.coe_add] at h
      have hab : a + r = b + r := WithTop.coe_eq_coe.mp h
      exact congrArg WithTop.some (add_right_cancel hab)

end FateX59

/--
Let \( k \) be a field, \( X \) and \( Y \) indeterminates, and suppose that \( \alpha \) is a positive irrational number.
Show the map \( v: k[X, Y] \rightarrow \mathbb{R} \cup \{\infty\} \) defined by
\[
v\left(\sum c_{n,m} X^n Y^m\right) = \min\{n + m\alpha \mid c_{n,m} \neq 0\}
\]
determines a valuation of \( k(X, Y) \) with value group \( \mathbb{Z} + \mathbb{Z}\alpha \).
-/
theorem exists_unique_valuation_eq (α : ℝ) (h_pos : α > 0) (h_irr : Irrational α)
    (k : Type) [Field k] : ∃! (v : AddValuation (FractionRing (MvPolynomial (Fin 2) k)) (WithTop ℝ)),
    ∀ (f : MvPolynomial (Fin 2) k), v (algebraMap _ _ f) = Finset.inf (Finset.image (fun s ↦ ((s 0 + α * s 1) : WithTop ℝ)) f.support) id := by
  let _ := h_pos
  have hpair_wd : ∀ (a c : MvPolynomial (Fin 2) k) (b d : nonZeroDivisors (MvPolynomial (Fin 2) k)),
      Localization.r (nonZeroDivisors (MvPolynomial (Fin 2) k)) (a, b) (c, d) →
      FateX59.v0 α a + ((-FateX59.v0R α b.1 : ℝ) : WithTop ℝ) =
      FateX59.v0 α c + ((-FateX59.v0R α d.1 : ℝ) : WithTop ℝ) := by
    intro a c b d hrel
    rcases Localization.r_iff_exists.mp hrel with ⟨u, hu⟩
    have hu_ne : (u : MvPolynomial (Fin 2) k) ≠ 0 := nonZeroDivisors.ne_zero u.2
    have hb_ne : (b : MvPolynomial (Fin 2) k) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have hd_ne : (d : MvPolynomial (Fin 2) k) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have heq : (d : MvPolynomial (Fin 2) k) * a = (b : MvPolynomial (Fin 2) k) * c := by
      have hu' : (u : MvPolynomial (Fin 2) k) * ((d : MvPolynomial (Fin 2) k) * a) =
          (u : MvPolynomial (Fin 2) k) * ((b : MvPolynomial (Fin 2) k) * c) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hu
      exact mul_left_cancel₀ hu_ne hu'
    have hv := congrArg (FateX59.v0 α) heq
    rw [FateX59.v0_mul h_irr, FateX59.v0_mul h_irr,
        FateX59.v0_coe α d.1 hd_ne, FateX59.v0_coe α b.1 hb_ne] at hv
    apply FateX59.withTop_add_right_cancel _ _ (FateX59.v0R α b.1 + FateX59.v0R α d.1)
    have hL : FateX59.v0 α a + ((-FateX59.v0R α b.1 : ℝ) : WithTop ℝ) +
        ((FateX59.v0R α b.1 + FateX59.v0R α d.1 : ℝ) : WithTop ℝ) =
        (FateX59.v0R α d.1 : WithTop ℝ) + FateX59.v0 α a := by
      rw [add_assoc, ← WithTop.coe_add]
      have : -FateX59.v0R α b.1 + (FateX59.v0R α b.1 + FateX59.v0R α d.1) = FateX59.v0R α d.1 := by ring
      rw [this, add_comm]
    have hR : FateX59.v0 α c + ((-FateX59.v0R α d.1 : ℝ) : WithTop ℝ) +
        ((FateX59.v0R α b.1 + FateX59.v0R α d.1 : ℝ) : WithTop ℝ) =
        (FateX59.v0R α b.1 : WithTop ℝ) + FateX59.v0 α c := by
      rw [add_assoc, ← WithTop.coe_add]
      have : -FateX59.v0R α d.1 + (FateX59.v0R α b.1 + FateX59.v0R α d.1) = FateX59.v0R α b.1 := by ring
      rw [this, add_comm]
    rw [hL, hR, hv]
  let vf : FractionRing (MvPolynomial (Fin 2) k) → WithTop ℝ := fun x =>
    Localization.liftOn x (fun a b => FateX59.v0 α a + ((-FateX59.v0R α b.1 : ℝ) : WithTop ℝ))
      (fun {a c b d} h => hpair_wd a c b d h)
  have hvf_mk : ∀ (a : MvPolynomial (Fin 2) k) (b : nonZeroDivisors (MvPolynomial (Fin 2) k)),
      vf (Localization.mk a b) = FateX59.v0 α a + ((-FateX59.v0R α b.1 : ℝ) : WithTop ℝ) := by
    intro a b
    exact Localization.liftOn_mk _ (fun {a c b d} h => hpair_wd a c b d h) a b
  have hvf_alg : ∀ f : MvPolynomial (Fin 2) k, vf (algebraMap _ _ f) = FateX59.v0 α f := by
    intro f
    change vf (Localization.mk f 1) = FateX59.v0 α f
    rw [hvf_mk]
    change FateX59.v0 α f + ((-FateX59.v0R α 1 : ℝ) : WithTop ℝ) = FateX59.v0 α f
    rw [FateX59.v0R_one]
    simp
  have hvf_zero : vf 0 = ⊤ := by
    rw [← map_zero (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))),
        hvf_alg, FateX59.v0_zero]
  have hvf_one : vf 1 = 0 := by
    rw [← map_one (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))),
        hvf_alg, FateX59.v0_one]
  have hvf_mul : ∀ x y : FractionRing (MvPolynomial (Fin 2) k), vf (x * y) = vf x + vf y := by
    intro x y
    refine Localization.induction_on₂ (x := x) (y := y) (fun ⟨a, b⟩ ⟨c, d⟩ => ?_)
    rw [Localization.mk_mul, hvf_mk, hvf_mk, hvf_mk, FateX59.v0_mul h_irr]
    have hb_ne : (b : MvPolynomial (Fin 2) k) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have hd_ne : (d : MvPolynomial (Fin 2) k) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have hbd : FateX59.v0R α ((b * d : nonZeroDivisors (MvPolynomial (Fin 2) k)) : MvPolynomial (Fin 2) k) =
        FateX59.v0R α b.1 + FateX59.v0R α d.1 :=
      FateX59.v0R_mul h_irr b.1 d.1 hb_ne hd_ne
    rw [hbd]
    have hneg : ((- (FateX59.v0R α b.1 + FateX59.v0R α d.1) : ℝ) : WithTop ℝ) =
        ((-FateX59.v0R α b.1 : ℝ) : WithTop ℝ) + ((-FateX59.v0R α d.1 : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_add]
      congr 1
      ring
    rw [hneg]
    dsimp only
    rw [add_assoc, add_assoc, add_left_comm (FateX59.v0 α c)]
  have hvf_add : ∀ x y : FractionRing (MvPolynomial (Fin 2) k), min (vf x) (vf y) ≤ vf (x + y) := by
    intro x y
    refine Localization.induction_on₂ (x := x) (y := y) (fun ⟨a, b⟩ ⟨c, d⟩ => ?_)
    rw [Localization.add_mk, hvf_mk, hvf_mk, hvf_mk]
    have hb_ne : (b : MvPolynomial (Fin 2) k) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have hd_ne : (d : MvPolynomial (Fin 2) k) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have hbd : FateX59.v0R α ((b * d : nonZeroDivisors (MvPolynomial (Fin 2) k)) : MvPolynomial (Fin 2) k) =
        FateX59.v0R α b.1 + FateX59.v0R α d.1 :=
      FateX59.v0R_mul h_irr b.1 d.1 hb_ne hd_ne
    rw [hbd]
    have hstep := FateX59.v0_add α (d.1 * a) (b.1 * c)
    have hadd_le : min (FateX59.v0 α (d.1 * a)) (FateX59.v0 α (b.1 * c)) +
          ((-(FateX59.v0R α b.1 + FateX59.v0R α d.1) : ℝ) : WithTop ℝ) ≤
        FateX59.v0 α (d.1 * a + b.1 * c) +
          ((-(FateX59.v0R α b.1 + FateX59.v0R α d.1) : ℝ) : WithTop ℝ) :=
      add_le_add_right hstep _
    have h1 : FateX59.v0 α (d.1 * a) + ((-(FateX59.v0R α b.1 + FateX59.v0R α d.1) : ℝ) : WithTop ℝ) =
        FateX59.v0 α a + ((-FateX59.v0R α b.1 : ℝ) : WithTop ℝ) := by
      rw [FateX59.v0_mul h_irr, FateX59.v0_coe α d.1 hd_ne,
          add_comm (FateX59.v0R α d.1 : WithTop ℝ) (FateX59.v0 α a), add_assoc, ← WithTop.coe_add]
      congr 2
      ring
    have h2 : FateX59.v0 α (b.1 * c) + ((-(FateX59.v0R α b.1 + FateX59.v0R α d.1) : ℝ) : WithTop ℝ) =
        FateX59.v0 α c + ((-FateX59.v0R α d.1 : ℝ) : WithTop ℝ) := by
      rw [FateX59.v0_mul h_irr, FateX59.v0_coe α b.1 hb_ne,
          add_comm (FateX59.v0R α b.1 : WithTop ℝ) (FateX59.v0 α c), add_assoc, ← WithTop.coe_add]
      congr 2
      ring
    have hmin_add : min (FateX59.v0 α (d.1 * a)) (FateX59.v0 α (b.1 * c)) +
          ((-(FateX59.v0R α b.1 + FateX59.v0R α d.1) : ℝ) : WithTop ℝ) =
        min (FateX59.v0 α (d.1 * a) + ((-(FateX59.v0R α b.1 + FateX59.v0R α d.1) : ℝ) : WithTop ℝ))
            (FateX59.v0 α (b.1 * c) + ((-(FateX59.v0R α b.1 + FateX59.v0R α d.1) : ℝ) : WithTop ℝ)) :=
      (min_add_add_right _ _ _).symm
    rw [hmin_add, h1, h2] at hadd_le
    dsimp only
    rw [add_comm (b.1 * c)]
    exact hadd_le
  let v : AddValuation (FractionRing (MvPolynomial (Fin 2) k)) (WithTop ℝ) :=
    AddValuation.of vf hvf_zero hvf_one hvf_add hvf_mul
  refine ⟨v, hvf_alg, ?_⟩
  intro v' hv'
  apply AddValuation.ext
  intro x
  refine Localization.induction_on (x := x) (fun ⟨a, b⟩ => ?_)
  have hb_ne : (b : MvPolynomial (Fin 2) k) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hmul_eq : Localization.mk a b *
      algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) b.1 =
      algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) a := by
    rw [show algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) b.1 =
          Localization.mk b.1 1 from rfl,
        show algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) a =
          Localization.mk a 1 from rfl,
        Localization.mk_mul, mul_one]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [mul_comm]))
  have h1 := congrArg v' hmul_eq
  have h2 := congrArg v hmul_eq
  have hv_alg : ∀ f : MvPolynomial (Fin 2) k, v (algebraMap _ _ f) = FateX59.v0 α f := hvf_alg
  rw [v'.map_mul, hv' b.1, hv' a] at h1
  rw [v.map_mul, hv_alg b.1, hv_alg a] at h2
  change v' (Localization.mk a b) + FateX59.v0 α b.1 = FateX59.v0 α a at h1
  rw [FateX59.v0_coe α b.1 hb_ne] at h1 h2
  exact FateX59.withTop_add_right_cancel _ _ (FateX59.v0R α b.1) (h1.trans h2.symm)
