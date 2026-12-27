import Mathlib

open IsLocalRing

namespace FATE_X_32_Aux

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private lemma algebraMap_injective :
    Function.Injective (algebraMap R (AdicCompletion (maximalIdeal R) R)) := by
  intro x y hxy
  have hmem : x - y ∈ ⨅ n : ℕ, (maximalIdeal R) ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    have h0 : Ideal.Quotient.mk ((maximalIdeal R) ^ n) (x - y) = 0 := by
      change algebraMap R (R ⧸ (maximalIdeal R) ^ n) (x - y) = 0
      rw [← (AdicCompletion.evalₐ (maximalIdeal R) n).commutes (x - y), map_sub, hxy, sub_self,
        map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top] at hmem
  exact sub_eq_zero.mp (Ideal.mem_bot.mp hmem)

private lemma isDomain_of_adicCompletion [IsDomain (AdicCompletion (maximalIdeal R) R)] :
    IsDomain R := by
  have hf_inj := algebraMap_injective (R := R)
  haveI hnt : Nontrivial R := ⟨⟨0, 1, fun h01 =>
    zero_ne_one (α := AdicCompletion (maximalIdeal R) R)
      (by rw [← map_zero (algebraMap R _), ← map_one (algebraMap R _), h01])⟩⟩
  haveI hnzd : NoZeroDivisors R := ⟨fun {a b} hab => by
    have h0 : algebraMap R (AdicCompletion (maximalIdeal R) R) a *
        algebraMap R (AdicCompletion (maximalIdeal R) R) b = 0 := by
      rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp h0 with ha | hb
    · exact Or.inl (hf_inj (by rwa [map_zero]))
    · exact Or.inr (hf_inj (by rwa [map_zero]))⟩
  exact NoZeroDivisors.to_isDomain R

omit [IsNoetherianRing R] in
private lemma isUnit_of_eval_one_ne_zero (s : AdicCompletion (maximalIdeal R) R)
    (hs : AdicCompletion.evalₐ (maximalIdeal R) 1 s ≠ 0) : IsUnit s := by
  classical
  have hu : ∀ n : ℕ, IsUnit (s.val n) := by
    intro n
    cases n with
    | zero =>
      have htop : ((maximalIdeal R) ^ 0 • ⊤ : Ideal R) = ⊤ := by simp
      have hsub : Subsingleton (R ⧸ ((maximalIdeal R) ^ 0 • ⊤ : Ideal R)) := by
        refine ⟨fun x y => ?_⟩
        rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
        rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
        rw [Ideal.Quotient.eq, htop]
        trivial
      exact isUnit_iff_exists_inv.mpr ⟨1, Subsingleton.elim _ _⟩
    | succ n =>
      rcases Ideal.Quotient.mk_surjective (s.val (n + 1)) with ⟨r, hr⟩
      have hr1 : Ideal.Quotient.mk ((maximalIdeal R) ^ 1 • ⊤ : Ideal R) r = s.val 1 := by
        have htr := s.property (show 1 ≤ n + 1 by omega)
        rw [← hr] at htr
        exact htr
      have hr_not_mem : r ∉ maximalIdeal R := by
        intro hrm
        have hrm' : r ∈ ((maximalIdeal R) ^ 1 • ⊤ : Ideal R) := by simpa using hrm
        have hs1 : s.val 1 = 0 := by
          rw [← hr1]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hrm'
        apply hs
        change Ideal.quotientEquivAlgOfEq R _ (AdicCompletion.eval (maximalIdeal R) R 1 s) = 0
        have hev : AdicCompletion.eval (maximalIdeal R) R 1 s = 0 := hs1
        rw [hev, map_zero]
      have hr_unit : IsUnit r := IsLocalRing.not_mem_maximalIdeal.mp hr_not_mem
      rw [← hr]
      exact hr_unit.map (Ideal.Quotient.mk ((maximalIdeal R) ^ (n + 1) • ⊤ : Ideal R))
  let u : ∀ n, (R ⧸ ((maximalIdeal R) ^ n • ⊤ : Ideal R))ˣ := fun n => (hu n).unit
  let tval : ∀ n, R ⧸ ((maximalIdeal R) ^ n • ⊤ : Ideal R) :=
    fun n => ((u n)⁻¹ : (R ⧸ ((maximalIdeal R) ^ n • ⊤ : Ideal R))ˣ)
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
      AdicCompletion.transitionMap (maximalIdeal R) R hmn (tval n) = tval m := by
    intro m n hmn
    have hsm : s.val m = (u m : R ⧸ ((maximalIdeal R) ^ m • ⊤ : Ideal R)) := rfl
    have hsn : s.val n = (u n : R ⧸ ((maximalIdeal R) ^ n • ⊤ : Ideal R)) := rfl
    have hprod : AdicCompletion.transitionMap (maximalIdeal R) R hmn (tval n) * s.val m = 1 := by
      rw [← s.property hmn]
      change AdicCompletion.transitionMapₐ (maximalIdeal R) hmn (tval n) *
        AdicCompletion.transitionMapₐ (maximalIdeal R) hmn (s.val n) = 1
      rw [← map_mul, hsn]
      have h1 : tval n * (u n : R ⧸ ((maximalIdeal R) ^ n • ⊤ : Ideal R)) = 1 := Units.inv_mul (u n)
      rw [h1, map_one]
    calc
      AdicCompletion.transitionMap (maximalIdeal R) R hmn (tval n)
          = AdicCompletion.transitionMap (maximalIdeal R) R hmn (tval n) * (s.val m * tval m) := by
            rw [hsm,
              show (u m : R ⧸ ((maximalIdeal R) ^ m • ⊤ : Ideal R)) * tval m = 1 from
                Units.mul_inv (u m),
              mul_one]
      _ = (AdicCompletion.transitionMap (maximalIdeal R) R hmn (tval n) * s.val m) * tval m := by
            ring
      _ = tval m := by rw [hprod, one_mul]
  let t : AdicCompletion (maximalIdeal R) R := ⟨tval, hcompat⟩
  refine isUnit_iff_exists_inv.mpr ⟨t, AdicCompletion.ext fun n => ?_⟩
  change s.val n * tval n = 1
  exact Units.mul_inv (u n)

private lemma mem_of_map_mem (J : Ideal R) (y : R)
    (hy : algebraMap R (AdicCompletion (maximalIdeal R) R) y ∈
      Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) J) : y ∈ J := by
  haveI : Module.Finite R (R ⧸ J) :=
    Module.Finite.of_surjective (Submodule.mkQ J) (Submodule.mkQ_surjective J)
  have hmem_inf : Submodule.Quotient.mk (p := J) y ∈
      (⨅ n : ℕ, (maximalIdeal R) ^ n • (⊤ : Submodule R (R ⧸ J))) := by
    rw [Submodule.mem_iInf]
    intro n
    let g : AdicCompletion (maximalIdeal R) R →ₐ[R] R ⧸ (maximalIdeal R) ^ n :=
      AdicCompletion.evalₐ (maximalIdeal R) n
    have hgf : g.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R)) =
        Ideal.Quotient.mk ((maximalIdeal R) ^ n) := by
      ext r
      exact g.commutes r
    have hmem_q : Ideal.Quotient.mk ((maximalIdeal R) ^ n) y ∈
        Ideal.map (Ideal.Quotient.mk ((maximalIdeal R) ^ n)) J := by
      rw [← hgf, ← Ideal.map_map]
      exact Ideal.mem_map_of_mem g.toRingHom hy
    have hsurj_img : ∀ z ∈ Ideal.map (Ideal.Quotient.mk ((maximalIdeal R) ^ n)) J,
        ∃ j ∈ J, Ideal.Quotient.mk ((maximalIdeal R) ^ n) j = z := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      · exact ⟨0, J.zero_mem, map_zero _⟩
      · rintro _ _ _ _ ⟨j₁, hj₁, rfl⟩ ⟨j₂, hj₂, rfl⟩
        exact ⟨j₁ + j₂, J.add_mem hj₁ hj₂, map_add _ _ _⟩
      · rintro r _ _ ⟨j, hj, rfl⟩
        rcases Ideal.Quotient.mk_surjective r with ⟨r', rfl⟩
        exact ⟨r' * j, J.mul_mem_left r' hj, by simp [smul_eq_mul]⟩
    rcases hsurj_img _ hmem_q with ⟨j, hj, hjeq⟩
    have hsub_mem : y - j ∈ (maximalIdeal R) ^ n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hjeq, sub_self]
    have hmk_eq : Submodule.Quotient.mk (p := J) y =
        (y - j) • Submodule.Quotient.mk (p := J) (1 : R) := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.eq]
      simpa [sub_sub_cancel] using hj
    rw [hmk_eq]
    exact Submodule.smul_mem_smul hsub_mem Submodule.mem_top
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal R)
    (maximalIdeal.isMaximal R).ne_top] at hmem_inf
  have h0 : Submodule.Quotient.mk (p := J) y = 0 := by simpa using hmem_inf
  exact (Submodule.Quotient.mk_eq_zero J).mp h0

private lemma span_inf_span_map (a b : R) :
    Ideal.span {algebraMap R (AdicCompletion (maximalIdeal R) R) a} ⊓
      Ideal.span {algebraMap R (AdicCompletion (maximalIdeal R) R) b} =
      Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R))
        (Ideal.span {a} ⊓ Ideal.span {b}) := by
  let f : R →+* AdicCompletion (maximalIdeal R) R := algebraMap R _
  apply le_antisymm
  · intro z hz
    rcases Ideal.mem_span_singleton.mp hz.1 with ⟨r₁, hr₁⟩
    rcases Ideal.mem_span_singleton.mp hz.2 with ⟨r₂, hr₂⟩
    let fv : Fin 2 → R := ![a, -b]
    let xv : Fin 2 → AdicCompletion (maximalIdeal R) R := ![r₁, r₂]
    have hrel : ∑ i : Fin 2, fv i • xv i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [fv, xv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Algebra.smul_def, map_neg]
      change f a * r₁ + -f b * r₂ = 0
      linear_combination -hr₁ + hr₂
    have htriv : Module.IsTrivialRelation fv xv :=
      @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero R (AdicCompletion (maximalIdeal R) R)
        _ _ _ (AdicCompletion.flat_of_isNoetherian (maximalIdeal R)) (Fin 2) _ fv xv hrel
    rcases htriv with ⟨k, c, y, hxy, hfc⟩
    have hr₁_eq : r₁ = ∑ j : Fin k, c 0 j • y j := hxy 0
    have hz_eq : z = ∑ j : Fin k, y j * f (a * c 0 j) := by
      rw [hr₁, hr₁_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul]
      change f a * (f (c 0 j) * y j) = y j * (f a * f (c 0 j))
      ring
    rw [hz_eq]
    refine Ideal.sum_mem _ fun j _ => ?_
    refine Ideal.mul_mem_left _ (y j) (Ideal.mem_map_of_mem f ?_)
    refine ⟨Ideal.mem_span_singleton.mpr ⟨c 0 j, rfl⟩, ?_⟩
    have hrelj : a * c 0 j + (-b) * c 1 j = 0 := by
      have := hfc j
      rw [Fin.sum_univ_two] at this
      simpa [fv] using this
    refine Ideal.mem_span_singleton.mpr ⟨c 1 j, ?_⟩
    linear_combination hrelj
  · rw [le_inf_iff]
    constructor
    · calc
        Ideal.map f (Ideal.span {a} ⊓ Ideal.span {b})
            ≤ Ideal.map f (Ideal.span {a}) := Ideal.map_mono inf_le_left
        _ = Ideal.span {f a} := by rw [Ideal.map_span, Set.image_singleton]
    · calc
        Ideal.map f (Ideal.span {a} ⊓ Ideal.span {b})
            ≤ Ideal.map f (Ideal.span {b}) := Ideal.map_mono inf_le_right
        _ = Ideal.span {f b} := by rw [Ideal.map_span, Set.image_singleton]

private lemma span_inf_span_principal
    [IsDomain (AdicCompletion (maximalIdeal R) R)]
    [UniqueFactorizationMonoid (AdicCompletion (maximalIdeal R) R)]
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ g : R, Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {g} := by
  classical
  haveI : IsDomain R := isDomain_of_adicCompletion (R := R)
  have hf_inj := algebraMap_injective (R := R)
  let f : R →+* AdicCompletion (maximalIdeal R) R := algebraMap R _
  set I : Ideal R := Ideal.span {a} ⊓ Ideal.span {b}
  letI : GCDMonoid (AdicCompletion (maximalIdeal R) R) :=
    UniqueFactorizationMonoid.toGCDMonoid (AdicCompletion (maximalIdeal R) R)
  set c : AdicCompletion (maximalIdeal R) R := lcm (f a) (f b)
  have hmapI : Ideal.map f I = Ideal.span {c} := by
    rw [← span_inf_span_map a b]
    ext z
    simp only [Ideal.mem_inf, Ideal.mem_span_singleton, c, lcm_dvd_iff]
    rfl
  have habI : a * b ∈ I :=
    ⟨Ideal.mem_span_singleton.mpr ⟨b, rfl⟩, Ideal.mem_span_singleton.mpr ⟨a, mul_comm a b⟩⟩
  have hc0 : c ≠ 0 := by
    intro hc
    have hfab : f (a * b) ∈ Ideal.span {c} := hmapI ▸ Ideal.mem_map_of_mem f habI
    rw [hc, Ideal.mem_span_singleton, zero_dvd_iff] at hfab
    have : a * b = 0 := hf_inj (by rwa [map_zero])
    exact mul_ne_zero ha hb this
  have hlist : ∀ z ∈ Ideal.map f I,
      ∃ l : List (AdicCompletion (maximalIdeal R) R × R),
        (∀ p ∈ l, p.2 ∈ I) ∧ (l.map fun p => p.1 * f p.2).sum = z := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨[(1, x)], by simpa using hx, by simp⟩
    · exact ⟨[], by simp, by simp⟩
    · rintro _ _ _ _ ⟨l₁, hl₁, hsum₁⟩ ⟨l₂, hl₂, hsum₂⟩
      refine ⟨l₁ ++ l₂, ?_, by simp [hsum₁, hsum₂]⟩
      intro p hp
      rcases List.mem_append.mp hp with hp₁ | hp₂
      · exact hl₁ p hp₁
      · exact hl₂ p hp₂
    · rintro r _ _ ⟨l, hl, hsum⟩
      refine ⟨l.map (fun p => (r * p.1, p.2)), ?_, ?_⟩
      · intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact hl q hq
      · simp only [List.map_map, Function.comp_def, smul_eq_mul]
        have : (l.map fun q => r * q.1 * f q.2) = l.map (fun q => r * (q.1 * f q.2)) := by
          refine List.map_congr_left fun q _ => mul_assoc r q.1 (f q.2)
        rw [this, List.sum_map_mul_left, hsum]
  have hc_mem : c ∈ Ideal.map f I := hmapI ▸ Ideal.subset_span rfl
  rcases hlist c hc_mem with ⟨l, hl, hl_sum⟩
  let sOf : R → AdicCompletion (maximalIdeal R) R := fun x =>
    if hx : x ∈ I then
      (Ideal.mem_span_singleton.mp (hmapI ▸ Ideal.mem_map_of_mem f hx)).choose
    else 0
  have hsOf : ∀ x ∈ I, f x = c * sOf x := by
    intro x hx
    simp only [sOf, dif_pos hx]
    exact (Ideal.mem_span_singleton.mp (hmapI ▸ Ideal.mem_map_of_mem f hx)).choose_spec
  have hcsum : c * (l.map fun p => p.1 * sOf p.2).sum = c := by
    calc
      c * (l.map fun p => p.1 * sOf p.2).sum
          = (l.map fun p => c * (p.1 * sOf p.2)).sum := by
            rw [← List.sum_map_mul_left]
      _ = (l.map fun p => p.1 * f p.2).sum := by
            congr 1
            refine List.map_congr_left fun p hp => ?_
            rw [hsOf p.2 (hl p hp)]
            ring
      _ = c := hl_sum
  have hsum1 : (l.map fun p => p.1 * sOf p.2).sum = 1 :=
    mul_left_cancel₀ hc0 (by rw [hcsum, mul_one])
  let ev := AdicCompletion.evalₐ (maximalIdeal R) 1
  have hev_sum : (l.map fun p => ev p.1 * ev (sOf p.2)).sum = 1 := by
    have h1 := congrArg ev hsum1
    rw [map_one, map_list_sum, List.map_map] at h1
    simpa [Function.comp_def, map_mul] using h1
  have hex : ∃ p ∈ l, ev (sOf p.2) ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h0 : (l.map fun p => ev p.1 * ev (sOf p.2)).sum = 0 := by
      have hmap0 :
          (l.map fun p => ev p.1 * ev (sOf p.2)) =
            l.map (fun _ => (0 : R ⧸ (maximalIdeal R) ^ 1)) := by
        refine List.map_congr_left fun p hp => ?_
        rw [hall p hp, mul_zero]
      rw [hmap0]
      induction l with
      | nil => simp
      | cons _ _ ih => simp [ih]
    have h01 : (0 : R ⧸ (maximalIdeal R) ^ 1) = 1 := h0.symm.trans hev_sum
    haveI : Nontrivial (R ⧸ (maximalIdeal R) ^ 1) := by
      rw [pow_one]
      exact Ideal.Quotient.nontrivial (maximalIdeal.isMaximal R).ne_top
    exact zero_ne_one h01
  rcases hex with ⟨p, hp_mem, hp_ne⟩
  have hp_unit : IsUnit (sOf p.2) := isUnit_of_eval_one_ne_zero (sOf p.2) hp_ne
  have hmap_eq : Ideal.map f I = Ideal.map f (Ideal.span {p.2}) := by
    rw [hmapI, Ideal.map_span, Set.image_singleton, hsOf p.2 (hl p hp_mem), mul_comm]
    exact (Ideal.span_singleton_mul_left_unit hp_unit c).symm
  refine ⟨p.2, le_antisymm ?_ ?_⟩
  · intro y hy
    exact mem_of_map_mem (Ideal.span {p.2}) y (hmap_eq ▸ Ideal.mem_map_of_mem f hy)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hl p hp_mem

end FATE_X_32_Aux

/--
Let \( A \) be a Noetherian local ring such that its completion \( \widehat{A} \) is a unique factorization domain.
Then \( A \) is a unique factorization domain.-/
theorem UFD_of_adicCompletion_UFD (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsDomain (AdicCompletion (maximalIdeal R) R)]
    [UniqueFactorizationMonoid (AdicCompletion (maximalIdeal R) R)] :
    ∃ (h : IsDomain R), UniqueFactorizationMonoid R := by
  haveI hdom : IsDomain R := FATE_X_32_Aux.isDomain_of_adicCompletion (R := R)
  haveI : WellFoundedGT (Ideal R) := isNoetherian_iff'.mp (inferInstance : IsNoetherian R R)
  have hwf : WfDvdMonoid R :=
    WfDvdMonoid.of_setOf_isPrincipal_wellFoundedOn_gt (wellFounded_gt (α := Ideal R)).wellFoundedOn
  have hirr_prime : ∀ {p : R}, Irreducible p → Prime p := by
    intro p hp
    refine ⟨hp.ne_zero, hp.not_unit, fun a b hab => ?_⟩
    by_cases ha : a = 0
    · left; simp [ha]
    · rcases FATE_X_32_Aux.span_inf_span_principal p a hp.ne_zero ha with ⟨m, hm⟩
      have hpm : p ∣ m :=
        Ideal.mem_span_singleton.mp
          ((hm ▸ Ideal.subset_span rfl : m ∈ Ideal.span {p} ⊓ Ideal.span {a}).1)
      have ham : a ∣ m :=
        Ideal.mem_span_singleton.mp
          ((hm ▸ Ideal.subset_span rfl : m ∈ Ideal.span {p} ⊓ Ideal.span {a}).2)
      have hmpa : m ∣ p * a := by
        have hmem : p * a ∈ Ideal.span {p} ⊓ Ideal.span {a} :=
          ⟨Ideal.mem_span_singleton.mpr ⟨a, rfl⟩, Ideal.mem_span_singleton.mpr ⟨p, mul_comm p a⟩⟩
        rw [hm] at hmem
        exact Ideal.mem_span_singleton.mp hmem
      rcases ham with ⟨d, hd⟩
      rcases hmpa with ⟨c, hc⟩
      have hpdc : p = d * c := by
        apply mul_left_cancel₀ ha
        calc
          a * p = p * a := mul_comm a p
          _ = m * c := hc
          _ = a * d * c := by rw [hd]
          _ = a * (d * c) := mul_assoc a d c
      rcases hp.isUnit_or_isUnit hpdc with hud | huc
      · left
        rcases hud.exists_right_inv with ⟨d', hd'⟩
        have hma : m ∣ a := ⟨d', by rw [hd, mul_assoc, hd', mul_one]⟩
        exact dvd_trans hpm hma
      · right
        rcases huc.exists_right_inv with ⟨c', hc'⟩
        have hpam : p * a ∣ m := ⟨c', by rw [hc, mul_assoc, hc', mul_one]⟩
        have hab_mem : a * b ∈ Ideal.span {p} ⊓ Ideal.span {a} :=
          ⟨Ideal.mem_span_singleton.mpr hab, Ideal.mem_span_singleton.mpr ⟨b, rfl⟩⟩
        rw [hm] at hab_mem
        have hmab : m ∣ a * b := Ideal.mem_span_singleton.mp hab_mem
        rcases dvd_trans hpam hmab with ⟨k, hk⟩
        refine ⟨k, mul_left_cancel₀ ha ?_⟩
        calc
          a * b = p * a * k := hk
          _ = a * (p * k) := by ring
  exact ⟨hdom, ⟨fun {p} => ⟨hirr_prime, Prime.irreducible⟩⟩⟩
