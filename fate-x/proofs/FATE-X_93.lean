import Mathlib

namespace GolodShafarevich

open scoped Pointwise Classical

abbrev K := ZMod 2
abbrev W := FreeMonoid (Fin 4)
abbrev R := MonoidAlgebra K W

local instance (priority := high) instFieldK : Field K := inferInstance
noncomputable local instance (priority := high) instRingR : Ring R := inferInstance
noncomputable local instance (priority := high) instModuleKR : Module K R := inferInstance
noncomputable local instance (priority := high) instAlgebraKR : Algebra K R := inferInstance

noncomputable def wlen (w : W) : ℕ := w.toList.length

private lemma wlen_one : wlen 1 = 0 := rfl

private lemma wlen_mul (u v : W) : wlen (u * v) = wlen u + wlen v :=
  List.length_append u.toList v.toList

private lemma wlen_of (i : Fin 4) : wlen (FreeMonoid.of i) = 1 := rfl

private lemma single_mul_single (u v : W) (a b : K) :
    (MonoidAlgebra.single u a : R) * MonoidAlgebra.single v b =
      MonoidAlgebra.single (u * v) (a * b) := by
  rw [MonoidAlgebra.mul_def, MonoidAlgebra.sum_single_index, MonoidAlgebra.sum_single_index]
  · simp
  · simp

/-- Homogeneous part of degree `n`. -/
noncomputable def homPart (n : ℕ) : R →ₗ[K] R where
  toFun f := f.filter (fun w => wlen w = n)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

private lemma homPart_apply (n : ℕ) (f : R) (w : W) :
    homPart n f w = if wlen w = n then f w else 0 := rfl

/-- Subspace of homogeneous elements of degree `n`. -/
noncomputable def H (n : ℕ) : Submodule K R where
  carrier := {f : R | ∀ w : W, f w ≠ 0 → wlen w = n}
  add_mem' {f g} hf hg w hw := by
    change (f + g) w ≠ 0 at hw
    rw [Finsupp.add_apply] at hw
    by_cases hfw : f w = 0
    · exact hg w (by simpa [hfw] using hw)
    · exact hf w hfw
  zero_mem' _ hw := absurd rfl hw
  smul_mem' c {f} hf w hw := by
    change (c • f) w ≠ 0 at hw
    rw [Finsupp.smul_apply] at hw
    exact hf w (fun h0 => hw (by simp [h0]))

private lemma homPart_mem_H (n : ℕ) (f : R) : homPart n f ∈ H n := by
  intro w hw
  rw [homPart_apply] at hw
  by_contra hne
  exact hw (if_neg hne)

private lemma homPart_eq_self {n : ℕ} {f : R} (hf : f ∈ H n) : homPart n f = f := by
  ext w
  rw [homPart_apply]
  by_cases hw : f w = 0
  · simp [hw]
  · rw [if_pos (hf w hw)]

private lemma homPart_eq_zero_of_ne {m n : ℕ} {f : R} (hf : f ∈ H m) (hne : m ≠ n) :
    homPart n f = 0 := by
  ext w
  rw [homPart_apply, Finsupp.zero_apply]
  by_cases hw : f w = 0
  · simp [hw]
  · exact if_neg (by rw [hf w hw]; exact hne)

private lemma single_mem_H (w : W) (c : K) : MonoidAlgebra.single w c ∈ H (wlen w) := by
  intro v hv
  by_cases heq : w = v
  · rw [heq]
  · exfalso
    apply hv
    rw [MonoidAlgebra.single_apply, if_neg heq]

private lemma mul_mem_H {m n : ℕ} {f g : R} (hf : f ∈ H m) (hg : g ∈ H n) :
    f * g ∈ H (m + n) := by
  intro w hw
  rw [MonoidAlgebra.mul_apply, Finsupp.sum] at hw
  obtain ⟨u, hu, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [Finsupp.sum] at hu_ne
  obtain ⟨v, hv, hv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_ne
  have huv : u * v = w := by
    by_contra hne
    exact hv_ne (if_neg hne)
  rw [← huv, wlen_mul, hf u (Finsupp.mem_support_iff.mp hu), hg v (Finsupp.mem_support_iff.mp hv)]

private lemma homPart_mul (n : ℕ) (f g : R) :
    homPart n (f * g) = ∑ k ∈ Finset.range (n + 1), homPart k f * homPart (n - k) g := by
  ext w
  rw [homPart_apply, Finset.sum_apply']
  by_cases hwn : wlen w = n
  · rw [if_pos hwn]
    simp_rw [MonoidAlgebra.mul_apply]
    have hsum : ∀ u ∈ f.support,
        (g.sum fun v b => if u * v = w then f u * b else 0) =
        ∑ k ∈ Finset.range (n + 1),
          ((homPart (n - k) g).sum fun v b => if u * v = w then (homPart k f u) * b else 0) := by
      intro u _
      by_cases hle : wlen u ≤ n
      · rw [Finset.sum_eq_single (wlen u)]
        · rw [homPart_apply, if_pos rfl]
          rw [Finsupp.sum, Finsupp.sum]
          have hsub : (homPart (n - wlen u) g).support ⊆ g.support := by
            intro v hv
            rw [Finsupp.mem_support_iff] at hv ⊢
            rw [homPart_apply] at hv
            intro hgv
            exact hv (by simp [hgv])
          have hcongr :
              ∑ v ∈ (homPart (n - wlen u) g).support,
                (if u * v = w then f u * (homPart (n - wlen u) g) v else 0) =
              ∑ v ∈ (homPart (n - wlen u) g).support,
                (if u * v = w then f u * g v else 0) := by
            apply Finset.sum_congr rfl
            intro v hv
            rw [homPart_apply]
            split_ifs with huv hvlen
            · rfl
            · exfalso
              have := wlen_mul u v
              rw [huv, hwn] at this
              omega
            · rfl
          rw [hcongr]
          symm
          apply Finset.sum_subset hsub
          intro v _ hnot
          rw [Finsupp.mem_support_iff, not_not, homPart_apply] at hnot
          split_ifs with huv
          · have hvlen : wlen v = n - wlen u := by
              have := wlen_mul u v
              rw [huv, hwn] at this
              omega
            rw [if_pos hvlen] at hnot
            simp [hnot]
          · rfl
        · intro k _ hk
          rw [homPart_apply, if_neg (Ne.symm hk)]
          simp
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
      · have hzeroL : (g.sum fun v b => if u * v = w then f u * b else 0) = 0 := by
          rw [Finsupp.sum]
          apply Finset.sum_eq_zero
          intro v _
          have hne : u * v ≠ w := by
            intro huv
            have := wlen_mul u v
            rw [huv, hwn] at this
            omega
          exact if_neg hne
        rw [hzeroL]
        symm
        apply Finset.sum_eq_zero
        intro k hk
        have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [homPart_apply, if_neg (by omega)]
        simp
    rw [Finsupp.sum, Finset.sum_congr rfl hsum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finsupp.sum]
    symm
    apply Finset.sum_subset
    · intro u hu
      rw [Finsupp.mem_support_iff] at hu ⊢
      rw [homPart_apply] at hu
      intro hfu
      exact hu (by simp [hfu])
    · intro u _ hnot
      rw [Finsupp.mem_support_iff, not_not] at hnot
      simp [hnot]
  · rw [if_neg hwn]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hmem : homPart k f * homPart (n - k) g ∈ H n := by
      have := mul_mem_H (homPart_mem_H k f) (homPart_mem_H (n - k) g)
      rwa [Nat.add_sub_of_le hkn] at this
    by_contra hne
    exact hwn (hmem w hne)

private lemma eq_sum_homPart (f : R) (N : ℕ) (hN : ∀ w ∈ f.support, wlen w < N) :
    f = ∑ n ∈ Finset.range N, homPart n f := by
  ext w
  rw [Finset.sum_apply']
  by_cases hw : f w = 0
  · rw [hw]
    symm
    apply Finset.sum_eq_zero
    intro n _
    rw [homPart_apply]
    simp [hw]
  · have hmem : w ∈ f.support := Finsupp.mem_support_iff.mpr hw
    have hlt : wlen w < N := hN w hmem
    rw [Finset.sum_eq_single (wlen w)]
    · rw [homPart_apply, if_pos rfl]
    · intro n _ hne
      rw [homPart_apply, if_neg (Ne.symm hne)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hlt) hnot

private def wordEquivFin (n : ℕ) : {w : W // wlen w = n} ≃ (Fin n → Fin 4) where
  toFun w := fun i => w.1.toList.get ⟨i.1, by have h : w.1.toList.length = n := w.2; omega⟩
  invFun f := ⟨FreeMonoid.ofList (List.ofFn f), by simp [wlen]⟩
  left_inv w := by
    apply Subtype.ext
    apply FreeMonoid.toList.injective
    simp only [FreeMonoid.toList_ofList]
    refine List.ext_get ?_ ?_
    · have h : w.1.toList.length = n := w.2
      simp [h]
    · intro i _ _
      simp
  right_inv f := by
    funext i
    simp

private noncomputable def HEquivPi (n : ℕ) : H n ≃ₗ[K] (Fin n → Fin 4) → K :=
  { toFun := fun f v => f.1 ((wordEquivFin n).symm v).1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun g =>
      ⟨Finsupp.onFinset (Finset.univ.image fun v : Fin n → Fin 4 => ((wordEquivFin n).symm v).1)
        (fun w => if hw : wlen w = n then g (wordEquivFin n ⟨w, hw⟩) else 0)
        (fun w hw => by
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          by_cases hwn : wlen w = n
          · exact ⟨wordEquivFin n ⟨w, hwn⟩, by simp⟩
          · exact absurd (dif_neg hwn) hw),
       fun w hw => by
         simp only [Finsupp.onFinset_apply] at hw
         by_contra hne
         exact hw (dif_neg hne)⟩
    left_inv := fun ⟨f, hf⟩ => by
      apply Subtype.ext
      ext w
      simp only [Finsupp.onFinset_apply]
      by_cases hwn : wlen w = n
      · rw [dif_pos hwn]
        simp
      · rw [dif_neg hwn]
        by_contra hfw
        exact hwn (hf w (Ne.symm hfw))
    right_inv := fun g => by
      funext v
      simp only [Finsupp.onFinset_apply]
      have hlen : wlen ((wordEquivFin n).symm v).1 = n := ((wordEquivFin n).symm v).2
      rw [dif_pos hlen]
      simp }

private instance finiteDimensional_H (n : ℕ) : FiniteDimensional K (H n) :=
  FiniteDimensional.of_injective (HEquivPi n).toLinearMap (HEquivPi n).injective

private lemma finrank_H (n : ℕ) : Module.finrank K (H n) = 4 ^ n := by
  rw [(HEquivPi n).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
      Module.finrank_self, mul_one, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]

noncomputable def Rplus : Submodule K R where
  carrier := {f : R | f 1 = 0}
  add_mem' {f g} hf hg := by
    change (f + g) 1 = 0
    rw [Finsupp.add_apply, hf, hg, add_zero]
  zero_mem' := rfl
  smul_mem' c {f} hf := by
    change (c • f) 1 = 0
    rw [Finsupp.smul_apply, hf, smul_zero]

private lemma exists_surjective_Rplus : ∃ f : ℕ → Rplus, Function.Surjective f := by
  haveI : Nonempty Rplus := ⟨⟨0, rfl⟩⟩
  haveI : Countable W := Countable.of_equiv (List (Fin 4)) FreeMonoid.ofList
  haveI : Countable R := by show Countable (W →₀ K); infer_instance
  haveI : Countable Rplus := inferInstance
  exact exists_surjective_nat Rplus

noncomputable def enumRplus : ℕ → Rplus :=
  exists_surjective_Rplus.choose

private lemma enumRplus_surjective : Function.Surjective enumRplus :=
  exists_surjective_Rplus.choose_spec

noncomputable def maxDeg (f : R) : ℕ :=
  f.support.sup wlen

private lemma wlen_le_maxDeg {f : R} {w : W} (hw : w ∈ f.support) : wlen w ≤ maxDeg f :=
  Finset.le_sup (f := wlen) hw

noncomputable def degBound (k : ℕ) : ℕ := max 1 (maxDeg (enumRplus k).1)

noncomputable def expSeq : ℕ → ℕ
  | 0 => 2
  | k + 1 => expSeq k * degBound k + 1

private lemma two_le_expSeq (k : ℕ) : 2 ≤ expSeq k := by
  induction k with
  | zero => exact le_refl 2
  | succ k ih =>
    simp only [expSeq]
    have h1 : 1 ≤ degBound k := le_max_left 1 _
    nlinarith

private lemma expSeq_strictMono : StrictMono expSeq := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [expSeq]
  have h1 : 1 ≤ degBound k := le_max_left 1 _
  have h2 : 2 ≤ expSeq k := two_le_expSeq k
  nlinarith

private lemma expSeq_mul_lt_expSeq {j k : ℕ} (hjk : j < k) :
    expSeq j * degBound j < expSeq k := by
  have hle : expSeq (j + 1) ≤ expSeq k := expSeq_strictMono.monotone (Nat.succ_le_of_lt hjk)
  have hlt : expSeq j * degBound j < expSeq (j + 1) := by simp [expSeq]
  exact lt_of_lt_of_le hlt hle

private lemma wlen_pow_bounds {f : R} (hf : f ∈ Rplus) (d : ℕ) (hd : ∀ w ∈ f.support, wlen w ≤ d) :
    ∀ m : ℕ, ∀ w ∈ (f ^ m).support, m ≤ wlen w ∧ wlen w ≤ m * d := by
  intro m
  induction m with
  | zero =>
    intro w hw
    rw [pow_zero] at hw
    have hw1 : w = 1 := by
      have : (1 : R) w ≠ 0 := Finsupp.mem_support_iff.mp hw
      change MonoidAlgebra.single (1 : W) (1 : K) w ≠ 0 at this
      by_contra hne
      exact this (by rw [MonoidAlgebra.single_apply, if_neg (Ne.symm hne)])
    rw [hw1, wlen_one]
    simp
  | succ m ih =>
    intro w hw
    rw [pow_succ] at hw
    have hne : (f ^ m * f) w ≠ 0 := Finsupp.mem_support_iff.mp hw
    rw [MonoidAlgebra.mul_apply, Finsupp.sum] at hne
    obtain ⟨u, hu, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finsupp.sum] at hu_ne
    obtain ⟨v, hv, hv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_ne
    have huv : u * v = w := by
      by_contra h
      exact hv_ne (if_neg h)
    have h1 := ih u hu
    have hv_le : wlen v ≤ d := hd v hv
    have hv_ge : 1 ≤ wlen v := by
      by_contra h0
      have hlen0 : wlen v = 0 := by omega
      have hv1 : v = 1 := FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero hlen0)
      rw [hv1] at hv
      exact (Finsupp.mem_support_iff.mp hv) hf
    rw [← huv, wlen_mul]
    constructor <;> nlinarith

noncomputable def relGen (n : ℕ) : R :=
  if h : ∃ k : ℕ, expSeq k ≤ n ∧ n ≤ expSeq k * degBound k then
    homPart n ((enumRplus h.choose).1 ^ expSeq h.choose)
  else 0

private lemma relGen_mem_H (n : ℕ) : relGen n ∈ H n := by
  unfold relGen
  split_ifs
  · exact homPart_mem_H n _
  · exact (H n).zero_mem

private lemma relGen_zero : relGen 0 = 0 := by
  unfold relGen
  rw [dif_neg]
  rintro ⟨k, hk, _⟩
  have := two_le_expSeq k
  omega

private lemma relGen_one : relGen 1 = 0 := by
  unfold relGen
  rw [dif_neg]
  rintro ⟨k, hk, _⟩
  have := two_le_expSeq k
  omega

private lemma homPart_pow_eq_relGen (k n : ℕ) :
    homPart n ((enumRplus k).1 ^ expSeq k) = 0 ∨
    homPart n ((enumRplus k).1 ^ expSeq k) = relGen n := by
  by_cases hrange : expSeq k ≤ n ∧ n ≤ expSeq k * degBound k
  · right
    have hex : ∃ j : ℕ, expSeq j ≤ n ∧ n ≤ expSeq j * degBound j := ⟨k, hrange⟩
    unfold relGen
    rw [dif_pos hex]
    have huniq : hex.choose = k := by
      rcases lt_trichotomy hex.choose k with hlt | heq | hgt
      · exfalso
        have := expSeq_mul_lt_expSeq hlt
        have hc := hex.choose_spec
        omega
      · exact heq
      · exfalso
        have := expSeq_mul_lt_expSeq hgt
        have hc := hex.choose_spec
        omega
    rw [huniq]
  · left
    ext w
    rw [homPart_apply, Finsupp.zero_apply]
    split_ifs with hwn
    · by_contra hne
      have hw : w ∈ ((enumRplus k).1 ^ expSeq k).support := Finsupp.mem_support_iff.mpr hne
      have hb := wlen_pow_bounds (enumRplus k).2 (degBound k)
        (fun u hu => le_trans (wlen_le_maxDeg hu) (le_max_right 1 _)) (expSeq k) w hw
      rw [hwn] at hb
      exact hrange hb
    · rfl

noncomputable def I : TwoSidedIdeal R :=
  TwoSidedIdeal.span (Set.range relGen)

noncomputable def Isub : Submodule K R where
  carrier := (I : Set R)
  add_mem' := I.add_mem
  zero_mem' := I.zero_mem
  smul_mem' _ _ hx := by
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ _ hx

private lemma pow_mem_I (k : ℕ) : (enumRplus k).1 ^ expSeq k ∈ I := by
  have hdecomp : (enumRplus k).1 ^ expSeq k =
      ∑ n ∈ Finset.range (expSeq k * degBound k + 1),
        homPart n ((enumRplus k).1 ^ expSeq k) := by
    apply eq_sum_homPart
    intro w hw
    have hb := wlen_pow_bounds (enumRplus k).2 (degBound k)
      (fun u hu => le_trans (wlen_le_maxDeg hu) (le_max_right 1 _)) (expSeq k) w hw
    omega
  rw [hdecomp]
  change ∑ n ∈ Finset.range (expSeq k * degBound k + 1),
    homPart n ((enumRplus k).1 ^ expSeq k) ∈ Isub
  apply Submodule.sum_mem
  intro n _
  rcases homPart_pow_eq_relGen k n with h0 | hrel
  · rw [h0]; exact Isub.zero_mem
  · rw [hrel]
    exact TwoSidedIdeal.subset_span ⟨n, rfl⟩

private lemma homPart_mem_I {x : R} (hx : x ∈ I) : ∀ n : ℕ, homPart n x ∈ I := by
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' {y : R | ∀ n : ℕ, homPart n y ∈ I}
    (fun n => by simp [I.zero_mem])
    (fun {a b} ha hb n => by rw [map_add]; exact I.add_mem (ha n) (hb n))
    (fun {a} ha n => by rw [map_neg]; exact I.neg_mem (ha n))
    (fun a {b} hb n => by
      rw [homPart_mul]
      change ∑ k ∈ Finset.range (n + 1), homPart k a * homPart (n - k) b ∈ Isub
      apply Submodule.sum_mem
      intro k _
      exact I.mul_mem_left _ _ (hb (n - k)))
    (fun {a} b ha n => by
      rw [homPart_mul]
      change ∑ k ∈ Finset.range (n + 1), homPart k a * homPart (n - k) b ∈ Isub
      apply Submodule.sum_mem
      intro k _
      exact I.mul_mem_right _ _ (ha k))
  have hJ : I ≤ J := by
    intro y hy
    rw [I, TwoSidedIdeal.mem_span_iff] at hy
    apply hy
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    intro n
    by_cases hmn : m = n
    · subst hmn
      rw [homPart_eq_self (relGen_mem_H m)]
      exact TwoSidedIdeal.subset_span ⟨m, rfl⟩
    · rw [homPart_eq_zero_of_ne (relGen_mem_H m) hmn]
      exact I.zero_mem
  have hxJ : x ∈ J := hJ hx
  rwa [TwoSidedIdeal.mem_mk'] at hxJ

noncomputable def In (n : ℕ) : Submodule K (H n) :=
  Isub.comap (H n).subtype

noncomputable def Bn (n : ℕ) : Submodule K (H n) :=
  (Submodule.exists_isCompl (In n)).choose

private lemma isCompl_In_Bn (n : ℕ) : IsCompl (In n) (Bn n) :=
  (Submodule.exists_isCompl (In n)).choose_spec

noncomputable def b (n : ℕ) : ℕ := Module.finrank K (Bn n)

private lemma finrank_In_add_b (n : ℕ) :
    Module.finrank K (In n) + b n = 4 ^ n := by
  have h1 := Submodule.finrank_add_eq_of_isCompl (isCompl_In_Bn n)
  rw [finrank_H n] at h1
  exact h1

noncomputable def mulGenRight (k : ℕ) (i : Fin 4) : H k →ₗ[K] H (k + 1) where
  toFun f := ⟨f.1 * MonoidAlgebra.single (FreeMonoid.of i) 1,
    mul_mem_H f.2 (single_mem_H (FreeMonoid.of i) 1)⟩
  map_add' f g := Subtype.ext (add_mul f.1 g.1 _)
  map_smul' c f := Subtype.ext (smul_mul_assoc c f.1 _)

noncomputable def mulRelRight (n r : ℕ) (hr : r ≤ n) : H (n - r) →ₗ[K] H n where
  toFun f := ⟨f.1 * relGen r, by
    have := mul_mem_H f.2 (relGen_mem_H r)
    rwa [Nat.sub_add_cancel hr] at this⟩
  map_add' f g := Subtype.ext (add_mul f.1 g.1 _)
  map_smul' c f := Subtype.ext (smul_mul_assoc c f.1 _)

private lemma In_zero_eq_bot : In 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨x, hxH⟩ hxI
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change x = 0
  have h1 : x ∈ I := hxI
  rw [I, TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at h1
  have hdeg_ge2 : ∀ y ∈ ((Set.univ : Set R) * Set.range relGen * Set.univ), homPart 0 y = 0 := by
    rintro y ⟨_, ⟨a, -, _, ⟨r, rfl⟩, rfl⟩, c, -, rfl⟩
    rw [homPart_mul]
    rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    have hmul0 : homPart 0 (a * relGen r) = 0 := by
      rw [homPart_mul]
      rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
      by_cases hr : r = 0
      · subst hr; rw [relGen_zero, map_zero, mul_zero]
      · rw [homPart_eq_zero_of_ne (relGen_mem_H r) hr, mul_zero]
    rw [hmul0, zero_mul]
  have h0 : ∀ y ∈ AddSubgroup.closure ((Set.univ : Set R) * Set.range relGen * Set.univ),
      homPart 0 y = 0 := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem z hz => exact hdeg_ge2 z hz
    | one => exact map_zero _
    | mul y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | inv y _ hy => rw [map_neg, hy, neg_zero]
  rw [← homPart_eq_self hxH]
  exact h0 x h1

private lemma b_zero : b 0 = 1 := by
  have h := finrank_In_add_b 0
  rw [In_zero_eq_bot, finrank_bot, zero_add, pow_zero] at h
  exact h

private lemma list_exists_append_singleton {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ l' a, l = l' ++ [a] := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[], x, rfl⟩
    | cons y ys =>
      obtain ⟨l', a, h⟩ := ih (List.cons_ne_nil y ys)
      exact ⟨x :: l', a, by simp [h]⟩

private lemma decompose_H_succ (m : ℕ) (f : R) (hf : f ∈ H (m + 1)) :
    ∃ g : Fin 4 → H m, f = ∑ i : Fin 4, (g i).1 * MonoidAlgebra.single (FreeMonoid.of i) 1 := by
  let gfun (i : Fin 4) : R :=
    Finsupp.onFinset
      (Finset.univ.image fun v : Fin m → Fin 4 => ((wordEquivFin m).symm v).1)
      (fun u => if wlen u = m then f (u * FreeMonoid.of i) else 0)
      (fun u hu => by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        by_cases hum : wlen u = m
        · exact ⟨wordEquivFin m ⟨u, hum⟩, by simp⟩
        · exact absurd (if_neg hum) hu)
  have hgH : ∀ i : Fin 4, gfun i ∈ H m := by
    intro i u hu
    simp only [gfun, Finsupp.onFinset_apply] at hu
    by_contra hne
    exact hu (if_neg hne)
  refine ⟨fun i => ⟨gfun i, hgH i⟩, ?_⟩
  ext w
  rw [Finset.sum_apply']
  by_cases hwm : wlen w = m + 1
  · have hne : w.toList ≠ [] := by
      intro hnil
      have : wlen w = 0 := by simp [wlen, hnil]
      omega
    obtain ⟨l, a, hla⟩ := list_exists_append_singleton hne
    have hw_eq : w = FreeMonoid.ofList l * FreeMonoid.of a := by
      apply FreeMonoid.toList.injective
      simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of] using hla
    have hllen : wlen (FreeMonoid.ofList l) = m := by
      have := wlen_mul (FreeMonoid.ofList l) (FreeMonoid.of a)
      rw [← hw_eq, hwm, wlen_of] at this
      omega
    have hterm : ∀ i : Fin 4, (gfun i * MonoidAlgebra.single (FreeMonoid.of i) (1 : K)) w =
        if i = a then f w else 0 := by
      intro i
      rw [MonoidAlgebra.mul_apply, Finsupp.sum]
      have hinner : ∀ u ∈ (gfun i).support,
          ((MonoidAlgebra.single (FreeMonoid.of i) (1 : K)).sum fun v c =>
            if u * v = w then (gfun i u) * c else 0) =
          if u * FreeMonoid.of i = w then gfun i u else 0 := by
        intro u _
        rw [MonoidAlgebra.sum_single_index]
        · simp
        · simp
      rw [Finset.sum_congr rfl hinner]
      split_ifs with hia
      · subst hia
        by_cases hmem : FreeMonoid.ofList l ∈ (gfun i).support
        · rw [Finset.sum_eq_single (FreeMonoid.ofList l)]
          · rw [if_pos hw_eq.symm]
            simp only [gfun, Finsupp.onFinset_apply, if_pos hllen, ← hw_eq]
          · intro u _ hne_u
            apply if_neg
            intro huw
            apply hne_u
            have := congrArg FreeMonoid.toList (huw.trans hw_eq)
            simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList] at this
            exact FreeMonoid.toList.injective (List.append_cancel_right this)
          · intro hnot; exact absurd hmem hnot
        · rw [Finsupp.mem_support_iff, not_not] at hmem
          have hfw0 : f w = 0 := by
            simpa only [gfun, Finsupp.onFinset_apply, if_pos hllen, ← hw_eq] using hmem
          rw [hfw0]
          apply Finset.sum_eq_zero
          intro u _
          split_ifs with huw
          · have : u = FreeMonoid.ofList l := by
              have := congrArg FreeMonoid.toList (huw.trans hw_eq)
              simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList] at this
              exact FreeMonoid.toList.injective (List.append_cancel_right this)
            subst this
            exact hmem
          · rfl
      · apply Finset.sum_eq_zero
        intro u _
        apply if_neg
        intro huw
        have := congrArg FreeMonoid.toList (huw.trans hw_eq)
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList] at this
        have hlast := congrArg List.getLast? this
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.some.injEq] at hlast
        exact hia hlast
    simp_rw [hterm]
    simp
  · have hfw0 : f w = 0 := by
      by_contra hne
      exact hwm (hf w hne)
    rw [hfw0]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hmem : gfun i * MonoidAlgebra.single (FreeMonoid.of i) 1 ∈ H (m + 1) :=
      mul_mem_H (hgH i) (single_mem_H (FreeMonoid.of i) 1)
    by_contra hne
    exact hwm (hmem w hne)

private lemma In_succ_le_sup (m : ℕ) :
    In (m + 1) ≤
      (⨆ i : Fin 4, (In m).map (mulGenRight m i)) ⊔
      (⨆ j : Fin m,
        (Bn j.1).map (mulRelRight (m + 1) (m + 1 - j.1) (by omega) ∘ₗ
          (LinearEquiv.ofEq _ _ (by congr 1; omega)).toLinearMap)) := by
  set T : Submodule K (H (m + 1)) :=
    (⨆ i : Fin 4, (In m).map (mulGenRight m i)) ⊔
    (⨆ j : Fin m,
      (Bn j.1).map (mulRelRight (m + 1) (m + 1 - j.1) (by omega) ∘ₗ
        (LinearEquiv.ofEq _ _ (by congr 1; omega)).toLinearMap))
  have hIn_mul_x : ∀ (a : H m) (_ : a ∈ In m) (i : Fin 4), mulGenRight m i a ∈ T :=
    fun a ha i => Submodule.mem_sup_left (Submodule.mem_iSup_of_mem i ⟨a, ha, rfl⟩)
  have hIn_mul_pos : ∀ (k j : ℕ) (hkj : k + j = m + 1) (hj : 1 ≤ j)
      (a : H k) (_ : a ∈ In k) (c : H j),
      (⟨a.1 * c.1, by rw [← hkj]; exact mul_mem_H a.2 c.2⟩ : H (m + 1)) ∈ T := by
    intro k j hkj hj a ha c
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
    obtain ⟨g, hg⟩ := decompose_H_succ j' c.1 c.2
    have heq : (⟨a.1 * c.1, by rw [← hkj]; exact mul_mem_H a.2 c.2⟩ : H (m + 1)) =
        ∑ i : Fin 4, mulGenRight m i
          ⟨a.1 * (g i).1, by
            have hkj' : k + j' = m := by omega
            rw [← hkj']
            exact mul_mem_H a.2 (g i).2⟩ := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finset_sum, mulGenRight, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hg, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc]
    rw [heq]
    apply Submodule.sum_mem
    intro i _
    apply hIn_mul_x
    exact I.mul_mem_right _ _ ha
  have hA_mul_rel : ∀ (r : ℕ) (hr : r ≤ m + 1) (a : H (m + 1 - r)),
      (⟨a.1 * relGen r, by
        have := mul_mem_H a.2 (relGen_mem_H r)
        rwa [Nat.sub_add_cancel hr] at this⟩ : H (m + 1)) ∈ T := by
    intro r hr a
    by_cases hr2 : 2 ≤ r
    · have hsup := (isCompl_In_Bn (m + 1 - r)).codisjoint.eq_top
      have ha_mem : a ∈ In (m + 1 - r) ⊔ Bn (m + 1 - r) := by rw [hsup]; trivial
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ha_mem
      have hsplit : (⟨a.1 * relGen r, by
          have := mul_mem_H a.2 (relGen_mem_H r)
          rwa [Nat.sub_add_cancel hr] at this⟩ : H (m + 1)) =
        ⟨u.1 * relGen r, by
          have := mul_mem_H u.2 (relGen_mem_H r)
          rwa [Nat.sub_add_cancel hr] at this⟩ +
        ⟨v.1 * relGen r, by
          have := mul_mem_H v.2 (relGen_mem_H r)
          rwa [Nat.sub_add_cancel hr] at this⟩ := by
        apply Subtype.ext
        change a.1 * relGen r = u.1 * relGen r + v.1 * relGen r
        rw [← add_mul]
        have hcoe : (u + v : H (m + 1 - r)).1 = a.1 := congrArg Subtype.val huv
        exact hcoe ▸ rfl
      rw [hsplit]
      apply T.add_mem
      · exact hIn_mul_pos (m + 1 - r) r (Nat.sub_add_cancel hr) (by omega)
          u hu ⟨relGen r, relGen_mem_H r⟩
      · apply Submodule.mem_sup_right
        let jFin : Fin m := ⟨m + 1 - r, by omega⟩
        apply Submodule.mem_iSup_of_mem jFin
        refine ⟨v, hv, ?_⟩
        apply Subtype.ext
        have hsub_eq : m + 1 - (m + 1 - r) = r := by omega
        change v.1 * relGen (m + 1 - (m + 1 - r)) = v.1 * relGen r
        rw [hsub_eq]
    · have hrel0 : relGen r = 0 := by
        have : r = 0 ∨ r = 1 := by omega
        rcases this with rfl | rfl
        · exact relGen_zero
        · exact relGen_one
      have : (⟨a.1 * relGen r, by
          have := mul_mem_H a.2 (relGen_mem_H r)
          rwa [Nat.sub_add_cancel hr] at this⟩ : H (m + 1)) = 0 := by
        apply Subtype.ext; simp [hrel0]
      rw [this]; exact T.zero_mem
  intro x hxI
  have hmem_I : x.1 ∈ I := hxI
  rw [I, TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at hmem_I
  have hmain : ∀ y ∈ AddSubgroup.closure ((Set.univ : Set R) * Set.range relGen * Set.univ),
      (⟨homPart (m + 1) y, homPart_mem_H (m + 1) y⟩ : H (m + 1)) ∈ T := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨_, ⟨a, -, _, ⟨r, rfl⟩, rfl⟩, c, -, rfl⟩
      have hdecomp : (⟨homPart (m + 1) (a * relGen r * c), homPart_mem_H (m + 1) _⟩ : H (m + 1)) =
          ∑ k : Fin (m + 2),
            ⟨homPart k.1 (a * relGen r) * homPart (m + 1 - k.1) c, by
              have := mul_mem_H (homPart_mem_H k.1 (a * relGen r))
                (homPart_mem_H (m + 1 - k.1) c)
              rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)] at this⟩ := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finset_sum]
        rw [homPart_mul, ← Fin.sum_univ_eq_sum_range (fun k => homPart k (a * relGen r) * homPart (m + 1 - k) c) (m + 2)]
      rw [hdecomp]
      apply Submodule.sum_mem
      intro k _
      by_cases hk : k.1 = m + 1
      · have h0 : m + 1 - k.1 = 0 := by omega
        have hc0 : homPart (m + 1 - k.1) c = MonoidAlgebra.single 1 (c 1) := by
          rw [h0]
          ext w
          rw [homPart_apply, MonoidAlgebra.single_apply]
          by_cases hw1 : w = 1
          · subst hw1; simp [wlen_one]
          · have hne0 : wlen w ≠ 0 := by
              intro hlen0
              exact hw1 (FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero hlen0))
            rw [if_neg hne0, if_neg (Ne.symm hw1)]
        have hterm : homPart k.1 (a * relGen r) * homPart (m + 1 - k.1) c =
            c 1 • homPart (m + 1) (a * relGen r) := by
          rw [hc0, hk]
          change homPart (m + 1) (a * relGen r) * algebraMap K R (c 1) = _
          rw [← Algebra.commutes, ← Algebra.smul_def]
        have hterm_sub :
            (⟨homPart k.1 (a * relGen r) * homPart (m + 1 - k.1) c, by
              have := mul_mem_H (homPart_mem_H k.1 (a * relGen r))
                (homPart_mem_H (m + 1 - k.1) c)
              rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)] at this⟩ : H (m + 1)) =
            c 1 • ⟨homPart (m + 1) (a * relGen r), homPart_mem_H (m + 1) _⟩ := by
          apply Subtype.ext; exact hterm
        rw [hterm_sub]
        apply T.smul_mem
        by_cases hr : r ≤ m + 1
        · have hmul_rel : homPart (m + 1) (a * relGen r) = homPart (m + 1 - r) a * relGen r := by
            rw [homPart_mul, Finset.sum_eq_single (m + 1 - r)]
            · rw [Nat.sub_sub_self hr, homPart_eq_self (relGen_mem_H r)]
            · intro j hj hne
              have hjle : j ≤ m + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
              have hne' : r ≠ m + 1 - j := by omega
              rw [homPart_eq_zero_of_ne (relGen_mem_H r) hne', mul_zero]
            · intro hnot
              exact absurd (Finset.mem_range.mpr (by omega)) hnot
          have hsub_eq : (⟨homPart (m + 1) (a * relGen r), homPart_mem_H (m + 1) _⟩ : H (m + 1)) =
              ⟨(homPart (m + 1 - r) a) * relGen r, by
                have := mul_mem_H (homPart_mem_H (m + 1 - r) a) (relGen_mem_H r)
                rwa [Nat.sub_add_cancel hr] at this⟩ := Subtype.ext hmul_rel
          rw [hsub_eq]
          exact hA_mul_rel r hr ⟨homPart (m + 1 - r) a, homPart_mem_H (m + 1 - r) a⟩
        · have hzero : homPart (m + 1) (a * relGen r) = 0 := by
            rw [homPart_mul]
            apply Finset.sum_eq_zero
            intro j hj
            have hjle : j ≤ m + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            rw [homPart_eq_zero_of_ne (relGen_mem_H r) (by omega), mul_zero]
          have : (⟨homPart (m + 1) (a * relGen r), homPart_mem_H (m + 1) _⟩ : H (m + 1)) = 0 :=
            Subtype.ext hzero
          rw [this]; exact T.zero_mem
      · have hjpos : 1 ≤ m + 1 - k.1 := by omega
        have hIn_k : (⟨homPart k.1 (a * relGen r), homPart_mem_H k.1 _⟩ : H k.1) ∈ In k.1 := by
          apply homPart_mem_I
          exact I.mul_mem_left a _ (TwoSidedIdeal.subset_span ⟨r, rfl⟩)
        exact hIn_mul_pos k.1 (m + 1 - k.1) (Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)) hjpos
          ⟨homPart k.1 (a * relGen r), homPart_mem_H k.1 _⟩ hIn_k
          ⟨homPart (m + 1 - k.1) c, homPart_mem_H (m + 1 - k.1) c⟩
    | one =>
      have : (⟨homPart (m + 1) 0, homPart_mem_H (m + 1) 0⟩ : H (m + 1)) = 0 :=
        Subtype.ext (map_zero _)
      rw [this]; exact T.zero_mem
    | mul y z _ _ hy hz =>
      have : (⟨homPart (m + 1) (y + z), homPart_mem_H (m + 1) _⟩ : H (m + 1)) =
          ⟨homPart (m + 1) y, homPart_mem_H (m + 1) y⟩ +
          ⟨homPart (m + 1) z, homPart_mem_H (m + 1) z⟩ := Subtype.ext (map_add _ _ _)
      rw [this]; exact T.add_mem hy hz
    | inv y _ hy =>
      have : (⟨homPart (m + 1) (-y), homPart_mem_H (m + 1) _⟩ : H (m + 1)) =
          -⟨homPart (m + 1) y, homPart_mem_H (m + 1) y⟩ := Subtype.ext (map_neg _ _)
      rw [this]; exact T.neg_mem hy
  have hx_eq : x = ⟨homPart (m + 1) x.1, homPart_mem_H (m + 1) x.1⟩ :=
    Subtype.ext (homPart_eq_self x.2).symm
  rw [hx_eq]
  exact hmain x.1 hmem_I

private lemma finrank_sup_le {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S T : Submodule K V) :
    Module.finrank K ↥(S ⊔ T) ≤ Module.finrank K S + Module.finrank K T := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S T
  omega

private lemma finrank_iSup_le_sum {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : ι → Submodule K V) :
    Module.finrank K ↥(⨆ i, S i) ≤ ∑ i, Module.finrank K (S i) := by
  have haux : ∀ s : Finset ι, Module.finrank K ↥(⨆ i ∈ s, S i) ≤ ∑ i ∈ s, Module.finrank K (S i) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have hbot : (⨆ i ∈ (∅ : Finset ι), S i) = ⊥ := by simp
      rw [hbot, finrank_bot, Finset.sum_empty]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsup : (⨆ i ∈ insert a s, S i) = S a ⊔ (⨆ i ∈ s, S i) := by
        simp [iSup_or, iSup_sup_eq]
      rw [hsup]
      exact (finrank_sup_le (S a) (⨆ i ∈ s, S i)).trans (Nat.add_le_add_left ih _)
  have htop : (⨆ i, S i) = ⨆ i ∈ (Finset.univ : Finset ι), S i := by simp
  rw [htop]
  exact haux Finset.univ

private lemma b_recurrence (m : ℕ) :
    4 * b m ≤ b (m + 1) + ∑ j ∈ Finset.range m, b j := by
  have hle := Submodule.finrank_mono (In_succ_le_sup m)
  have h1 := finrank_sup_le
    (⨆ i : Fin 4, (In m).map (mulGenRight m i))
    (⨆ j : Fin m,
      (Bn j.1).map (mulRelRight (m + 1) (m + 1 - j.1) (by omega) ∘ₗ
        (LinearEquiv.ofEq _ _ (by congr 1; omega)).toLinearMap))
  have h2 : Module.finrank K ↥(⨆ i : Fin 4, (In m).map (mulGenRight m i)) ≤
      4 * Module.finrank K (In m) := by
    calc Module.finrank K ↥(⨆ i : Fin 4, (In m).map (mulGenRight m i))
        ≤ ∑ i : Fin 4, Module.finrank K ↥((In m).map (mulGenRight m i)) := finrank_iSup_le_sum _
      _ ≤ ∑ _i : Fin 4, Module.finrank K (In m) :=
          Finset.sum_le_sum fun i _ => Submodule.finrank_map_le _ _
      _ = 4 * Module.finrank K (In m) := by simp
  have h3 : Module.finrank K ↥(⨆ j : Fin m,
        (Bn j.1).map (mulRelRight (m + 1) (m + 1 - j.1) (by omega) ∘ₗ
          (LinearEquiv.ofEq _ _ (by congr 1; omega)).toLinearMap)) ≤
      ∑ j ∈ Finset.range m, b j := by
    calc Module.finrank K ↥(⨆ j : Fin m,
          (Bn j.1).map (mulRelRight (m + 1) (m + 1 - j.1) (by omega) ∘ₗ
            (LinearEquiv.ofEq _ _ (by congr 1; omega)).toLinearMap))
        ≤ ∑ j : Fin m,
            Module.finrank K ↥((Bn j.1).map (mulRelRight (m + 1) (m + 1 - j.1) (by omega) ∘ₗ
              (LinearEquiv.ofEq _ _ (by congr 1; omega)).toLinearMap)) :=
          finrank_iSup_le_sum _
      _ ≤ ∑ j : Fin m, b j.1 :=
          Finset.sum_le_sum fun j _ => Submodule.finrank_map_le _ _
      _ = ∑ j ∈ Finset.range m, b j := Fin.sum_univ_eq_sum_range b m
  have hIn_bound : Module.finrank K (In (m + 1)) ≤
      4 * Module.finrank K (In m) + ∑ j ∈ Finset.range m, b j := by
    omega
  have hm := finrank_In_add_b m
  have hm1 := finrank_In_add_b (m + 1)
  have hpow : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
  omega

private lemma b_ge_two_mul : ∀ n : ℕ, 2 * b n ≤ b (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsum : ∑ j ∈ Finset.range n, b j ≤ b n := by
      have hle : ∀ k, k ≤ n → ∑ j ∈ Finset.range k, b j ≤ b k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          rw [Finset.sum_range_succ]
          have h1 := ihk (by omega)
          have h2 := ih k (by omega)
          omega
      exact hle n (le_refl n)
    have hrec := b_recurrence n
    omega

private lemma b_pos (n : ℕ) : 0 < b n := by
  induction n with
  | zero => rw [b_zero]; omega
  | succ m ih =>
    have := b_ge_two_mul m
    omega

abbrev A := I.ringCon.Quotient

noncomputable local instance (priority := high) instRingA : Ring A := inferInstance
noncomputable local instance (priority := high) instAlgebraKA : Algebra K A := inferInstance
noncomputable local instance (priority := high) instModuleKA : Module K A := inferInstance

noncomputable def mkAlg : R →ₐ[K] A where
  toRingHom := I.ringCon.mk'
  commutes' _ := rfl

private lemma mkAlg_surjective : Function.Surjective mkAlg :=
  Quotient.mk''_surjective

private lemma mkAlg_eq_zero_iff (x : R) : mkAlg x = 0 ↔ x ∈ I := by
  change (x : A) = (0 : R) ↔ x ∈ I
  rw [RingCon.eq]
  rfl

private lemma finiteType_A : Algebra.FiniteType K A := by
  have hFT_R : Algebra.FiniteType K R := by
    refine ⟨⟨Finset.univ.image (fun i : Fin 4 => MonoidAlgebra.single (FreeMonoid.of i) (1 : K)), ?_⟩⟩
    rw [eq_top_iff]
    intro f _
    rw [← MonoidAlgebra.sum_single f]
    rw [Finsupp.sum]
    apply Subalgebra.sum_mem
    intro w _
    have hsc : MonoidAlgebra.single w (f w) = f w • MonoidAlgebra.single w (1 : K) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsc]
    apply Subalgebra.smul_mem
    have hword : ∀ l : List (Fin 4),
        MonoidAlgebra.single (FreeMonoid.ofList l) (1 : K) ∈
          Algebra.adjoin K
            ((Finset.univ.image (fun i : Fin 4 => MonoidAlgebra.single (FreeMonoid.of i) (1 : K)) : Finset R) : Set R) := by
      intro l
      induction l with
      | nil =>
        change (1 : R) ∈ _
        exact Subalgebra.one_mem _
      | cons i tl ih =>
        have hmul : MonoidAlgebra.single (FreeMonoid.ofList (i :: tl)) (1 : K) =
            MonoidAlgebra.single (FreeMonoid.of i) (1 : K) *
            MonoidAlgebra.single (FreeMonoid.ofList tl) (1 : K) := by
          rw [single_mul_single, mul_one]
          rfl
        rw [hmul]
        apply Subalgebra.mul_mem
        · apply Algebra.subset_adjoin
          simp
        · exact ih
    simpa [FreeMonoid.ofList_toList] using hword w.toList
  exact hFT_R.of_surjective mkAlg mkAlg_surjective

private lemma isIntegral_A : Algebra.IsIntegral K A := by
  refine ⟨fun a => ?_⟩
  obtain ⟨f, rfl⟩ := mkAlg_surjective a
  let c : K := f 1
  let g : R := f - algebraMap K R c
  have hg_Rplus : g ∈ Rplus := by
    change (f - MonoidAlgebra.single (1 : W) c) 1 = 0
    rw [Finsupp.sub_apply, MonoidAlgebra.single_apply, if_pos rfl, sub_self]
  obtain ⟨k, hk⟩ := enumRplus_surjective ⟨g, hg_Rplus⟩
  have hgk : (enumRplus k).1 = g := congrArg Subtype.val hk
  have hpowI : g ^ expSeq k ∈ I := by
    rw [← hgk]
    exact pow_mem_I k
  have hpow0 : (mkAlg g) ^ expSeq k = 0 := by
    rw [← map_pow, mkAlg_eq_zero_iff]
    exact hpowI
  have hfg : mkAlg f - algebraMap K A c = mkAlg g := by
    simp only [g, map_sub, AlgHom.commutes]
  refine ⟨(Polynomial.X - Polynomial.C c) ^ expSeq k, ?_, ?_⟩
  · exact (Polynomial.monic_X_sub_C c).pow (expSeq k)
  · rw [← Polynomial.aeval_def, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        hfg, hpow0]

private lemma not_finiteDimensional_A : ¬ FiniteDimensional K A := by
  intro hfin
  have hv_exists : ∀ n : ℕ, ∃ v : H n, v ∈ Bn n ∧ v ≠ 0 := by
    intro n
    have hpos : 0 < Module.finrank K (Bn n) := b_pos n
    have hnt : Nontrivial (Bn n) := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : Bn n)
    exact ⟨v, hv, fun h0 => hne (Subtype.ext h0)⟩
  choose v hv_mem hv_ne using hv_exists
  have hli : LinearIndependent K (fun n : ℕ => mkAlg (v n).1) := by
    rw [linearIndependent_iff']
    intro s c hsum n hn
    have hmemI : (∑ j ∈ s, c j • (v j).1) ∈ I := by
      rw [← mkAlg_eq_zero_iff, map_sum]
      simpa only [map_smul] using hsum
    have hhom : homPart n (∑ j ∈ s, c j • (v j).1) ∈ I := homPart_mem_I hmemI n
    have hhom_eq : homPart n (∑ j ∈ s, c j • (v j).1) = c n • (v n).1 := by
      rw [map_sum, Finset.sum_eq_single n]
      · rw [map_smul, homPart_eq_self (v n).2]
      · intro j _ hjne
        rw [map_smul, homPart_eq_zero_of_ne (v j).2 hjne, smul_zero]
      · intro hnot; exact absurd hn hnot
    rw [hhom_eq] at hhom
    have hIn : c n • v n ∈ In n := hhom
    have hBn : c n • v n ∈ Bn n := (Bn n).smul_mem (c n) (hv_mem n)
    have hdisj : Disjoint (In n) (Bn n) := (isCompl_In_Bn n).disjoint
    have hzero : c n • v n = 0 := by
      have : c n • v n ∈ In n ⊓ Bn n := ⟨hIn, hBn⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot] at this
    rcases smul_eq_zero.mp hzero with hc0 | hv0
    · exact hc0
    · exact absurd hv0 (hv_ne n)
  have hfin_nat : Finite ℕ := hli.finite
  exact not_finite ℕ

end GolodShafarevich

/--
There exists a field $k$ and a (not necessarily commutative) ring $A$
such that $A$ is integral and finitely generated over $k$ but $\dim_k A$ is not finite.
-/
theorem exists_integral_finiteType_not_finiteDimensional : ∃ (k A : Type) (_ : Field k)
    (_ : Ring A) (_ : Algebra k A),
    Algebra.IsIntegral k A ∧ Algebra.FiniteType k A ∧ ¬ FiniteDimensional k A := by
  exact ⟨GolodShafarevich.K, GolodShafarevich.A, inferInstance, inferInstance, inferInstance,
    GolodShafarevich.isIntegral_A, GolodShafarevich.finiteType_A,
    GolodShafarevich.not_finiteDimensional_A⟩
