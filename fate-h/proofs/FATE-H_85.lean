import Mathlib


open Submodule
open Finset
open Submodule

private lemma ideal_pow_mono {A : Type} [CommRing A] {I J : Ideal A} (h : I ≤ J) :
    ∀ n : ℕ, I ^ n ≤ J ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono (ideal_pow_mono h n) h

private lemma ideal_add_pow_le_aux {A : Type} [CommRing A] (𝒜 ℬ : Ideal A) :
    ∀ s k l : ℕ, k + l ≤ s + 1 → (𝒜 + ℬ) ^ s ≤ 𝒜 ^ k + ℬ ^ l := by
  intro s
  induction s with
  | zero =>
    intro k l hkl
    have hk0 : k = 0 ∨ l = 0 := by omega
    rcases hk0 with rfl | rfl <;> simp
  | succ s ih =>
    intro k l hkl
    cases k with
    | zero => simp
    | succ k =>
      cases l with
      | zero => simp
      | succ l =>
        rw [pow_succ, mul_add]
        refine sup_le ?_ ?_
        · have h1 : (𝒜 + ℬ) ^ s ≤ 𝒜 ^ k + ℬ ^ (l + 1) := ih k (l + 1) (by omega)
          calc (𝒜 + ℬ) ^ s * 𝒜 ≤ (𝒜 ^ k + ℬ ^ (l + 1)) * 𝒜 := Ideal.mul_mono_left h1
            _ = 𝒜 ^ k * 𝒜 + ℬ ^ (l + 1) * 𝒜 := add_mul _ _ _
            _ ≤ 𝒜 ^ (k + 1) + ℬ ^ (l + 1) := by
                rw [pow_succ]
                exact sup_le_sup_left Ideal.mul_le_right _
        · have h2 : (𝒜 + ℬ) ^ s ≤ 𝒜 ^ (k + 1) + ℬ ^ l := ih (k + 1) l (by omega)
          calc (𝒜 + ℬ) ^ s * ℬ ≤ (𝒜 ^ (k + 1) + ℬ ^ l) * ℬ := Ideal.mul_mono_left h2
            _ = 𝒜 ^ (k + 1) * ℬ + ℬ ^ l * ℬ := add_mul _ _ _
            _ ≤ 𝒜 ^ (k + 1) + ℬ ^ (l + 1) := by
                rw [pow_succ]
                exact sup_le_sup_right Ideal.mul_le_right _

private lemma ideal_add_pow_smul_le {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (𝒜 ℬ : Ideal A) (k l : ℕ) :
    ((𝒜 + ℬ) ^ (k + l) • ⊤ : Submodule A M) ≤
      (𝒜 ^ k • ⊤ : Submodule A M) ⊔ (ℬ ^ l • ⊤ : Submodule A M) := by
  rw [Submodule.smul_le]
  intro r hr m _
  have hr' : r ∈ 𝒜 ^ k ⊔ ℬ ^ l := ideal_add_pow_le_aux 𝒜 ℬ (k + l) k l (by omega) hr
  rw [Submodule.mem_sup] at hr'
  obtain ⟨a, ha, b, hb, rfl⟩ := hr'
  rw [add_smul]
  exact Submodule.add_mem_sup (Submodule.smul_mem_smul ha Submodule.mem_top)
    (Submodule.smul_mem_smul hb Submodule.mem_top)

private lemma mkQ_mem_smul_iff {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (I J : Ideal A) (m : M) :
    Submodule.mkQ (J • ⊤ : Submodule A M) m ∈
        (I • ⊤ : Submodule A (M ⧸ (J • ⊤ : Submodule A M))) ↔
      m ∈ (I • ⊤ : Submodule A M) ⊔ (J • ⊤ : Submodule A M) := by
  have hmap : Submodule.map (Submodule.mkQ (J • ⊤ : Submodule A M)) (I • ⊤ : Submodule A M) =
      (I • ⊤ : Submodule A (M ⧸ (J • ⊤ : Submodule A M))) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  rw [← hmap, Submodule.mem_map]
  constructor
  · rintro ⟨a, ha, hma⟩
    have hsub : m - a ∈ (J • ⊤ : Submodule A M) := by
      rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply]
      exact hma.symm
    have heq : m = a + (m - a) := (add_sub_cancel a m).symm
    rw [heq]
    exact Submodule.add_mem_sup ha hsub
  · intro hm
    rw [Submodule.mem_sup] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    refine ⟨a, ha, ?_⟩
    rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hb, add_zero]

private lemma ker_map_mkQ_eq_smul {A M : Type} [CommRing A] [IsNoetherianRing A]
    (𝒜 ℬ : Ideal A) [AddCommGroup M] [Module A M] [Module.Finite A M] (n : ℕ) :
    LinearMap.ker
      ((AdicCompletion.map 𝒜 (Submodule.mkQ (ℬ ^ n • ⊤ : Submodule A M))).restrictScalars A) =
      (ℬ ^ n • ⊤ : Submodule A (AdicCompletion 𝒜 M)) := by
  classical
  set B : Submodule A M := ℬ ^ n • ⊤
  have hBexact : Function.Exact B.subtype (Submodule.mkQ B) := by
    intro x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.coe_subtype]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨⟨y, hy⟩, rfl⟩; exact hy⟩
  have hexact : Function.Exact
      (AdicCompletion.map 𝒜 B.subtype)
      (AdicCompletion.map 𝒜 (Submodule.mkQ B)) :=
    AdicCompletion.map_exact (Submodule.injective_subtype B) hBexact (Submodule.mkQ_surjective B)
  have hker_eq_range :
      LinearMap.ker ((AdicCompletion.map 𝒜 (Submodule.mkQ B)).restrictScalars A) =
        LinearMap.range ((AdicCompletion.map 𝒜 B.subtype).restrictScalars A) := by
    ext x
    exact hexact x
  rw [hker_eq_range]
  apply le_antisymm
  · obtain ⟨s, hs⟩ := IsNoetherian.noetherian (ℬ ^ n)
    have hs_ideal : Ideal.span (s : Set A) = ℬ ^ n := hs
    let φ : (s → M) →ₗ[A] B :=
      { toFun := fun v =>
          ⟨∑ i : s, (i : A) • v i,
            Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem_smul (hs_ideal ▸ Ideal.subset_span i.2) Submodule.mem_top⟩
        map_add' := fun v w => by
          apply Subtype.ext
          change ∑ i : s, (i : A) • (v i + w i) =
            (∑ i : s, (i : A) • v i) + ∑ i : s, (i : A) • w i
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => smul_add (i : A) (v i) (w i)
        map_smul' := fun r v => by
          apply Subtype.ext
          change ∑ i : s, (i : A) • (r • v i) = r • ∑ i : s, (i : A) • v i
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => smul_comm (i : A) r (v i) }
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ (Ideal.span (s : Set A)) • (⊤ : Submodule A M) := by
        rw [hs_ideal]
        exact hx
      suffices ∃ v : s → M, (φ v : M) = x by
        obtain ⟨v, hv⟩ := this
        exact ⟨v, Subtype.ext hv⟩
      refine Submodule.smul_induction_on hx' (fun r hr m _ => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
      · change r ∈ Submodule.span A (s : Set A) at hr
        refine Submodule.span_induction (p := fun r _ => ∃ v : s → M, (φ v : M) = r • m)
          ?_ ?_ ?_ ?_ hr
        · intro a ha
          refine ⟨fun i => if i = ⟨a, ha⟩ then m else 0, ?_⟩
          change ∑ i : s, (i : A) • (if i = ⟨a, ha⟩ then m else 0) = a • m
          have hterm : ∀ i : s, (i : A) • (if i = ⟨a, ha⟩ then m else 0) =
              if i = ⟨a, ha⟩ then a • m else 0 := by
            intro i
            split_ifs with h
            · rw [h]
            · rw [smul_zero]
          simp_rw [hterm]
          simp
        · refine ⟨0, ?_⟩
          simp
        · rintro r₁ r₂ _ _ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩
          refine ⟨v₁ + v₂, ?_⟩
          rw [map_add, Submodule.coe_add, h₁, h₂, add_smul]
        · rintro c r₁ _ ⟨v₁, h₁⟩
          refine ⟨c • v₁, ?_⟩
          rw [map_smul, SetLike.val_smul, h₁, smul_eq_mul, mul_smul]
      · obtain ⟨v₁, hv₁⟩ := h₁
        obtain ⟨v₂, hv₂⟩ := h₂
        refine ⟨v₁ + v₂, ?_⟩
        rw [map_add, Submodule.coe_add, hv₁, hv₂]
    have hmap_φ_surj := AdicCompletion.map_surjective 𝒜 hφ_surj
    rintro y ⟨w, rfl⟩
    obtain ⟨z, rfl⟩ := hmap_φ_surj w
    have hsum :
        AdicCompletion.map 𝒜 B.subtype (AdicCompletion.map 𝒜 φ z) =
          ∑ i : s, (i : A) • AdicCompletion.map 𝒜 (LinearMap.proj (R := A) i) z := by
      apply AdicCompletion.ext
      intro k
      rw [AdicCompletion.map_comp_apply, AdicCompletion.map_val_apply,
        AdicCompletion.val_sum_apply]
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (z.val k)
      simp only [AdicCompletion.val_smul_apply, AdicCompletion.map_val_apply, ← hv,
        LinearMap.reduceModIdeal_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.proj_apply]
      change Submodule.Quotient.mk (p := (𝒜 ^ k • ⊤ : Submodule A M)) (∑ i : s, (i : A) • v i) =
        ∑ i : s, (i : A) • Submodule.Quotient.mk (p := (𝒜 ^ k • ⊤ : Submodule A M)) (v i)
      rw [← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Submodule.mkQ_apply]
    change AdicCompletion.map 𝒜 B.subtype (AdicCompletion.map 𝒜 φ z) ∈ _
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (hs_ideal ▸ Ideal.subset_span i.2) Submodule.mem_top
  · rw [Submodule.smul_le]
    intro r hr x _
    let g : M →ₗ[A] B :=
      { toFun := fun m => ⟨r • m, Submodule.smul_mem_smul hr Submodule.mem_top⟩
        map_add' := fun m₁ m₂ => by
          apply Subtype.ext
          exact smul_add r m₁ m₂
        map_smul' := fun c m => by
          apply Subtype.ext
          exact smul_comm r c m }
    refine ⟨AdicCompletion.map 𝒜 g x, ?_⟩
    change AdicCompletion.map 𝒜 B.subtype (AdicCompletion.map 𝒜 g x) = r • x
    apply AdicCompletion.ext
    intro k
    rw [AdicCompletion.map_comp_apply, AdicCompletion.map_val_apply,
      AdicCompletion.val_smul_apply]
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val k)
    rw [← hm, LinearMap.reduceModIdeal_apply]
    exact (Submodule.Quotient.mk_smul (𝒜 ^ k • ⊤ : Submodule A M) r m).symm

private noncomputable def projBar {A M : Type} [CommRing A] (𝒜 ℬ : Ideal A)
    [AddCommGroup M] [Module A M] (n : ℕ) :
    (AdicCompletion 𝒜 M ⧸ (ℬ ^ n • ⊤ : Submodule A (AdicCompletion 𝒜 M))) →ₗ[A]
      M ⧸ ((𝒜 + ℬ) ^ n • ⊤ : Submodule A M) :=
  let qA : M ⧸ (𝒜 ^ n • ⊤ : Submodule A M) →ₗ[A] M ⧸ ((𝒜 + ℬ) ^ n • ⊤ : Submodule A M) :=
    Submodule.liftQ (𝒜 ^ n • ⊤ : Submodule A M)
      (Submodule.mkQ ((𝒜 + ℬ) ^ n • ⊤ : Submodule A M)) (by
        rw [Submodule.ker_mkQ]
        exact Submodule.smul_mono_left (ideal_pow_mono le_sup_left n))
  Submodule.liftQ (ℬ ^ n • ⊤ : Submodule A (AdicCompletion 𝒜 M))
    (qA.comp (AdicCompletion.eval 𝒜 M n)) (by
      rw [Submodule.smul_le]
      intro r hr x _
      rw [LinearMap.mem_ker, map_smul, LinearMap.comp_apply]
      obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (qA (AdicCompletion.eval 𝒜 M n x))
      rw [← hm, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (ideal_pow_mono le_sup_right n hr) Submodule.mem_top)

private lemma projBar_mk {A M : Type} [CommRing A] (𝒜 ℬ : Ideal A)
    [AddCommGroup M] [Module A M] (n : ℕ) (x : AdicCompletion 𝒜 M) (m : M)
    (hm : x.val n = Submodule.Quotient.mk m) :
    projBar 𝒜 ℬ n (Submodule.Quotient.mk x) = Submodule.Quotient.mk m := by
  unfold projBar
  rw [Submodule.liftQ_apply, LinearMap.comp_apply, AdicCompletion.eval_apply, hm,
    Submodule.liftQ_apply, Submodule.mkQ_apply]

private noncomputable def fwdMap {A M : Type} [CommRing A] (𝒜 ℬ : Ideal A)
    [AddCommGroup M] [Module A M] :
    AdicCompletion ℬ (AdicCompletion 𝒜 M) →ₗ[A] AdicCompletion (𝒜 + ℬ) M :=
  AdicCompletion.lift (𝒜 + ℬ)
    (fun n => (projBar 𝒜 ℬ n).comp (AdicCompletion.eval ℬ (AdicCompletion 𝒜 M) n))
    (fun {m n} hmn => LinearMap.ext fun X => by
      simp only [LinearMap.comp_apply, AdicCompletion.eval_apply]
      rw [← X.property hmn]
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (X.val n)
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
      have ha' : x.val m = Submodule.Quotient.mk a := by
        rw [← x.property hmn, ← ha, AdicCompletion.transitionMap_mk]
      rw [← hx, AdicCompletion.transitionMap_mk, projBar_mk 𝒜 ℬ n x a ha.symm,
        projBar_mk 𝒜 ℬ m x a ha', AdicCompletion.transitionMap_mk])

private lemma fwdMap_val {A M : Type} [CommRing A] (𝒜 ℬ : Ideal A)
    [AddCommGroup M] [Module A M] (X : AdicCompletion ℬ (AdicCompletion 𝒜 M)) (n : ℕ) :
    (fwdMap 𝒜 ℬ X).val n = projBar 𝒜 ℬ n (X.val n) :=
  rfl

/-- Let $A$ be a Noetherian ring and let $\mathfrak{a}, \mathfrak{b}$ be ideals in $A$. If $M$ is
any $A$-module, let $M_{\mathfrak{a}}$, $M_{\mathfrak{b}}$ denote its $\mathfrak{a}$-adic and
$\mathfrak{b}$-adic completions respectively. If $M$ is finitely generated, prove that
$(M_{\mathfrak{a}})_{\mathfrak{b}} \cong M_{\mathfrak{a} + \mathfrak{b}}$. -/
theorem nonempty_adicCompletion_adicCompletion_linearEquiv {A M : Type} [CommRing A]
    [IsNoetherianRing A] (𝒜 : Ideal A) [AddCommGroup M]
    [Module A M] [Module.Finite A M] (ℬ : Ideal A) :
    Nonempty (AdicCompletion ℬ (AdicCompletion 𝒜 M) ≃ₗ[A] AdicCompletion (𝒜 + ℬ) M) := by
  have hinj : Function.Injective (fwdMap 𝒜 ℬ (M := M)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    apply AdicCompletion.ext
    intro n
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (X.val n)
    rw [← hx, AdicCompletion.val_zero_apply, Submodule.Quotient.mk_eq_zero,
      ← ker_map_mkQ_eq_smul 𝒜 ℬ n, LinearMap.mem_ker]
    change AdicCompletion.map 𝒜 (Submodule.mkQ (ℬ ^ n • ⊤ : Submodule A M)) x = 0
    apply AdicCompletion.ext
    intro k
    rw [AdicCompletion.val_zero_apply]
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (X.val (k + n))
    have hxy : x - y ∈ (ℬ ^ n • ⊤ : Submodule A (AdicCompletion 𝒜 M)) := by
      rw [← Submodule.Quotient.eq, hx, ← X.property (Nat.le_add_left n k), ← hy,
        AdicCompletion.transitionMap_mk]
    rw [← ker_map_mkQ_eq_smul 𝒜 ℬ n, LinearMap.mem_ker] at hxy
    have hmap_eq :
        AdicCompletion.map 𝒜 (Submodule.mkQ (ℬ ^ n • ⊤ : Submodule A M)) x =
          AdicCompletion.map 𝒜 (Submodule.mkQ (ℬ ^ n • ⊤ : Submodule A M)) y := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact hxy
    rw [hmap_eq, AdicCompletion.map_val_apply]
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (y.val (k + n))
    have hm_k : y.val k = Submodule.Quotient.mk m := by
      rw [← y.property (Nat.le_add_right k n), ← hm, AdicCompletion.transitionMap_mk]
    rw [hm_k, LinearMap.reduceModIdeal_apply, Submodule.Quotient.mk_eq_zero,
      mkQ_mem_smul_iff (𝒜 ^ k) (ℬ ^ n) m]
    apply ideal_add_pow_smul_le 𝒜 ℬ k n
    have hzero : (fwdMap 𝒜 ℬ X).val (k + n) = 0 := by rw [hX]; rfl
    rw [fwdMap_val, ← hy, projBar_mk 𝒜 ℬ (k + n) y m hm.symm,
      Submodule.Quotient.mk_eq_zero] at hzero
    exact hzero
  have hsurj : Function.Surjective (fwdMap 𝒜 ℬ (M := M)) := by
    intro Y
    obtain ⟨y, rfl⟩ := AdicCompletion.mk_surjective (𝒜 + ℬ) M Y
    have hcauchy : ∀ n : ℕ,
        AdicCompletion.IsAdicCauchy 𝒜 (M ⧸ (ℬ ^ n • ⊤ : Submodule A M))
          (fun k => Submodule.mkQ (ℬ ^ n • ⊤ : Submodule A M) (y (k + n))) := by
      intro n k₁ k₂ hk
      rw [SModEq.sub_mem, ← map_sub, mkQ_mem_smul_iff (𝒜 ^ k₁) (ℬ ^ n)]
      exact ideal_add_pow_smul_le 𝒜 ℬ k₁ n
        (SModEq.sub_mem.mp (y.property (Nat.add_le_add_right hk n)))
    let w : ∀ n : ℕ, AdicCompletion 𝒜 (M ⧸ (ℬ ^ n • ⊤ : Submodule A M)) :=
      fun n => AdicCompletion.mk 𝒜 _ ⟨fun k => Submodule.mkQ (ℬ ^ n • ⊤ : Submodule A M) (y (k + n)),
        hcauchy n⟩
    have hex : ∀ n : ℕ, ∃ x : AdicCompletion 𝒜 M,
        AdicCompletion.map 𝒜 (Submodule.mkQ (ℬ ^ n • ⊤ : Submodule A M)) x = w n :=
      fun n => AdicCompletion.map_surjective 𝒜 (Submodule.mkQ_surjective _) (w n)
    choose x hx using hex
    let X : AdicCompletion ℬ (AdicCompletion 𝒜 M) :=
      ⟨fun n => Submodule.Quotient.mk (x n), by
        intro n₁ n₂ hn
        rw [AdicCompletion.transitionMap_mk, Submodule.Quotient.eq,
          ← ker_map_mkQ_eq_smul 𝒜 ℬ n₁, LinearMap.mem_ker]
        change AdicCompletion.map 𝒜 (Submodule.mkQ (ℬ ^ n₁ • ⊤ : Submodule A M)) (x n₂ - x n₁) = 0
        rw [map_sub, sub_eq_zero, hx n₁]
        have hcomp :
            Submodule.mkQ (ℬ ^ n₁ • ⊤ : Submodule A M) =
              (AdicCompletion.transitionMap ℬ M hn).comp
                (Submodule.mkQ (ℬ ^ n₂ • ⊤ : Submodule A M)) :=
          LinearMap.ext fun m => (AdicCompletion.transitionMap_mk ℬ M hn m).symm
        rw [hcomp, ← AdicCompletion.map_comp_apply, hx n₂]
        apply AdicCompletion.ext
        intro k
        rw [AdicCompletion.map_val_apply]
        dsimp only [w]
        rw [AdicCompletion.mk_apply_coe, AdicCompletion.mk_apply_coe, Submodule.mkQ_apply,
          Submodule.mkQ_apply, LinearMap.reduceModIdeal_apply]
        change Submodule.Quotient.mk
            ((AdicCompletion.transitionMap ℬ M hn)
              (Submodule.mkQ (ℬ ^ n₂ • ⊤ : Submodule A M) (y (k + n₂)))) =
          Submodule.Quotient.mk
            (Submodule.mkQ (ℬ ^ n₁ • ⊤ : Submodule A M) (y (k + n₁)))
        rw [Submodule.mkQ_apply, AdicCompletion.transitionMap_mk, Submodule.Quotient.eq,
          ← Submodule.mkQ_apply, ← map_sub, mkQ_mem_smul_iff (𝒜 ^ k) (ℬ ^ n₁)]
        have hsub : y (k + n₁) - y (k + n₂) ∈ ((𝒜 + ℬ) ^ (k + n₁) • ⊤ : Submodule A M) :=
          SModEq.sub_mem.mp (y.property (Nat.add_le_add_left hn k))
        have hsub' : y (k + n₂) - y (k + n₁) ∈ ((𝒜 + ℬ) ^ (k + n₁) • ⊤ : Submodule A M) := by
          rw [← neg_sub]
          exact Submodule.neg_mem _ hsub
        exact ideal_add_pow_smul_le 𝒜 ℬ k n₁ hsub'⟩
    refine ⟨X, ?_⟩
    apply AdicCompletion.ext
    intro n
    rw [fwdMap_val]
    change projBar 𝒜 ℬ n (Submodule.Quotient.mk (x n)) = Submodule.Quotient.mk (y n)
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ ((x n).val n)
    rw [projBar_mk 𝒜 ℬ n (x n) m hm.symm, Submodule.Quotient.eq]
    have hwn := congrArg
      (fun u : AdicCompletion 𝒜 (M ⧸ (ℬ ^ n • ⊤ : Submodule A M)) => u.val n) (hx n)
    dsimp only [w] at hwn
    rw [AdicCompletion.map_val_apply, ← hm, LinearMap.reduceModIdeal_apply,
      AdicCompletion.mk_apply_coe, Submodule.mkQ_apply] at hwn
    change Submodule.Quotient.mk (Submodule.mkQ (ℬ ^ n • ⊤ : Submodule A M) m) =
      Submodule.Quotient.mk (Submodule.mkQ (ℬ ^ n • ⊤ : Submodule A M) (y (n + n))) at hwn
    rw [Submodule.Quotient.eq, ← map_sub, mkQ_mem_smul_iff (𝒜 ^ n) (ℬ ^ n)] at hwn
    have hle : (𝒜 ^ n • ⊤ : Submodule A M) ⊔ (ℬ ^ n • ⊤ : Submodule A M) ≤
        ((𝒜 + ℬ) ^ n • ⊤ : Submodule A M) :=
      sup_le (Submodule.smul_mono_left (ideal_pow_mono le_sup_left n))
        (Submodule.smul_mono_left (ideal_pow_mono le_sup_right n))
    have h1 : m - y (n + n) ∈ ((𝒜 + ℬ) ^ n • ⊤ : Submodule A M) := hle hwn
    have h2 : y (n + n) - y n ∈ ((𝒜 + ℬ) ^ n • ⊤ : Submodule A M) := by
      rw [← neg_sub]
      exact Submodule.neg_mem _ (SModEq.sub_mem.mp (y.property (Nat.le_add_left n n)))
    have h3 : m - y n = (m - y (n + n)) + (y (n + n) - y n) := by abel
    rw [h3]
    exact Submodule.add_mem _ h1 h2
  exact ⟨LinearEquiv.ofBijective (fwdMap 𝒜 ℬ) ⟨hinj, hsurj⟩⟩
