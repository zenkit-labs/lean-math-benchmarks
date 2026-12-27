import Mathlib

open IntermediateField

private lemma ringHom_map_sum {R S ι : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (s : Finset ι) (g : ι → R) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [f.map_zero]
  | insert ha ih => rw [Finset.sum_insert ha, f.map_add, ih, Finset.sum_insert ha]

private lemma prim_one_sep {F E : Type*} [Field F] [Infinite F] [Field E] [Algebra F E]
    (α β : E) (hα : IsIntegral F α) (hβ : IsIntegral F β) (hβ_sep : IsSeparable F β) :
    ∃ γ : E, F⟮α, β⟯ = F⟮γ⟯ := by
  classical
  let f := minpoly F α
  let g := minpoly F β
  let ιFE := algebraMap F E
  let ιEE' := algebraMap E (Polynomial.SplittingField (g.map ιFE))
  obtain ⟨c, hc⟩ := Field.primitive_element_inf_aux_exists_c (ιEE'.comp ιFE) (ιEE' α) (ιEE' β) f g
  let γ := α + c • β
  suffices β_in_Fγ : β ∈ F⟮γ⟯ by
    refine ⟨γ, le_antisymm ?_ ?_⟩
    · rw [adjoin_le_iff]
      have α_in_Fγ : α ∈ F⟮γ⟯ := by
        rw [← add_sub_cancel_right α (c • β)]
        exact F⟮γ⟯.sub_mem (mem_adjoin_simple_self F γ) (F⟮γ⟯.toSubalgebra.smul_mem β_in_Fγ c)
      rintro x (rfl | rfl) <;> assumption
    · rw [adjoin_simple_le_iff]
      have α_in_Fαβ : α ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert α {β})
      have β_in_Fαβ : β ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert_of_mem α rfl)
      exact F⟮α, β⟯.add_mem α_in_Fαβ (F⟮α, β⟯.smul_mem β_in_Fαβ)
  let p_poly := EuclideanDomain.gcd ((f.map (algebraMap F F⟮γ⟯)).comp
    (Polynomial.C (AdjoinSimple.gen F γ) - (Polynomial.C (algebraMap F F⟮γ⟯ c)) * Polynomial.X))
    (g.map (algebraMap F F⟮γ⟯))
  let h := EuclideanDomain.gcd ((f.map ιFE).comp (Polynomial.C γ - Polynomial.C (ιFE c) * Polynomial.X))
    (g.map ιFE)
  have map_g_ne_zero : g.map ιFE ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hβ)
  have h_ne_zero : h ≠ 0 :=
    mt EuclideanDomain.gcd_eq_zero_iff.mp (not_and.mpr fun _ => map_g_ne_zero)
  suffices p_linear : p_poly.map (algebraMap F⟮γ⟯ E) = Polynomial.C h.leadingCoeff * (Polynomial.X - Polynomial.C β) by
    have finale : β = algebraMap F⟮γ⟯ E (-p_poly.coeff 0 / p_poly.coeff 1) := by
      rw [map_div₀, RingHom.map_neg, ← Polynomial.coeff_map, ← Polynomial.coeff_map, p_linear]
      simp [mul_sub, Polynomial.coeff_C,
        mul_div_cancel_left₀ β (mt Polynomial.leadingCoeff_eq_zero.mp h_ne_zero), -map_add]
    rw [finale]
    exact Subtype.mem (-p_poly.coeff 0 / p_poly.coeff 1)
  have h_sep : h.Separable := Polynomial.separable_gcd_right _ hβ_sep.map
  have h_root : h.eval β = 0 := by
    apply Polynomial.eval_gcd_eq_zero
    · rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_map, ← Polynomial.aeval_def,
        ← Algebra.smul_def, add_sub_cancel_right, minpoly.aeval]
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have h_splits : Polynomial.Splits ιEE' h :=
    Polynomial.splits_of_splits_gcd_right ιEE' map_g_ne_zero (Polynomial.SplittingField.splits _)
  have h_roots : ∀ x ∈ (h.map ιEE').roots, x = ιEE' β := by
    intro x hx
    rw [Polynomial.mem_roots_map h_ne_zero] at hx
    specialize hc (ιEE' γ - ιEE' (ιFE c) * x) (by
      have f_root := Polynomial.root_left_of_root_gcd hx
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_map] at f_root
      exact (Polynomial.mem_roots_map (minpoly.ne_zero hα)).mpr f_root)
    specialize hc x (by
      rw [Polynomial.mem_roots_map (minpoly.ne_zero hβ), ← Polynomial.eval₂_map]
      exact Polynomial.root_right_of_root_gcd hx)
    by_contra a
    apply hc
    apply (div_eq_iff (sub_ne_zero.mpr a)).mpr
    simp only [γ, Algebra.smul_def, RingHom.map_add, RingHom.map_mul, RingHom.comp_apply]
    ring
  rw [← Polynomial.eq_X_sub_C_of_separable_of_root_eq h_sep h_root h_splits h_roots]
  trans EuclideanDomain.gcd (?_ : Polynomial E) (?_ : Polynomial E)
  · dsimp only [p_poly]
    convert (Polynomial.gcd_map (algebraMap F⟮γ⟯ E)).symm
  · simp only [Polynomial.map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      AdjoinSimple.algebraMap_gen]
    rfl

private lemma ratFunc_iterFrob_span {k : Type*} [Field k] [PerfectField k]
    {p : ℕ} [Fact p.Prime] [CharP k p] (n : ℕ) (z : RatFunc k) :
    ∃ c : Fin (p ^ n) → RatFunc k,
      z = ∑ i : Fin (p ^ n), (c i) ^ (p ^ n) * (RatFunc.X : RatFunc k) ^ (i : ℕ) := by
  classical
  have hp : p.Prime := Fact.out
  have hq_pos : 0 < p ^ n := pow_pos hp.pos n
  have hq_ne : p ^ n ≠ 0 := hq_pos.ne'
  haveI : ExpChar k p := ExpChar.prime hp
  haveI : PerfectRing k p := PerfectField.toPerfectRing p
  haveI : CharP (RatFunc k) p :=
    charP_of_injective_algebraMap (algebraMap k (RatFunc k)).injective p
  haveI : ExpChar (RatFunc k) p := ExpChar.prime hp
  have hpoly : ∀ P : Polynomial k, ∃ c : Fin (p ^ n) → RatFunc k,
      algebraMap (Polynomial k) (RatFunc k) P =
        ∑ i : Fin (p ^ n), (c i) ^ (p ^ n) * (RatFunc.X : RatFunc k) ^ (i : ℕ) := by
    intro P
    induction P using Polynomial.induction_on' with
    | h_add P₁ P₂ h₁ h₂ =>
      obtain ⟨c₁, hc₁⟩ := h₁
      obtain ⟨c₂, hc₂⟩ := h₂
      refine ⟨fun i => c₁ i + c₂ i, ?_⟩
      rw [(algebraMap (Polynomial k) (RatFunc k)).map_add, hc₁, hc₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hadd : (c₁ i + c₂ i) ^ (p ^ n) = (c₁ i) ^ (p ^ n) + (c₂ i) ^ (p ^ n) :=
        (iterateFrobenius (RatFunc k) p n).map_add (c₁ i) (c₂ i)
      rw [hadd, add_mul]
    | h_monomial m a =>
      obtain ⟨d, hd⟩ := (bijective_iterateFrobenius k p n).2 a
      let r : Fin (p ^ n) := ⟨m % (p ^ n), Nat.mod_lt m hq_pos⟩
      let q_el : RatFunc k :=
        algebraMap (Polynomial k) (RatFunc k) (Polynomial.C d) * RatFunc.X ^ (m / (p ^ n))
      refine ⟨fun i => if i = r then q_el else 0, ?_⟩
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, (algebraMap (Polynomial k) (RatFunc k)).map_mul,
          (algebraMap (Polynomial k) (RatFunc k)).map_pow, RatFunc.algebraMap_X]
        have hdm : Polynomial.C a = Polynomial.C d ^ (p ^ n) := by
          rw [← Polynomial.C.map_pow]
          congr 1
          exact hd.symm
        rw [hdm, (algebraMap (Polynomial k) (RatFunc k)).map_pow]
        dsimp only [q_el, r]
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, mul_comm (m / (p ^ n)) (p ^ n),
          Nat.div_add_mod]
      · intro i _ hir
        simp only [hir, ↓reduceIte, zero_pow hq_ne, zero_mul]
      · intro hr
        exact absurd (Finset.mem_univ r) hr
  induction z using RatFunc.induction_on' with
  | _ P Q hQ =>
    rw [RatFunc.mk_eq_div]
    obtain ⟨c, hc⟩ := hpoly (P * Q ^ (p ^ n - 1))
    let Q' : RatFunc k := algebraMap (Polynomial k) (RatFunc k) Q
    have hQ' : Q' ≠ 0 := fun h0 => by
      dsimp only [Q'] at h0
      exact hQ (RatFunc.algebraMap_injective k (by rw [h0, RingHom.map_zero]))
    refine ⟨fun i => Q'⁻¹ * c i, ?_⟩
    have hsum : ∑ i : Fin (p ^ n), (Q'⁻¹ * c i) ^ (p ^ n) * (RatFunc.X : RatFunc k) ^ (i : ℕ) =
        (Q'⁻¹) ^ (p ^ n) * algebraMap (Polynomial k) (RatFunc k) (P * Q ^ (p ^ n - 1)) := by
      rw [hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, mul_assoc]
    rw [hsum, (algebraMap (Polynomial k) (RatFunc k)).map_mul,
      (algebraMap (Polynomial k) (RatFunc k)).map_pow]
    have hq1 : p ^ n - 1 + 1 = p ^ n := Nat.sub_add_cancel hq_pos
    have hQp : Q' ^ (p ^ n) = Q' ^ (p ^ n - 1) * Q' := by
      conv_lhs => rw [← hq1, pow_succ]
    have hQp1 : Q' ^ (p ^ n - 1) ≠ 0 := pow_ne_zero (p ^ n - 1) hQ'
    change algebraMap (Polynomial k) (RatFunc k) P / Q' =
      (Q'⁻¹) ^ (p ^ n) * (algebraMap (Polynomial k) (RatFunc k) P * Q' ^ (p ^ n - 1))
    rw [div_eq_mul_inv, inv_pow, hQp, mul_inv]
    field_simp [hQ', hQp1]
    ring

private lemma finrank_le_of_pow_mem_separable
    {F E : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    [Field E] [Algebra F E] [FiniteDimensional F E]
    (t : F) (n : ℕ)
    (hspan : ∀ z : F, ∃ c : Fin (p ^ n) → F, z = ∑ i : Fin (p ^ n), (c i) ^ (p ^ n) * t ^ (i : ℕ))
    (S : IntermediateField F E)
    (hn : ∀ x : E, x ^ (p ^ n) ∈ S) :
    Module.finrank S E ≤ p ^ n := by
  classical
  have hp : p.Prime := Fact.out
  haveI : ExpChar F p := ExpChar.prime hp
  haveI : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  haveI : ExpChar E p := ExpChar.prime hp
  haveI : FiniteDimensional S E := Module.Finite.of_restrictScalars_finite F S E
  let bS := Module.finBasis F S
  let bE := Module.finBasis S E
  set d := Module.finrank F S
  set r := Module.finrank S E
  have hd_pos : 0 < d := Module.finrank_pos
  have hS_span : ∀ s : S, ∃ c : Fin (p ^ n) × Fin d → F,
      (s : E) = ∑ u : Fin (p ^ n) × Fin d,
        algebraMap F E ((c u) ^ (p ^ n) * t ^ (u.1 : ℕ)) * (bS u.2 : E) := by
    intro s
    have hs_f : ∀ j : Fin d, ∃ c : Fin (p ^ n) → F,
        bS.repr s j = ∑ i : Fin (p ^ n), (c i) ^ (p ^ n) * t ^ (i : ℕ) :=
      fun j => hspan (bS.repr s j)
    choose cf hcf using hs_f
    refine ⟨fun u => cf u.2 u.1, ?_⟩
    have hs_eq : (s : E) = ∑ j : Fin d, algebraMap F E (bS.repr s j) * (bS j : E) := by
      have h1 : s = ∑ j : Fin d, bS.repr s j • bS j := (bS.sum_repr s).symm
      change (algebraMap S E) s = _
      conv_lhs => rw [h1]
      rw [ringHom_map_sum (algebraMap S E)]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (bS.repr s j • bS j : S).1 = algebraMap F E (bS.repr s j) * (bS j : E)
      rw [Algebra.smul_def]
      rfl
    rw [hs_eq, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcf j, ringHom_map_sum (algebraMap F E), Finset.sum_mul]
  have hbasis_pow : ∀ jk : Fin d × Fin r, ∃ c : Fin (p ^ n) × Fin d → F,
      ((bS jk.1 : E) * bE jk.2) ^ (p ^ n) = ∑ u : Fin (p ^ n) × Fin d,
        algebraMap F E ((c u) ^ (p ^ n) * t ^ (u.1 : ℕ)) * (bS u.2 : E) :=
    fun jk => hS_span ⟨((bS jk.1 : E) * bE jk.2) ^ (p ^ n), hn _⟩
  choose M hM using hbasis_pow
  let T : (Fin d × Fin r → F) →ₗ[F] (Fin (p ^ n) × Fin d → F) :=
    { toFun := fun v u => ∑ jk : Fin d × Fin r, M jk u * v jk
      map_add' := fun v w => by
        ext u
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        ext u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun jk _ => by ring }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hpow_zero : (∑ jk : Fin d × Fin r, algebraMap F E (v jk) * ((bS jk.1 : E) * bE jk.2)) ^ (p ^ n) = 0 := by
      have h1 : (∑ jk : Fin d × Fin r, algebraMap F E (v jk) * ((bS jk.1 : E) * bE jk.2)) ^ (p ^ n) =
          ∑ jk : Fin d × Fin r, (algebraMap F E (v jk)) ^ (p ^ n) * ((bS jk.1 : E) * bE jk.2) ^ (p ^ n) := by
        change iterateFrobenius E p n _ = _
        rw [ringHom_map_sum (iterateFrobenius E p n)]
        refine Finset.sum_congr rfl fun jk _ => by rw [(iterateFrobenius E p n).map_mul]; rfl
      rw [h1]
      have h2 : ∑ jk : Fin d × Fin r, (algebraMap F E (v jk)) ^ (p ^ n) * ((bS jk.1 : E) * bE jk.2) ^ (p ^ n) =
          ∑ u : Fin (p ^ n) × Fin d,
            algebraMap F E ((∑ jk : Fin d × Fin r, M jk u * v jk) ^ (p ^ n) * t ^ (u.1 : ℕ)) *
              (bS u.2 : E) := by
        calc ∑ jk : Fin d × Fin r, (algebraMap F E (v jk)) ^ (p ^ n) * ((bS jk.1 : E) * bE jk.2) ^ (p ^ n)
            = ∑ jk : Fin d × Fin r, ∑ u : Fin (p ^ n) × Fin d,
                algebraMap F E ((M jk u * v jk) ^ (p ^ n) * t ^ (u.1 : ℕ)) * (bS u.2 : E) := by
              refine Finset.sum_congr rfl fun jk _ => ?_
              rw [hM jk, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← (algebraMap F E).map_pow, ← mul_assoc, ← (algebraMap F E).map_mul]
              congr 2
              rw [mul_pow]
              ring
          _ = ∑ u : Fin (p ^ n) × Fin d, ∑ jk : Fin d × Fin r,
                algebraMap F E ((M jk u * v jk) ^ (p ^ n) * t ^ (u.1 : ℕ)) * (bS u.2 : E) :=
              Finset.sum_comm
          _ = ∑ u : Fin (p ^ n) × Fin d,
                algebraMap F E ((∑ jk : Fin d × Fin r, M jk u * v jk) ^ (p ^ n) * t ^ (u.1 : ℕ)) *
                  (bS u.2 : E) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_mul, ← ringHom_map_sum (algebraMap F E), ← Finset.sum_mul]
              congr 3
              exact (ringHom_map_sum (iterateFrobenius F p n) Finset.univ (fun jk => M jk u * v jk)).symm
      rw [h2]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hTu : ∑ jk : Fin d × Fin r, M jk u * v jk = 0 := congr_fun hv u
      rw [hTu, zero_pow (pow_pos hp.pos n).ne', zero_mul, (algebraMap F E).map_zero, zero_mul]
    have hsum_zero : ∑ jk : Fin d × Fin r, algebraMap F E (v jk) * ((bS jk.1 : E) * bE jk.2) = 0 :=
      pow_eq_zero hpow_zero
    have hsum_S : ∑ k : Fin r, (∑ j : Fin d, v (j, k) • bS j) • bE k = 0 := by
      rw [Fintype.sum_prod_type_right] at hsum_zero
      rw [← hsum_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, ringHom_map_sum (algebraMap S E), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (v (j, k) • bS j : S).1 * bE k = algebraMap F E (v (j, k)) * ((bS j : E) * bE k)
      rw [Algebra.smul_def, MulMemClass.coe_mul, mul_assoc]
      rfl
    ext ⟨j, k⟩
    have hk : ∑ j' : Fin d, v (j', k) • bS j' = 0 :=
      Fintype.linearIndependent_iff.mp bE.linearIndependent _ hsum_S k
    exact Fintype.linearIndependent_iff.mp bS.linearIndependent _ hk j
  have hle := LinearMap.finrank_le_finrank_of_injective hT_inj
  simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hle
  have hle' : d * r ≤ d * p ^ n := by
    rw [mul_comm d (p ^ n)]
    exact hle
  exact Nat.le_of_mul_le_mul_left hle' hd_pos

private lemma exists_adjoin_eq_top_of_sep_purelyInsep
    {F E : Type*} [Field F] [Infinite F] {p : ℕ} [Fact p.Prime] [CharP F p]
    [Field E] [Algebra F E] [FiniteDimensional F E]
    (t : F)
    (hspan : ∀ (n : ℕ) (z : F), ∃ c : Fin (p ^ n) → F,
      z = ∑ i : Fin (p ^ n), (c i) ^ (p ^ n) * t ^ (i : ℕ))
    (S : IntermediateField F E)
    [Algebra.IsSeparable F S] [IsPurelyInseparable S E] :
    ∃ α : E, F⟮α⟯ = ⊤ := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  haveI : ExpChar F p := ExpChar.prime hp
  haveI : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  haveI : ExpChar E p := ExpChar.prime hp
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap F S).injective p
  haveI : ExpChar S p := ExpChar.prime hp
  haveI : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  haveI : FiniteDimensional S E := Module.Finite.of_restrictScalars_finite F S E
  have hex : ∃ m : ℕ, ∀ x : E, x ^ (p ^ m) ∈ S := by
    let b := Module.finBasis S E
    have hb_ex : ∀ i : Fin (Module.finrank S E), ∃ m : ℕ, (b i) ^ (p ^ m) ∈ S := by
      intro i
      obtain ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem S p (b i)
      exact ⟨m, hy ▸ y.2⟩
    choose f hf using hb_ex
    let M : ℕ := Finset.univ.sup f
    refine ⟨M, fun x => ?_⟩
    have hx : x = ∑ i, (b.repr x i : E) * b i := by
      conv_lhs => rw [← b.sum_repr x]
      rfl
    rw [hx]
    have hsum : (∑ i, (b.repr x i : E) * b i) ^ (p ^ M) =
        ∑ i, ((b.repr x i : E) * b i) ^ (p ^ M) :=
      ringHom_map_sum (iterateFrobenius E p M) Finset.univ (fun i => (b.repr x i : E) * b i)
    rw [hsum]
    refine S.toSubfield.sum_mem fun i _ => ?_
    rw [mul_pow]
    refine S.mul_mem (pow_mem (b.repr x i).2 (p ^ M)) ?_
    have hle : f i ≤ M := Finset.le_sup (f := f) (Finset.mem_univ i)
    have hpow : p ^ M = p ^ (f i) * p ^ (M - f i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow, pow_mul]
    exact pow_mem (hf i) _
  let n : ℕ := Nat.find hex
  have hn : ∀ x : E, x ^ (p ^ n) ∈ S := Nat.find_spec hex
  cases hnc : n with
  | zero =>
    have hStop : S = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx := hn x
      rw [hnc, pow_zero, pow_one] at hx
      exact hx
    obtain ⟨β, hβ_top⟩ := Field.exists_primitive_element F S
    refine ⟨(β : E), eq_top_iff.mpr fun x _ => ?_⟩
    have hxS : x ∈ S := hStop.symm ▸ trivial
    have hx_mem : (⟨x, hxS⟩ : S) ∈ F⟮β⟯ := hβ_top.symm ▸ trivial
    have hmap_le : F⟮β⟯.map S.val ≤ F⟮(β : E)⟯ := by
      rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_simple_le_iff]
      exact mem_adjoin_simple_self F (β : E)
    exact hmap_le ⟨⟨x, hxS⟩, hx_mem, rfl⟩
  | succ r =>
    have hnot : ¬ ∀ x : E, x ^ (p ^ r) ∈ S := Nat.find_min hex (by omega)
    push_neg at hnot
    obtain ⟨α, hα_not⟩ := hnot
    have hfin_SE_le : Module.finrank S E ≤ p ^ n :=
      finrank_le_of_pow_mem_separable t n (hspan n) S hn
    obtain ⟨k_exp, y, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C S p α
    have hk_ge : n ≤ k_exp := by
      by_contra hlt
      have hle : k_exp ≤ r := by omega
      have hαk : α ^ (p ^ k_exp) = (y : E) := by
        have h0 := minpoly.aeval S α
        rw [hmin, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
        exact h0
      have hpow : p ^ r = p ^ k_exp * p ^ (r - k_exp) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      apply hα_not
      rw [hpow, pow_mul, hαk]
      exact pow_mem y.2 _
    have hα_int_S : IsIntegral S α := IsPurelyInseparable.isIntegral' S α
    have hfin_Sα : Module.finrank S ↥S⟮α⟯ = p ^ k_exp := by
      rw [IntermediateField.adjoin.finrank hα_int_S, hmin, Polynomial.natDegree_X_pow_sub_C]
    have hSα_top : S⟮α⟯ = ⊤ := by
      have hle1 : p ^ n ≤ p ^ k_exp := Nat.pow_le_pow_right hp_pos hk_ge
      have hle2 : Module.finrank S ↥S⟮α⟯ ≤ Module.finrank S E :=
        Submodule.finrank_le S⟮α⟯.toSubalgebra.toSubmodule
      have heq : Module.finrank S ↥S⟮α⟯ = Module.finrank S E := by omega
      have hsub : S⟮α⟯.toSubalgebra.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq heq
      rw [eq_top_iff]
      intro x _
      have : x ∈ (⊤ : Submodule S E) := trivial
      rw [← hsub] at this
      exact this
    obtain ⟨β, hβ_top⟩ := Field.exists_primitive_element F S
    have hβ_sep : IsSeparable F (β : E) := by
      have h1 := Algebra.IsSeparable.isSeparable F β
      rw [IsSeparable, minpoly_eq] at h1
      exact h1
    have hα_int_F : IsIntegral F α := Algebra.IsIntegral.isIntegral α
    have hβ_int_F : IsIntegral F (β : E) := Algebra.IsIntegral.isIntegral (β : E)
    obtain ⟨γ, hγ⟩ := prim_one_sep α (β : E) hα_int_F hβ_int_F hβ_sep
    refine ⟨γ, ?_⟩
    rw [← hγ, eq_top_iff]
    intro x _
    have hS_le : S ≤ F⟮α, (β : E)⟯ := by
      intro s hs
      have hs_mem : (⟨s, hs⟩ : S) ∈ F⟮β⟯ := by
        rw [hβ_top]
        trivial
      have hmap_le : F⟮β⟯.map S.val ≤ F⟮α, (β : E)⟯ := by
        rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_simple_le_iff]
        change (β : E) ∈ F⟮α, (β : E)⟯
        exact subset_adjoin F {α, (β : E)} (Set.mem_insert_of_mem α rfl)
      exact hmap_le ⟨⟨s, hs⟩, hs_mem, rfl⟩
    have hx_mem : x ∈ S⟮α⟯ := by
      rw [hSα_top]
      trivial
    let M : IntermediateField S E :=
      { carrier := (F⟮α, (β : E)⟯ : Set E)
        mul_mem' := F⟮α, (β : E)⟯.mul_mem'
        add_mem' := F⟮α, (β : E)⟯.add_mem'
        algebraMap_mem' := fun s => hS_le s.2
        inv_mem' := F⟮α, (β : E)⟯.inv_mem' }
    have hSα_le : S⟮α⟯ ≤ M := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact subset_adjoin F {α, (β : E)} (Set.mem_insert α {(β : E)})
    exact hSα_le hx_mem

/-- Let $k$ be a perfect field of characteristic $p > 0$.
Let $F = k(t)$ be the field of rational functions in one variable over $k$.
Show that every finite extension $E$ of $F$ can be generated by one element, that is,
there exists $\alpha \in E$ such that $E = F(\alpha)$. -/
theorem exists_ratFunc_adjoin_eq_top {k : Type} [Field k] [PerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {E : Type} [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E] :
    ∃ α : E, (RatFunc k)⟮α⟯ = ⊤ := by
  haveI : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap k (RatFunc k)).injective p
  haveI : Infinite (RatFunc k) := by
    have hinj : Function.Injective (fun n : ℕ => algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ n)) := by
      intro m n h
      have h' : (Polynomial.X : Polynomial k) ^ m = Polynomial.X ^ n :=
        RatFunc.algebraMap_injective k h
      have hdeg := congr_arg Polynomial.natDegree h'
      simpa only [Polynomial.natDegree_X_pow] using hdeg
    exact Infinite.of_injective _ hinj
  haveI : Algebra.IsAlgebraic (RatFunc k) E := Algebra.IsAlgebraic.of_finite (RatFunc k) E
  exact exists_adjoin_eq_top_of_sep_purelyInsep (p := p) RatFunc.X
    (ratFunc_iterFrob_span (k := k) (p := p)) (separableClosure (RatFunc k) E)
