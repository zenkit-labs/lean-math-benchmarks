import Mathlib

/--
Let $F$ be a field and let $f(x) \in F[x]$ be an irreducible polynomial with splitting field $E$ over $F$.
Choose $\alpha \in E$ with $f(\alpha) =0$. Furthermore, for some fixed integer $n \geq 1$,
let $g(x)$ be an irreducible polynomial in $F[x]$ with $g(\alpha^n)=0$. If $\deg(f) / \deg(g) = n$
and if the characteristic of $F$ does not divide $n$, prove that $E$ contains a primitive $n$th root of unity.-/
theorem primitiveRoots_not_empty (E F : Type) [Field E] [Field F] [Algebra F E]
    (f : Polynomial F) (h_f_irr : Irreducible f) (h_splitting_field : f.IsSplittingField F E)
    (a : E) (ha : f.aeval a = 0) (n : ℕ) (hn : n ≥ 1)
    (g : Polynomial F) (h_g_irr : Irreducible g) (h_ga : g.aeval (a ^ n) = 0)
    (h_deg : f.degree = g.degree * n) (h_char : (n : F) ≠ 0) : primitiveRoots n E ≠ ∅ := by
  classical
  rw [← Finset.nonempty_iff_ne_empty]
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨1, ?_⟩
    rw [mem_primitiveRoots zero_lt_one]
    exact IsPrimitiveRoot.one
  · have hn2 : 2 ≤ n := by omega
    haveI : NeZero n := ⟨by omega⟩
    have hf0 : f ≠ 0 := h_f_irr.ne_zero
    have hg0 : g ≠ 0 := h_g_irr.ne_zero
    -- Extract natDegree relation from h_deg
    have h_natDeg : f.natDegree = g.natDegree * n := by
      rw [Polynomial.degree_eq_natDegree hf0, Polynomial.degree_eq_natDegree hg0] at h_deg
      have hcast : ((g.natDegree : ℕ) : WithBot ℕ) * (n : WithBot ℕ) =
          ((g.natDegree * n : ℕ) : WithBot ℕ) := by
        exact_mod_cast rfl
      rw [hcast] at h_deg
      exact WithBot.coe_eq_coe.mp h_deg
    -- Helper: irreducible polynomial vanishing at 0 has natDegree = 1
    have natDeg_eq_one_of_zero : ∀ p : Polynomial F, Irreducible p → p.aeval (0 : E) = 0 →
        p.natDegree = 1 := by
      intro p hp hp0
      have hc0 : p.coeff 0 = 0 := by
        apply (algebraMap F E).injective
        rw [map_zero]
        simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hp0
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hX_nu : ¬ IsUnit (Polynomial.X : Polynomial F) := Polynomial.not_isUnit_X
      have hqu : IsUnit q := (hp.isUnit_or_isUnit hq).resolve_left hX_nu
      have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
      rw [hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hqu.ne_zero,
        Polynomial.natDegree_X, hqdeg]
    -- Show a ≠ 0
    have ha0 : a ≠ 0 := by
      intro ha_zero
      subst ha_zero
      have hfn : f.natDegree = 1 := natDeg_eq_one_of_zero f h_f_irr ha
      have hgn : g.natDegree = 1 := by
        apply natDeg_eq_one_of_zero g h_g_irr
        simpa [zero_pow (by omega : n ≠ 0)] using h_ga
      rw [hfn, hgn, one_mul] at h_natDeg
      omega
    -- Define P = g.comp (X ^ n)
    let P : Polynomial F := g.comp (Polynomial.X ^ n)
    have hP_aeval : P.aeval a = 0 := by
      simp [P, Polynomial.aeval_comp, h_ga]
    -- Show f ∣ P via EuclideanDomain.gcd
    have hfP : f ∣ P := by
      let d := EuclideanDomain.gcd f P
      have hd_aeval : d.aeval a = 0 := by
        dsimp only [d]
        rw [EuclideanDomain.gcd_eq_gcd_ab f P]
        simp [ha, hP_aeval]
      have hd_nu : ¬ IsUnit d := by
        intro hdu
        have huE : IsUnit (d.aeval a) := hdu.map (Polynomial.aeval a)
        rw [hd_aeval] at huE
        exact not_isUnit_zero huE
      obtain ⟨s, hs⟩ := EuclideanDomain.gcd_dvd_left f P
      have hsu : IsUnit s := (h_f_irr.isUnit_or_isUnit hs).resolve_left hd_nu
      obtain ⟨u, hu⟩ := hsu
      have hfd : f ∣ d := ⟨(u⁻¹ : (Polynomial F)ˣ), by
        rw [hs, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
      exact dvd_trans hfd (EuclideanDomain.gcd_dvd_right f P)
    -- Show P.natDegree = f.natDegree and P ≠ 0
    have hP_deg : P.natDegree = f.natDegree := by
      dsimp only [P]
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, h_natDeg]
    have hf_deg_pos : 0 < f.natDegree := by
      by_contra h0
      have hdeg0 : f.natDegree = 0 := by omega
      have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : f.coeff 0 ≠ 0 := by
        intro h; apply hf0; rw [hfC, h, map_zero]
      have hfu : IsUnit f := by
        rw [hfC]
        exact (IsUnit.mk0 _ hc0).map Polynomial.C
      exact h_f_irr.not_unit hfu
    have hP0 : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hP_deg
      omega
    -- Write P = f * C c
    obtain ⟨r, hr⟩ := hfP
    have hr0 : r ≠ 0 := by
      intro h; apply hP0; rw [hr, h, mul_zero]
    have hr_deg : r.natDegree = 0 := by
      have h1 : P.natDegree = f.natDegree + r.natDegree := by
        rw [hr, Polynomial.natDegree_mul hf0 hr0]
      omega
    have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
    -- Show P.map (algebraMap F E) splits in E
    have hf_splits : (f.map (algebraMap F E)).Splits (RingHom.id E) := by
      rw [Polynomial.splits_id_iff_splits]
      exact h_splitting_field.splits
    have hP_splits : (P.map (algebraMap F E)).Splits (RingHom.id E) := by
      rw [hr, hrC, Polynomial.map_mul, Polynomial.map_C]
      exact Polynomial.splits_mul _ hf_splits (Polynomial.splits_C _ _)
    have hP_map_ne : P.map (algebraMap F E) ≠ 0 :=
      Polynomial.map_ne_zero hP0
    -- Show X ^ n - C (a ^ n) ∣ P.map (algebraMap F E)
    have hdvd_an : Polynomial.X ^ n - Polynomial.C (a ^ n) ∣ P.map (algebraMap F E) := by
      have hroot : (g.map (algebraMap F E)).IsRoot (a ^ n) := by
        simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using h_ga
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      refine ⟨q.comp (Polynomial.X ^ n), ?_⟩
      have hmapP : P.map (algebraMap F E) = (g.map (algebraMap F E)).comp (Polynomial.X ^ n) := by
        simp [P, Polynomial.map_comp]
      rw [hmapP, hq, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    -- Hence X ^ n - C (a ^ n) splits in E
    have hsplit_an : (Polynomial.X ^ n - Polynomial.C (a ^ n)).Splits (RingHom.id E) :=
      Polynomial.splits_of_splits_of_dvd _ hP_map_ne hP_splits hdvd_an
    -- Compose with C a * X to show X ^ n - 1 splits in E
    have hsplit_comp : ((Polynomial.X ^ n - Polynomial.C (a ^ n)).comp
        (Polynomial.C a * Polynomial.X)).Splits (RingHom.id E) := by
      apply Polynomial.Splits.comp_of_degree_le_one
      · calc (Polynomial.C a * Polynomial.X).degree
            ≤ (Polynomial.C a).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)
          _ = 1 := zero_add 1
      · exact hsplit_an
    have hcomp_eq : (Polynomial.X ^ n - Polynomial.C (a ^ n)).comp (Polynomial.C a * Polynomial.X) =
        Polynomial.C (a ^ n) * (Polynomial.X ^ n - 1) := by
      rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
        mul_pow, ← Polynomial.C_pow, mul_sub, mul_one]
    have hsplit_1 : (Polynomial.X ^ n - 1 : Polynomial E).Splits (RingHom.id E) := by
      rw [hcomp_eq] at hsplit_comp
      have hcan0 : Polynomial.C (a ^ n) ≠ 0 := Polynomial.C_ne_zero.mpr (pow_ne_zero n ha0)
      have hxn1_ne : (Polynomial.X ^ n - 1 : Polynomial E) ≠ 0 := by
        intro h0
        have hdeg := Polynomial.natDegree_X_pow_sub_C (n := n) (r := (1 : E))
        rw [map_one, h0, Polynomial.natDegree_zero] at hdeg
        omega
      exact Polynomial.splits_of_splits_of_dvd _ (mul_ne_zero hcan0 hxn1_ne) hsplit_comp
        (dvd_mul_left _ _)
    -- Separability of X ^ n - 1 over E
    have hEn : (n : E) ≠ 0 := by
      intro h
      apply h_char
      apply (algebraMap F E).injective
      simpa using h
    have hsep : (Polynomial.X ^ n - 1 : Polynomial E).Separable := by
      have := Polynomial.separable_X_pow_sub_C (1 : E) hEn one_ne_zero
      simpa using this
    have hnodup : (Polynomial.X ^ n - 1 : Polynomial E).roots.Nodup :=
      Polynomial.nodup_roots hsep
    have hcard_roots : (Polynomial.X ^ n - 1 : Polynomial E).roots.card = n := by
      have h1 := (Polynomial.splits_iff_card_roots (p := (Polynomial.X ^ n - 1 : Polynomial E))).mp hsplit_1
      have h2 := Polynomial.natDegree_X_pow_sub_C (n := n) (r := (1 : E))
      rw [map_one] at h2
      omega
    -- Embed roots finset into rootsOfUnity n E to show card (rootsOfUnity n E) = n
    let S : Finset E := (Polynomial.X ^ n - 1 : Polynomial E).roots.toFinset
    have hS_card : S.card = n := by
      dsimp only [S]
      rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
    have hS_pow : ∀ x ∈ S, x ^ n = 1 := by
      intro x hx
      dsimp only [S] at hx
      rw [Multiset.mem_toFinset] at hx
      have hroot : (Polynomial.X ^ n - 1 : Polynomial E).IsRoot x :=
        Polynomial.isRoot_of_mem_roots hx
      simp [Polynomial.IsRoot, sub_eq_zero] at hroot
      exact hroot
    let emb : S → rootsOfUnity n E := fun x => rootsOfUnity.mkOfPowEq x.1 (hS_pow x.1 x.2)
    have hemb_inj : Function.Injective emb := by
      intro x y hxy
      apply Subtype.ext
      have hcoe := congrArg (fun z : rootsOfUnity n E => ((z : Eˣ) : E)) hxy
      simpa [emb] using hcoe
    have hemb_surj : Function.Surjective emb := by
      intro z
      have hpow : ((z : Eˣ) : E) ^ n = 1 := (mem_rootsOfUnity' n (z : Eˣ)).mp z.2
      have hxn1_ne : (Polynomial.X ^ n - 1 : Polynomial E) ≠ 0 := by
        intro h0
        have hdeg := Polynomial.natDegree_X_pow_sub_C (n := n) (r := (1 : E))
        rw [map_one, h0, Polynomial.natDegree_zero] at hdeg
        omega
      have hmemS : ((z : Eˣ) : E) ∈ S := by
        dsimp only [S]
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hxn1_ne]
        simp [Polynomial.IsRoot, hpow]
      refine ⟨⟨((z : Eˣ) : E), hmemS⟩, ?_⟩
      apply Subtype.ext
      apply Units.ext
      simp [emb]
    haveI : Finite (rootsOfUnity n E) := Finite.of_surjective emb hemb_surj
    have hcard_rou : Nat.card (rootsOfUnity n E) = n := by
      rw [← Nat.card_congr (Equiv.ofBijective emb ⟨hemb_inj, hemb_surj⟩),
        Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]
    -- rootsOfUnity n E is cyclic as a finite subgroup of Eˣ
    let incl : rootsOfUnity n E →* E := (Units.coeHom E).comp (rootsOfUnity n E).subtype
    have hincl_inj : Function.Injective incl :=
      Units.ext.comp Subtype.val_injective
    haveI : IsCyclic (rootsOfUnity n E) := isCyclic_of_subgroup_isDomain incl hincl_inj
    obtain ⟨g_u, hg_u⟩ := IsCyclic.exists_generator (α := rootsOfUnity n E)
    have hord_gu : orderOf g_u = n := by
      have h1 := orderOf_eq_card_of_forall_mem_zpowers hg_u
      rw [hcard_rou] at h1
      exact h1
    let ζ : E := incl g_u
    have hζ : IsPrimitiveRoot ζ n := by
      rw [IsPrimitiveRoot.iff_def]
      constructor
      · exact (mem_rootsOfUnity' n (g_u : Eˣ)).mp g_u.2
      · intro l hl
        have hgl : g_u ^ l = 1 := by
          apply hincl_inj
          rw [map_pow, map_one]
          exact hl
        rw [← hord_gu]
        exact orderOf_dvd_of_pow_eq_one hgl
    exact ⟨ζ, (mem_primitiveRoots (by omega)).mpr hζ⟩
