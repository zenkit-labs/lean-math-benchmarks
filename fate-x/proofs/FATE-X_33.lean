import Mathlib

private lemma isNoetherian_of_semilinear_surj {R S M N : Type*}
    [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module S N] [IsNoetherian R M]
    (f : R →+* S)
    (φ : M →+ N) (hφ : Function.Surjective φ)
    (hsmul : ∀ (r : R) (m : M), φ (r • m) = f r • φ m) :
    IsNoetherian S N := by
  refine ⟨fun L => ?_⟩
  let L0 : Submodule R M :=
    { carrier := φ ⁻¹' (L : Set N)
      add_mem' := fun {a b} ha hb => by
        change φ (a + b) ∈ L; rw [map_add]; exact L.add_mem ha hb
      zero_mem' := by change φ 0 ∈ L; rw [map_zero]; exact L.zero_mem
      smul_mem' := fun r {x} hx => by
        change φ (r • x) ∈ L; rw [hsmul]; exact L.smul_mem (f r) hx }
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian L0
  classical
  refine ⟨T.image φ, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxL0 : x ∈ L0 := by rw [← hT]; exact Submodule.subset_span hx
    exact hxL0
  · intro y hy
    obtain ⟨x, rfl⟩ := hφ y
    have hxL0 : x ∈ Submodule.span R (T : Set M) := by rw [hT]; exact hy
    clear hy
    induction hxL0 using Submodule.span_induction with
    | mem t ht => exact Submodule.subset_span (Finset.mem_image_of_mem φ ht)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul r u _ hu => rw [hsmul]; exact Submodule.smul_mem _ (f r) hu

private lemma isNoetherian_restrict_of_surj {R S M : Type*}
    [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] [Module S M]
    [IsNoetherian S M]
    (f : R →+* S) (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (m : M), r • m = f r • m) :
    IsNoetherian R M := by
  refine ⟨fun L => ?_⟩
  let L' : Submodule S M :=
    { carrier := (L : Set M)
      add_mem' := fun ha hb => L.add_mem ha hb
      zero_mem' := L.zero_mem
      smul_mem' := fun s {x} hx => by
        obtain ⟨r, rfl⟩ := hf s
        change f r • x ∈ L
        rw [← hsmul]
        exact L.smul_mem r hx }
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian L'
  refine ⟨T, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    have : x ∈ L' := by rw [← hT]; exact Submodule.subset_span hx
    exact this
  · intro x hx
    have hx' : x ∈ Submodule.span S (T : Set M) := by rw [hT]; exact hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem t ht => exact Submodule.subset_span ht
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul s u _ hu =>
      obtain ⟨r, rfl⟩ := hf s
      rw [← hsmul]
      exact Submodule.smul_mem _ r hu

private lemma isNoetherian_of_zero_divisor {B' : Type*} [CommRing B']
    (A' : Subring B')
    (hproper : ∀ J : Ideal B', J ≠ ⊥ → IsNoetherian A' (B' ⧸ J))
    (x y : B') (hxy : x * y = 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    IsNoetherian A' B' := by
  let J : Ideal B' :=
    { carrier := {b : B' | x * b = 0}
      add_mem' := fun {a b} ha hb => by
        change x * (a + b) = 0; rw [mul_add, ha, hb, add_zero]
      zero_mem' := by change x * 0 = 0; simp
      smul_mem' := fun r {b} hb => by
        change x * (r * b) = 0; rw [mul_left_comm, hb, mul_zero] }
  have hJ : J ≠ ⊥ := by
    intro hbot
    have : y ∈ (⊥ : Ideal B') := by rw [← hbot]; exact hxy
    exact hy0 (Ideal.mem_bot.mp this)
  haveI : IsNoetherian A' (B' ⧸ J) := hproper J hJ
  let I : Ideal B' := Ideal.span {x}
  have hI : I ≠ ⊥ := by
    intro hbot
    have : x ∈ (⊥ : Ideal B') := by rw [← hbot]; exact Ideal.subset_span (Set.mem_singleton x)
    exact hx0 (Ideal.mem_bot.mp this)
  haveI : IsNoetherian A' (B' ⧸ I) := hproper I hI
  let S : Submodule A' B' := I.restrictScalars A'
  let f_add : B' →+ S :=
    { toFun := fun b => ⟨x * b, Ideal.mul_mem_right b I (Ideal.subset_span (Set.mem_singleton x))⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [mul_add] }
  let g_add : B' ⧸ J →+ S :=
    QuotientAddGroup.lift J.toAddSubgroup f_add fun b hb => by ext; exact hb
  let g : (B' ⧸ J) →ₗ[A'] S :=
    { toAddHom := g_add.toAddHom
      map_smul' := fun a q => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
        ext
        change x * ((a : B') * b) = (a : B') * (x * b)
        ring }
  have hg_surj : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨z, hz⟩
    change z ∈ I at hz
    rw [Ideal.mem_span_singleton] at hz
    rcases hz with ⟨b, rfl⟩
    exact ⟨Ideal.Quotient.mk J b, Subtype.ext rfl⟩
  haveI : IsNoetherian A' S := isNoetherian_of_surjective _ g hg_surj
  let h_add : B' ⧸ I →+ B' ⧸ S :=
    QuotientAddGroup.lift I.toAddSubgroup S.mkQ.toAddMonoidHom fun b hb =>
      (Submodule.Quotient.mk_eq_zero S).mpr hb
  let hlin : (B' ⧸ I) →ₗ[A'] (B' ⧸ S) :=
    { toAddHom := h_add.toAddHom
      map_smul' := fun a q => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
        rfl }
  have hh_surj : LinearMap.range hlin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro q
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective S q
    exact ⟨Ideal.Quotient.mk I b, rfl⟩
  haveI : IsNoetherian A' (B' ⧸ S) := isNoetherian_of_surjective _ hlin hh_surj
  exact (isNoetherian_iff_submodule_quotient S).mpr ⟨inferInstance, inferInstance⟩

private lemma exists_coord_and_conductor {B' : Type*} [CommRing B'] [IsDomain B']
    (A' : Subring B') [Module.Finite A' B'] :
    ∃ (F : Submodule A' B') (π : F →ₗ[A'] A') (s : A'),
      Function.Surjective π ∧ s ≠ 0 ∧ ∀ b : B', s • b ∈ F := by
  haveI : IsDomain A' := Function.Injective.isDomain A'.subtype Subtype.val_injective
  classical
  obtain ⟨G0, hG0⟩ := Module.Finite.fg_top (R := A') (M := B')
  let G : Finset B' := insert 1 G0
  have hG_span : Submodule.span A' (G : Set B') = ⊤ := by
    rw [eq_top_iff, ← hG0]
    exact Submodule.span_mono (fun x hx => Finset.mem_insert_of_mem hx)
  let ℋ : Finset (Finset B') :=
    G.powerset.filter (fun T => LinearIndependent A' (fun t : T => (t : B')))
  have h1_mem : ({1} : Finset B') ∈ ℋ := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self 1 G0), ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : c ⟨1, Finset.mem_singleton_self 1⟩ • (1 : B') = 0 := by simpa using hc
    have h2 : (c ⟨1, Finset.mem_singleton_self 1⟩ : B') = 0 := by
      rw [Algebra.smul_def, mul_one] at h1; exact h1
    have h3 : c ⟨1, Finset.mem_singleton_self 1⟩ = 0 := Subtype.ext h2
    have hi : i = ⟨1, Finset.mem_singleton_self 1⟩ := by
      ext; exact Finset.mem_singleton.mp i.2
    rw [hi, h3]
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image ℋ Finset.card ⟨{1}, h1_mem⟩
  have hT_sub : T ⊆ G := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
  have hT_ind : LinearIndependent A' (fun t : T => (t : B')) :=
    (Finset.mem_filter.mp hT_mem).2
  have hT_nonempty : T.Nonempty := by
    have hcard : 1 ≤ T.card := by simpa using hT_max {1} h1_mem
    exact Finset.card_pos.mp (by omega)
  obtain ⟨t0, ht0⟩ := hT_nonempty
  let F : Submodule A' B' := Submodule.span A' (Set.range (fun t : T => (t : B')))
  let bT : Basis T A' F := Basis.span hT_ind
  let π : F →ₗ[A'] A' := bT.coord ⟨t0, ht0⟩
  have hπ_surj : Function.Surjective π := by
    intro a
    refine ⟨a • bT ⟨t0, ht0⟩, ?_⟩
    rw [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have hmul_mem : ∀ g ∈ G, ∃ s : A', s ≠ 0 ∧ s • g ∈ F := by
    intro g hg
    by_cases hgT : g ∈ T
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul]
      exact Submodule.subset_span ⟨⟨g, hgT⟩, rfl⟩
    · have hins_sub : insert g T ⊆ G := Finset.insert_subset_iff.mpr ⟨hg, hT_sub⟩
      have hins_not_mem : insert g T ∉ ℋ := by
        intro hmem
        have hle := hT_max (insert g T) hmem
        rw [Finset.card_insert_of_not_mem hgT] at hle
        omega
      have hnot_ind : ¬ LinearIndependent A' (fun t : (insert g T : Finset B') => (t : B')) := by
        intro hind
        exact hins_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, hind⟩)
      rw [Fintype.linearIndependent_iff] at hnot_ind
      push_neg at hnot_ind
      rcases hnot_ind with ⟨c, hc_sum, idx, hidx⟩
      let gIdx : (insert g T : Finset B') := ⟨g, Finset.mem_insert_self g T⟩
      have hsum_split :
          c gIdx • g + ∑ t : T, c ⟨t.1, Finset.mem_insert_of_mem t.2⟩ • (t : B') = 0 := by
        rw [← hc_sum]
        have heq : (∑ x : (insert g T : Finset B'), c x • (x : B')) =
            ∑ x ∈ (insert g T : Finset B'), if hx : x ∈ insert g T then c ⟨x, hx⟩ • x else 0 := by
          rw [Finset.sum_coe_sort_eq_attach]
          rw [← Finset.sum_attach (insert g T) (fun x => if hx : x ∈ insert g T then c ⟨x, hx⟩ • x else 0)]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [x.2]
        rw [heq, Finset.sum_insert hgT, dif_pos (Finset.mem_insert_self g T)]
        congr 1
        rw [Finset.sum_coe_sort_eq_attach]
        rw [← Finset.sum_attach T (fun x => if hx : x ∈ insert g T then c ⟨x, hx⟩ • x else 0)]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [Finset.mem_insert_of_mem t.2]
      have hcg_ne : c gIdx ≠ 0 := by
        intro hcg0
        rw [hcg0, zero_smul, zero_add] at hsum_split
        have hall := Fintype.linearIndependent_iff.mp hT_ind
          (fun t : T => c ⟨t.1, Finset.mem_insert_of_mem t.2⟩) hsum_split
        have hidx_ne : idx.1 ≠ g := by
          intro heq
          apply hidx
          have : idx = gIdx := Subtype.ext heq
          rw [this, hcg0]
        have hidx_T : idx.1 ∈ T := (Finset.mem_insert.mp idx.2).resolve_left hidx_ne
        exact hidx (hall ⟨idx.1, hidx_T⟩)
      refine ⟨c gIdx, hcg_ne, ?_⟩
      have hcg_eq : c gIdx • g = -(∑ t : T, c ⟨t.1, Finset.mem_insert_of_mem t.2⟩ • (t : B')) :=
        eq_neg_of_add_eq_zero_left hsum_split
      rw [hcg_eq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun t _ => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  let sfn : G → A' := fun g => Classical.choose (hmul_mem g.1 g.2)
  have hsfn_ne : ∀ g : G, sfn g ≠ 0 := fun g => (Classical.choose_spec (hmul_mem g.1 g.2)).1
  have hsfn_mem : ∀ g : G, sfn g • (g : B') ∈ F := fun g => (Classical.choose_spec (hmul_mem g.1 g.2)).2
  let s : A' := ∏ g : G, sfn g
  have hs_ne : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hsfn_ne g
  refine ⟨F, π, s, hπ_surj, hs_ne, ?_⟩
  have hG_s : ∀ g ∈ (G : Set B'), s • g ∈ F := by
    intro g hg
    let gg : G := ⟨g, hg⟩
    have hdvd : sfn gg ∣ s := Finset.dvd_prod_of_mem sfn (Finset.mem_univ gg)
    rcases hdvd with ⟨r, hr⟩
    rw [hr, mul_comm, mul_smul]
    exact F.smul_mem r (hsfn_mem gg)
  intro b
  have hb : b ∈ Submodule.span A' (G : Set B') := by rw [hG_span]; trivial
  induction hb using Submodule.span_induction with
  | mem x hx => exact hG_s x hx
  | zero => rw [smul_zero]; exact F.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact F.add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact F.smul_mem a hx

private lemma isNoetherianRing_of_coord_and_conductor {B' : Type*} [CommRing B'] [IsDomain B']
    (A' : Subring B')
    (hproper : ∀ J : Ideal B', J ≠ ⊥ → IsNoetherian A' (B' ⧸ J))
    (F : Submodule A' B') (π : F →ₗ[A'] A') (s : A')
    (hπ_surj : Function.Surjective π) (hs_ne : s ≠ 0) (hs_all : ∀ b : B', s • b ∈ F) :
    IsNoetherianRing A' := by
  haveI : IsDomain A' := Function.Injective.isDomain A'.subtype Subtype.val_injective
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hIbot : I = ⊥
  · rw [hIbot]; exact Submodule.fg_bot
  obtain ⟨t, htI, ht0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIbot
  have hts_ne : t * s ≠ 0 := mul_ne_zero ht0' hs_ne
  let J : Ideal B' := Ideal.span {((t * s : A') : B')}
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    have hmem : ((t * s : A') : B') ∈ (⊥ : Ideal B') := by
      rw [← hbot]; exact Ideal.subset_span (Set.mem_singleton _)
    exact hts_ne (Subtype.ext (Ideal.mem_bot.mp hmem))
  haveI : IsNoetherian A' (B' ⧸ J) := hproper J hJ_ne
  let φ : F →ₗ[A'] (B' ⧸ J) := (Ideal.Quotient.mkₐ A' J).toLinearMap.comp F.subtype
  let K : Submodule A' F := LinearMap.ker φ
  have hlift_inj : Function.Injective (Submodule.liftQ K φ le_rfl) :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot K φ le_rfl (le_refl K))
  haveI : IsNoetherian A' (F ⧸ K) := isNoetherian_of_injective (Submodule.liftQ K φ le_rfl) hlift_inj
  let It : Ideal A' := Ideal.span {t}
  let q : F →ₗ[A'] (A' ⧸ It) := It.mkQ.comp π
  have hker : K ≤ LinearMap.ker q := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hxJ : (x : B') ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [Ideal.mem_span_singleton] at hxJ
    rcases hxJ with ⟨b, hb⟩
    have hxe : x = t • (⟨s • b, hs_all b⟩ : F) := by
      ext
      change (x : B') = (t : B') * ((s : B') * b)
      rw [hb, ← mul_assoc]
      rfl
    change It.mkQ (π x) = 0
    rw [hxe, map_smul, smul_eq_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ It (Ideal.subset_span (Set.mem_singleton t))
  let ψ : (F ⧸ K) →ₗ[A'] (A' ⧸ It) := Submodule.liftQ K q hker
  have hψ_surj : LinearMap.range ψ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective It y
    obtain ⟨x, hx⟩ := hπ_surj a
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    rw [Submodule.liftQ_apply]
    change It.mkQ (π x) = Submodule.Quotient.mk a
    rw [hx, Submodule.mkQ_apply]
  have hNoethQ : IsNoetherian A' (A' ⧸ It) := isNoetherian_of_surjective _ ψ hψ_surj
  have hIt_le : It ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr htI)
  have hinf : I ⊓ LinearMap.ker It.mkQ = It := by
    rw [Submodule.ker_mkQ, inf_eq_right.mpr hIt_le]
  exact Submodule.fg_of_fg_map_of_fg_inf_ker It.mkQ
    (hNoethQ.noetherian (Submodule.map It.mkQ I))
    (by rw [hinf]; exact Submodule.fg_span_singleton t)

private lemma eakin_nagata_step {B' : Type*} [CommRing B']
    (A' : Subring B') [Module.Finite A' B']
    (hproper : ∀ J : Ideal B', J ≠ ⊥ → IsNoetherian A' (B' ⧸ J)) :
    IsNoetherian A' B' := by
  by_cases hsub : Subsingleton B'
  · infer_instance
  haveI : Nontrivial B' := not_subsingleton_iff_nontrivial.mp hsub
  by_cases hdom : ∀ x y : B', x * y = 0 → x = 0 ∨ y = 0
  · haveI : NoZeroDivisors B' := ⟨fun {a b} h => hdom a b h⟩
    haveI : IsDomain B' := NoZeroDivisors.to_isDomain B'
    obtain ⟨F, π, s, hπ_surj, hs_ne, hs_all⟩ := exists_coord_and_conductor A'
    haveI : IsNoetherianRing A' :=
      isNoetherianRing_of_coord_and_conductor A' hproper F π s hπ_surj hs_ne hs_all
    exact isNoetherian_of_isNoetherianRing_of_finite A' B'
  · push_neg at hdom
    rcases hdom with ⟨x, y, hxy, hx0, hy0⟩
    exact isNoetherian_of_zero_divisor A' hproper x y hxy hx0 hy0

/--
Let $A\subset B$ be commutative rings such that $B$ is finitely generated as a module over $A$.
If $B$ is a noetherian ring, show that $A$ is also a noetherian ring.
-/
theorem isNoetherianRing_of_fg_of_isNoetherianRing (B : Type) [CommRing B] [IsNoetherianRing B]
    (A : Subring B) (h : Module.Finite A B) : IsNoetherianRing A := by
  have hall : ∀ I : Ideal B, IsNoetherian A (B ⧸ I) := by
    intro I
    induction I using IsNoetherian.induction with
    | hgt I ih =>
      let B' := B ⧸ I
      let mkI : B →+* B' := Ideal.Quotient.mk I
      let A' : Subring B' := A.map mkI
      let fA : A →+* A' :=
        { toFun := fun a => ⟨mkI a.1, ⟨a.1, a.2, rfl⟩⟩
          map_one' := by ext; exact map_one mkI
          map_mul' := fun x y => by ext; exact map_mul mkI x.1 y.1
          map_zero' := by ext; exact map_zero mkI
          map_add' := fun x y => by ext; exact map_add mkI x.1 y.1 }
      have hfA_surj : Function.Surjective fA := by
        rintro ⟨_, ⟨a, ha, rfl⟩⟩
        exact ⟨⟨a, ha⟩, rfl⟩
      have hsmul_B' : ∀ (a : A) (x : B'), a • x = fA a • x := by
        intro a x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl
      haveI : Module.Finite A' B' := by
        rw [Module.finite_def]
        obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := B)
        classical
        refine ⟨S.image mkI, eq_top_iff.mpr fun x _ => ?_⟩
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hb : b ∈ Submodule.span A (S : Set B) := by rw [hS]; trivial
        clear ‹_ ∈ (⊤ : Submodule A' B')›
        induction hb using Submodule.span_induction with
        | mem s hs => exact Submodule.subset_span (Finset.mem_image_of_mem mkI hs)
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
        | smul a u _ hu =>
          have hterm : mkI (a • u) = fA a • mkI u := by
            change mkI ((a : B) * u) = mkI (a : B) * mkI u
            exact map_mul mkI _ _
          rw [hterm]
          exact Submodule.smul_mem _ (fA a) hu
      have hproper : ∀ K : Ideal B', K ≠ ⊥ → IsNoetherian A' (B' ⧸ K) := by
        intro K hK
        let J : Ideal B := K.comap mkI
        have hIJ : I < J := by
          refine lt_of_le_of_ne ?_ ?_
          · intro b hb
            change mkI b ∈ K
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
            exact K.zero_mem
          · intro heq
            apply hK
            rw [eq_bot_iff]
            intro y hy
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            have hbJ : b ∈ J := hy
            rw [← heq] at hbJ
            exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hbJ)
        haveI : IsNoetherian A (B ⧸ J) := ih J hIJ
        let φ : B ⧸ J →+ B' ⧸ K :=
          QuotientAddGroup.lift J.toAddSubgroup ((Ideal.Quotient.mk K).comp mkI).toAddMonoidHom
            fun b hb => Ideal.Quotient.eq_zero_iff_mem.mpr hb
        have hφ_surj : Function.Surjective φ := by
          intro z
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact ⟨Ideal.Quotient.mk J b, rfl⟩
        have hφ_smul : ∀ (a : A) (q : B ⧸ J), φ (a • q) = fA a • φ q := by
          intro a q
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
          change Ideal.Quotient.mk K (mkI ((a : B) * b)) =
            Ideal.Quotient.mk K (mkI (a : B) * mkI b)
          rw [map_mul]
        exact isNoetherian_of_semilinear_surj fA φ hφ_surj hφ_smul
      haveI : IsNoetherian A' B' := eakin_nagata_step A' hproper
      exact isNoetherian_restrict_of_surj fA hfA_surj hsmul_B'
  haveI : IsNoetherian A (B ⧸ (⊥ : Ideal B)) := hall ⊥
  haveI : IsNoetherian A B := by
    let f : B →ₗ[A] (B ⧸ (⊥ : Ideal B)) := (Ideal.Quotient.mkₐ A (⊥ : Ideal B)).toLinearMap
    have hfinj : Function.Injective f := by
      intro x y hxy
      have h0 : Ideal.Quotient.mk (⊥ : Ideal B) (x - y) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hxy
      exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    exact isNoetherian_of_injective f hfinj
  exact isNoetherian_of_injective (Algebra.linearMap A B) Subtype.val_injective
