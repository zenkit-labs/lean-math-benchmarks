import Mathlib

open TensorProduct
open scoped DirectSum

private lemma f56_projective_directSum {R ι : Type*} [Ring R] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module.Projective R (A i)] :
    Module.Projective R (⨁ i, A i) :=
  inferInstanceAs (Module.Projective R (Π₀ i, A i))

private lemma f56_algMap_id_eq_lTensor {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (w : S ⊗[R] M) :
    AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) f w = LinearMap.lTensor S f w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private lemma f56_apply_heq {α β : ℕ → Type*} (f : ∀ k, α k → β k)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) {x₁ : α m₁} {x₂ : α m₂} (hx : HEq x₁ x₂) :
    HEq (f m₁ x₁) (f m₂ x₂) := by
  subst hm; cases eq_of_heq hx; rfl

private lemma f56_lequiv_map_sum {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] N) (s : Finset ι) (f : ι → M) :
    e (∑ i ∈ s, f i) = ∑ i ∈ s, e (f i) :=
  map_sum e.toLinearMap f s

private lemma f56_lTensor_smul {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (s : S) (w : S ⊗[R] M) :
    LinearMap.lTensor S f (s • w) = s • LinearMap.lTensor S f w := by
  rw [← f56_algMap_id_eq_lTensor, ← f56_algMap_id_eq_lTensor, map_smul]

private lemma f56_lsum_single {R ι N : Type*} [CommSemiring R] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [AddCommMonoid N] [Module R N] (F : ∀ i, M i →ₗ[R] N) (i : ι) (x : M i) :
    DFinsupp.lsum R F (DFinsupp.single i x) = F i x := by
  simp

private lemma f56_sSupIndep_insert {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {s : Set (Submodule R M)} {a : Submodule R M}
    (hs : sSupIndep s) (ha : Disjoint a (sSup s)) (han : a ∉ s) :
    sSupIndep (insert a s) := by
  intro b hb
  rcases Set.mem_insert_iff.mp hb with rfl | hbs
  · rw [Set.insert_diff_self_of_not_mem han]
    exact ha
  · rw [Submodule.disjoint_def]
    intro x hxb hxrest
    have hdiff : insert a s \ {b} = insert a (s \ {b}) := by
      ext y
      simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | hys, hyb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hys, hyb⟩
      · rintro (rfl | ⟨hys, hyb⟩)
        · exact ⟨Or.inl rfl, fun h => han (h ▸ hbs)⟩
        · exact ⟨Or.inr hys, hyb⟩
    rw [hdiff, sSup_insert, Submodule.mem_sup] at hxrest
    rcases hxrest with ⟨xa, hxa, xr, hxr, hx_eq⟩
    have hxa_mem : xa ∈ sSup s := by
      have hsub : xa = x - xr := by rw [← hx_eq, add_sub_cancel_right]
      rw [hsub]
      refine Submodule.sub_mem _ (le_sSup hbs hxb) ?_
      exact (sSup_le_sSup (Set.diff_subset : s \ {b} ⊆ s)) hxr
    have hxa0 : xa = 0 := Submodule.disjoint_def.mp ha xa hxa hxa_mem
    rw [hxa0, zero_add] at hx_eq
    rw [hx_eq] at hxr
    exact Submodule.disjoint_def.mp (hs hbs) x hxb hxr

private lemma f56_projective_of_sSupIndep {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {Q : Set (Submodule R M)} (hproj : ∀ q ∈ Q, Module.Projective R q)
    (hind : sSupIndep Q) (htop : sSup Q = ⊤) : Module.Projective R M := by
  classical
  have hi : iSupIndep (Subtype.val : Q → Submodule R M) := (sSupIndep_iff Q).mp hind
  have ht : (⨆ q : Q, (q : Submodule R M)) = ⊤ := by
    rw [← sSup_eq_iSup']
    exact htop
  have hint : DirectSum.IsInternal (Subtype.val : Q → Submodule R M) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  let e : (⨁ q : Q, (q : Submodule R M)) ≃ₗ[R] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap (Subtype.val : Q → Submodule R M)) hint
  haveI : ∀ q : Q, Module.Projective R (q : Submodule R M) := fun q => hproj q.1 q.2
  haveI : Module.Projective R (⨁ q : Q, (q : Submodule R M)) := f56_projective_directSum
  exact Module.Projective.of_equiv e

private lemma f56_flat_of_baseChange (R S M : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [AddCommGroup M] [Module R M]
    [Module.Projective S (S ⊗[R] M)] : Module.Flat R M := by
  haveI : Module.Flat S (S ⊗[R] M) := Module.Flat.of_projective
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  let f : (I ⊗[R] M) →ₗ[R] (R ⊗[R] M) := LinearMap.rTensor M I.subtype
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hfS_zero : LinearMap.lTensor S f (1 ⊗ₜ[R] x) = 0 := by simp [f, hx]
  let e₁ : S ⊗[R] (I ⊗[R] M) ≃ₗ[S] (S ⊗[R] I) ⊗[S] (S ⊗[R] M) :=
    AlgebraTensorModule.distribBaseChange R S I M
  let e₂ : S ⊗[R] (R ⊗[R] M) ≃ₗ[S] (S ⊗[R] R) ⊗[S] (S ⊗[R] M) :=
    AlgebraTensorModule.distribBaseChange R S R M
  let g : (S ⊗[R] I) →ₗ[S] (S ⊗[R] R) :=
    AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) I.subtype
  have hcomm : ∀ z : S ⊗[R] (I ⊗[R] M),
      e₂ (LinearMap.lTensor S f z) = LinearMap.rTensor (S ⊗[R] M) g (e₁ z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul s y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ ih₁ ih₂ => rw [tmul_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
      | tmul i m => simp [e₁, e₂, f, g, AlgebraTensorModule.distribBaseChange]
  have hg_inj : Function.Injective g :=
    Module.Flat.lTensor_preserves_injective_linearMap (R := R) (M := S)
      I.subtype Subtype.val_injective
  have hrg_inj : Function.Injective (LinearMap.rTensor (S ⊗[R] M) g) :=
    Module.Flat.rTensor_preserves_injective_linearMap (R := S) (M := S ⊗[R] M) g hg_inj
  have h0 : LinearMap.rTensor (S ⊗[R] M) g (e₁ (1 ⊗ₜ[R] x)) = 0 := by
    rw [← hcomm, hfS_zero, map_zero]
  have h1 : e₁ (1 ⊗ₜ[R] x) = 0 := hrg_inj (by rwa [map_zero])
  have h2 : (1 : S) ⊗ₜ[R] x = 0 := e₁.injective (by rwa [map_zero])
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff R (I ⊗[R] M) (A := S) x).mp h2

private lemma f56_kaplansky (S : Type) [CommRing S] (P : Type) [AddCommGroup P] [Module S P]
    [hP : Module.Projective S P] :
    ∃ (Q : Set (Submodule S P)),
      (∀ q ∈ Q, Module.Projective S q ∧ ∃ c : Set P, c.Countable ∧ Submodule.span S c = q) ∧
      sSupIndep Q ∧ sSup Q = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := hP.out
  let F := P →₀ S
  let pF : F →ₗ[S] P := Finsupp.linearCombination S id
  let π : F →ₗ[S] F := s ∘ₗ pF
  have hπ_idem : π ∘ₗ π = π := LinearMap.ext fun x => by
    change s (pF (s (pF x))) = s (pF x)
    rw [hs]
  have hπ_idem_apply : ∀ x, π (π x) = π x := fun x => LinearMap.congr_fun hπ_idem x
  let subF (J : Set P) : Submodule S F := Finsupp.supported S S J
  let proj (A : Set P) : F →ₗ[S] F :=
    { toFun := Finsupp.filter (· ∈ A)
      map_add' := fun _ _ => Finsupp.filter_add
      map_smul' := fun _ _ => Finsupp.filter_smul }
  have hproj_apply : ∀ (A : Set P) (x : F) (i : P), proj A x i = if i ∈ A then x i else 0 :=
    fun A x i => rfl
  have hproj_mem : ∀ (A : Set P) (x : F), proj A x ∈ subF A := by
    intro A x
    rw [Finsupp.mem_supported S]
    intro i hi
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_coe, Finsupp.mem_support_iff,
      Finsupp.filter_apply] at hi
    by_contra hni
    rw [if_neg hni] at hi
    exact hi rfl
  have hproj_disj : ∀ (A B : Set P), Disjoint A B → ∀ x ∈ subF B, proj A x = 0 := by
    intro A B hAB x hx
    ext i
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply, Finsupp.coe_zero,
      Pi.zero_apply]
    split_ifs with hi
    · by_contra hne
      have hiB : i ∈ B := (Finsupp.mem_supported S x).mp hx (Finsupp.mem_support_iff.mpr hne)
      exact Set.disjoint_left.mp hAB hi hiB
    · rfl
  have hπ_subF : ∀ (J : Set P), (∀ i ∈ J, π (Finsupp.single i 1) ∈ subF J) →
      ∀ x ∈ subF J, π x ∈ subF J := by
    intro J hJ x hx
    rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hiJ : i ∈ J := (Finsupp.mem_supported S x).mp hx hi
    have hsm : Finsupp.single i (x i) = x i • Finsupp.single i (1 : S) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsm, map_smul]
    exact Submodule.smul_mem _ _ (hJ i hiJ)
  let T : Set (Set P × Set (Submodule S P)) :=
    {st | (∀ i ∈ st.1, π (Finsupp.single i 1) ∈ subF st.1) ∧
          (∀ q ∈ st.2, Module.Projective S q ∧ ∃ c : Set P, c.Countable ∧ Submodule.span S c = q) ∧
          sSupIndep st.2 ∧
          sSup st.2 = Submodule.map pF (Submodule.map π (subF st.1))}
  have hzorn : ∀ c ⊆ T, IsChain (· ≤ ·) c → ∃ ub ∈ T, ∀ z ∈ c, z ≤ ub := by
    intro c hcT hchain
    by_cases hce : c = ∅
    · subst hce
      refine ⟨(∅, ∅), ⟨by simp, by simp, sSupIndep_empty, by simp [subF]⟩, by simp⟩
    · have hne : c.Nonempty := Set.nonempty_iff_ne_empty.mpr hce
      let J : Set P := ⋃ z ∈ c, z.1
      let Q : Set (Submodule S P) := ⋃ z ∈ c, z.2
      refine ⟨(J, Q), ⟨?_, ?_, ?_, ?_⟩, fun z hzc => ⟨Set.subset_biUnion_of_mem hzc, Set.subset_biUnion_of_mem hzc⟩⟩
      · intro i hi
        simp only [J, Set.mem_iUnion, exists_prop] at hi
        rcases hi with ⟨z, hzc, hiz⟩
        exact Finsupp.supported_mono (Set.subset_biUnion_of_mem hzc) ((hcT hzc).1 i hiz)
      · intro q hq
        simp only [Q, Set.mem_iUnion, exists_prop] at hq
        rcases hq with ⟨z, hzc, hqz⟩
        exact (hcT hzc).2.1 q hqz
      · rw [sSupIndep_iff_finite]
        intro t ht
        have hex : ∃ z ∈ c, (t : Set (Submodule S P)) ⊆ z.2 := by
          induction t using Finset.induction_on with
          | empty => obtain ⟨z, hzc⟩ := hne; exact ⟨z, hzc, by simp⟩
          | @insert q s _ ih =>
            rw [Finset.coe_insert, Set.insert_subset_iff] at ht
            obtain ⟨z₁, hz₁c, hs₁⟩ := ih ht.2
            have hqQ := ht.1
            simp only [Q, Set.mem_iUnion, exists_prop] at hqQ
            rcases hqQ with ⟨z₂, hz₂c, hqz₂⟩
            rcases hchain.total hz₁c hz₂c with h12 | h21
            · exact ⟨z₂, hz₂c, by rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨hqz₂, hs₁.trans h12.2⟩⟩
            · exact ⟨z₁, hz₁c, by rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨h21.2 hqz₂, hs₁⟩⟩
        obtain ⟨z, hzc, htz⟩ := hex
        exact (hcT hzc).2.2.1.mono htz
      · apply le_antisymm
        · refine sSup_le fun q hq => ?_
          simp only [Q, Set.mem_iUnion, exists_prop] at hq
          rcases hq with ⟨z, hzc, hqz⟩
          have hle1 : q ≤ sSup z.2 := le_sSup hqz
          rw [(hcT hzc).2.2.2] at hle1
          exact hle1.trans (Submodule.map_mono (Submodule.map_mono
            (Finsupp.supported_mono (Set.subset_biUnion_of_mem hzc))))
        · rintro _ ⟨_, ⟨x, hxJ, rfl⟩, rfl⟩
          have hsupp : (x.support : Set P) ⊆ J := (Finsupp.mem_supported S x).mp hxJ
          have hexS : ∃ z ∈ c, (x.support : Set P) ⊆ z.1 := by
            generalize x.support = t at hsupp ⊢
            induction t using Finset.induction_on with
            | empty => obtain ⟨z, hzc⟩ := hne; exact ⟨z, hzc, by simp⟩
            | @insert a s _ ih =>
              rw [Finset.coe_insert, Set.insert_subset_iff] at hsupp
              obtain ⟨z₁, hz₁c, hs₁⟩ := ih hsupp.2
              have haJ := hsupp.1
              simp only [J, Set.mem_iUnion, exists_prop] at haJ
              rcases haJ with ⟨z₂, hz₂c, haz₂⟩
              rcases hchain.total hz₁c hz₂c with h12 | h21
              · exact ⟨z₂, hz₂c, by rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨haz₂, hs₁.trans h12.1⟩⟩
              · exact ⟨z₁, hz₁c, by rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨h21.1 haz₂, hs₁⟩⟩
          obtain ⟨z, hzc, hxz⟩ := hexS
          have hmem : pF (π x) ∈ sSup z.2 := by
            rw [(hcT hzc).2.2.2]
            exact ⟨π x, ⟨x, (Finsupp.mem_supported S x).mpr hxz, rfl⟩, rfl⟩
          exact (sSup_le_sSup (Set.subset_biUnion_of_mem hzc) : sSup z.2 ≤ sSup Q) hmem
  obtain ⟨⟨J, Q⟩, hJQ_mem, hJQ_max⟩ := zorn_le₀ T hzorn
  have hJ_univ : J = Set.univ := by
    by_contra hne_univ
    have hex : ∃ i₀ : P, i₀ ∉ J := by
      by_contra hall; push_neg at hall; exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let C : ℕ → Set P := Nat.rec {i₀} (fun _ prev => prev ∪ ⋃ i ∈ prev, ((π (Finsupp.single i 1)).support : Set P))
    have hC_count : ∀ n, (C n).Countable := by
      intro n; induction n with
      | zero => exact Set.countable_singleton i₀
      | succ n ih => exact ih.union (ih.biUnion fun _ _ => Finset.countable_toSet _)
    let Cinf : Set P := ⋃ n, C n
    have hCinf_count : Cinf.Countable := Set.countable_iUnion hC_count
    have hi₀C : i₀ ∈ Cinf := Set.mem_iUnion.mpr ⟨0, Set.mem_singleton i₀⟩
    have hCinf_closed : ∀ i ∈ Cinf, π (Finsupp.single i 1) ∈ subF Cinf := by
      intro i hi
      rcases Set.mem_iUnion.mp hi with ⟨n, hin⟩
      rw [Finsupp.mem_supported S]
      intro j hj
      exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr (Set.mem_biUnion hin hj)⟩
    let J' : Set P := J ∪ Cinf
    have hJ'_closed : ∀ i ∈ J', π (Finsupp.single i 1) ∈ subF J' := by
      intro i hi
      rcases hi with hiJ | hiC
      · exact Finsupp.supported_mono Set.subset_union_left (hJQ_mem.1 i hiJ)
      · exact Finsupp.supported_mono Set.subset_union_right (hCinf_closed i hiC)
    let D : Set P := Cinf \ J
    have hD_count : D.Countable := hCinf_count.mono Set.diff_subset
    have hJD_disj : Disjoint J D := disjoint_sdiff_self_right
    have hJD_union : J ∪ D = J' := Set.union_diff_self
    have hsplit : ∀ x ∈ subF J', proj J x + proj D x = x := by
      intro x hx
      ext i
      rw [Finsupp.add_apply, hproj_apply, hproj_apply]
      by_cases hiJ : i ∈ J
      · have hniD : i ∉ D := fun h => h.2 hiJ
        simp [hiJ, hniD]
      · by_cases hiD : i ∈ D
        · simp [hiJ, hiD]
        · simp only [hiJ, hiD, ↓reduceIte, add_zero]
          by_contra hne0
          have hiJ' : i ∈ J' := (Finsupp.mem_supported S x).mp hx (Finsupp.mem_support_iff.mpr (Ne.symm hne0))
          rw [← hJD_union] at hiJ'
          exact hiJ'.elim hiJ hiD
    let u : subF D →ₗ[S] subF D :=
      { toFun := fun x => ⟨proj D (π x.1), hproj_mem D _⟩
        map_add' := fun _ _ => Subtype.ext (by simp)
        map_smul' := fun _ _ => Subtype.ext (by simp) }
    have hu_idem : u ∘ₗ u = u := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      change proj D (π (proj D (π x.1))) = proj D (π x.1)
      have hxJ' : x.1 ∈ subF J' := Finsupp.supported_mono (hJD_union ▸ Set.subset_union_right) x.2
      have hπxJ' : π x.1 ∈ subF J' := hπ_subF J' hJ'_closed x.1 hxJ'
      have hdecomp : proj D (π x.1) = π x.1 - proj J (π x.1) :=
        eq_sub_of_add_eq' (hsplit (π x.1) hπxJ')
      conv_lhs => rw [show proj D (π (proj D (π x.1))) = proj D (π (π x.1 - proj J (π x.1))) by rw [hdecomp]]
      rw [map_sub, map_sub]
      have hπJ : π (proj J (π x.1)) ∈ subF J := hπ_subF J hJQ_mem.1 _ (hproj_mem J _)
      rw [hπ_idem_apply x.1, hproj_disj D J hJD_disj.symm _ hπJ, sub_zero]
    let ι : LinearMap.range u →ₗ[S] P :=
      { toFun := fun y => pF (π y.1.1)
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    have hι_inj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨y, ⟨z, hz⟩⟩ hy
      apply Subtype.ext; apply Subtype.ext
      have hπy : π y.1 = 0 := by
        rw [← hπ_idem_apply y.1]
        change s (pF (π y.1)) = 0
        rw [show pF (π y.1) = 0 from hy, map_zero]
      have huy : u y = y := by rw [← hz]; exact LinearMap.congr_fun hu_idem z
      have hval : proj D (π y.1) = y.1 := congrArg Subtype.val huy
      rw [← hval, hπy, map_zero]; rfl
    let Q_new : Submodule S P := LinearMap.range ι
    have hQnew_proj : Module.Projective S Q_new := by
      haveI : Module.Projective S (subF D) :=
        Module.Projective.of_equiv (Finsupp.supportedEquivFinsupp D).symm
      haveI : Module.Projective S (LinearMap.range u) := by
        refine Module.Projective.of_split (LinearMap.range u).subtype u.rangeRestrict ?_
        apply LinearMap.ext
        rintro ⟨y, ⟨z, hz⟩⟩
        apply Subtype.ext
        change u y = y
        rw [← hz]
        exact LinearMap.congr_fun hu_idem z
      exact Module.Projective.of_equiv (LinearEquiv.ofInjective ι hι_inj)
    have hQnew_count : ∃ c : Set P, c.Countable ∧ Submodule.span S c = Q_new := by
      let gen : D → P := fun d => ι (u.rangeRestrict ⟨Finsupp.single d.1 1,
        Finsupp.single_mem_supported S 1 d.2⟩)
      refine ⟨Set.range gen, ?_, ?_⟩
      · haveI : Countable D := hD_count.to_subtype
        exact Set.countable_range gen
      · apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨d, rfl⟩; exact ⟨_, rfl⟩
        · rintro _ ⟨⟨y, ⟨z, hz⟩⟩, rfl⟩
          have hz_eq : z.1 = ∑ d ∈ z.1.support, z.1 d • Finsupp.single d (1 : S) := by
            conv_lhs => rw [← Finsupp.sum_single z.1]
            rw [Finsupp.sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          have hsuppD : ∀ d ∈ z.1.support, d ∈ D := fun d hd => (Finsupp.mem_supported S z.1).mp z.2 hd
          have hz_sub : z = ∑ d ∈ z.1.support.attach,
              z.1 d.1 • (⟨Finsupp.single d.1 1, Finsupp.single_mem_supported S 1 (hsuppD d.1 d.2)⟩ : subF D) := by
            apply Subtype.ext
            rw [AddSubmonoidClass.coe_finset_sum]
            conv_lhs => rw [hz_eq]
            rw [← Finset.sum_attach z.1.support (fun d => z.1 d • Finsupp.single d (1 : S))]
            rfl
          have hy_eq : (⟨y, ⟨z, hz⟩⟩ : LinearMap.range u) = u.rangeRestrict z := Subtype.ext hz.symm
          rw [hy_eq, hz_sub, map_sum, map_sum]
          refine Submodule.sum_mem _ fun d _ => ?_
          rw [map_smul, map_smul]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d.1, hsuppD d.1 d.2⟩, rfl⟩)
    have hdisj_new : Disjoint Q_new (sSup Q) := by
      rw [Submodule.disjoint_def, hJQ_mem.2.2.2]
      rintro _ ⟨⟨y, ⟨z, hz⟩⟩, rfl⟩ ⟨_, ⟨w, hwJ, rfl⟩, hpw⟩
      have hπeq : π y.1 = π w := by
        have h1 : π (π y.1) = π (π w) := congrArg s hpw.symm
        rwa [hπ_idem_apply, hπ_idem_apply] at h1
      have hπyJ : π y.1 ∈ subF J := hπeq ▸ hπ_subF J hJQ_mem.1 w hwJ
      have huy : u y = y := by rw [← hz]; exact LinearMap.congr_fun hu_idem z
      have hy0 : y.1 = 0 := by
        have hval : proj D (π y.1) = y.1 := congrArg Subtype.val huy
        rw [← hval, hproj_disj D J hJD_disj.symm _ hπyJ]
      simp [ι, hy0]
    have hsup_new : Q_new ⊔ sSup Q = Submodule.map pF (Submodule.map π (subF J')) := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · rintro _ ⟨⟨y, _⟩, rfl⟩
          exact ⟨π y.1, ⟨y.1, Finsupp.supported_mono (hJD_union ▸ Set.subset_union_right) y.2, rfl⟩, rfl⟩
        · rw [hJQ_mem.2.2.2]
          exact Submodule.map_mono (Submodule.map_mono (Finsupp.supported_mono Set.subset_union_left))
      · rintro _ ⟨_, ⟨x, hxJ', rfl⟩, rfl⟩
        have hπxJ' : π x ∈ subF J' := hπ_subF J' hJ'_closed x hxJ'
        have hdec := hsplit (π x) hπxJ'
        have h1 : pF (π x) = pF (π (proj D (π x))) + pF (π (proj J (π x))) := by
          have : π (π x) = π (proj D (π x)) + π (proj J (π x)) := by
            conv_lhs => rw [← hdec]
            rw [map_add, add_comm]
          rw [hπ_idem_apply x] at this
          conv_lhs => rw [this]
          rw [map_add]
        rw [h1, Submodule.mem_sup]
        refine ⟨pF (π (proj D (π x))), ?_, pF (π (proj J (π x))), ?_, rfl⟩
        · let y : subF D := ⟨proj D (π x), hproj_mem D _⟩
          have hy_ran : y ∈ LinearMap.range u := by
            refine ⟨y, ?_⟩
            apply Subtype.ext
            change proj D (π (proj D (π x))) = proj D (π x)
            have hdec' : proj D (π x) = π x - proj J (π x) := eq_sub_of_add_eq' hdec
            conv_lhs => rw [show proj D (π (proj D (π x))) = proj D (π (π x - proj J (π x))) by rw [hdec']]
            rw [map_sub, map_sub, hπ_idem_apply x]
            have hπJ : π (proj J (π x)) ∈ subF J := hπ_subF J hJQ_mem.1 _ (hproj_mem J _)
            rw [hproj_disj D J hJD_disj.symm _ hπJ, sub_zero]
          exact ⟨⟨y, hy_ran⟩, rfl⟩
        · rw [hJQ_mem.2.2.2]
          exact ⟨π (proj J (π x)), ⟨proj J (π x), hproj_mem J _, rfl⟩, rfl⟩
    by_cases hQnew_bot : Q_new = ⊥
    · have hmem' : (J', Q) ∈ T := by
        refine ⟨hJ'_closed, hJQ_mem.2.1, hJQ_mem.2.2.1, ?_⟩
        rw [← hsup_new, hQnew_bot, bot_sup_eq]
      exact hi₀ ((hJQ_max hmem' ⟨Set.subset_union_left, le_rfl⟩).1 (Or.inr hi₀C))
    · have hQnew_nmem : Q_new ∉ Q := by
        intro hmem
        exact hQnew_bot (disjoint_self.mp (hdisj_new.mono_right (le_sSup hmem)))
      have hmem' : (J', insert Q_new Q) ∈ T := by
        refine ⟨hJ'_closed, ?_, f56_sSupIndep_insert hJQ_mem.2.2.1 hdisj_new hQnew_nmem, ?_⟩
        · rintro q (rfl | hq); exact ⟨hQnew_proj, hQnew_count⟩; exact hJQ_mem.2.1 q hq
        · rw [sSup_insert, hsup_new]
      exact hi₀ ((hJQ_max hmem' ⟨Set.subset_union_left, Set.subset_insert _ _⟩).1 (Or.inr hi₀C))
  refine ⟨Q, hJQ_mem.2.1, hJQ_mem.2.2.1, ?_⟩
  rw [hJQ_mem.2.2.2, hJ_univ, show subF Set.univ = ⊤ from Finsupp.supported_univ, Submodule.eq_top_iff']
  intro x
  refine ⟨π (s x), ⟨s x, trivial, rfl⟩, ?_⟩
  change pF (s (pF (s x))) = x
  rw [hs, hs]

private lemma f56_linear_eq_descent (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] {a b c : ℕ}
    (f : (Fin a →₀ R) →ₗ[R] (Fin b →₀ R))
    (g : (Fin a →₀ R) →ₗ[R] (Fin c →₀ R))
    (uS : (S ⊗[R] (Fin b →₀ R)) →ₗ[S] (S ⊗[R] (Fin c →₀ R)))
    (huS : uS ∘ₗ AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) f =
      AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) g) :
    ∃ u : (Fin b →₀ R) →ₗ[R] (Fin c →₀ R), u ∘ₗ f = g := by
  let Φ : ((Fin b →₀ R) →ₗ[R] (Fin c →₀ R)) →ₗ[R] ((Fin a →₀ R) →ₗ[R] (Fin c →₀ R)) :=
    { toFun := fun u => u ∘ₗ f
      map_add' := fun _ _ => by ext x; simp
      map_smul' := fun _ _ => by ext x; simp }
  let bC : Basis (Fin c) S (S ⊗[R] (Fin c →₀ R)) := (Finsupp.basisSingleOne : Basis (Fin c) R _).baseChange S
  let coeff (j : Fin b) (i : Fin c) : S := bC.repr (uS (1 ⊗ₜ[R] Finsupp.single j 1)) i
  let E_bc (j : Fin b) (i : Fin c) : (Fin b →₀ R) →ₗ[R] (Fin c →₀ R) :=
    Finsupp.linearCombination R (fun j' => if j' = j then Finsupp.single i (1 : R) else 0)
  let E_ac (k : Fin a) (i : Fin c) : (Fin a →₀ R) →ₗ[R] (Fin c →₀ R) :=
    Finsupp.linearCombination R (fun k' => if k' = k then Finsupp.single i (1 : R) else 0)
  have hdecomp : ∀ (h : (Fin a →₀ R) →ₗ[R] (Fin c →₀ R)),
      h = ∑ k : Fin a, ∑ i : Fin c, (h (Finsupp.single k 1) i) • E_ac k i := by
    intro h
    apply Finsupp.basisSingleOne.ext
    intro k
    change h (Finsupp.single k 1) =
      (∑ k' : Fin a, ∑ i' : Fin c, (h (Finsupp.single k' 1) i') • E_ac k' i') (Finsupp.single k 1)
    ext i
    simp only [LinearMap.coeFn_sum, LinearMap.smul_apply, Finset.sum_apply,
      Finsupp.coe_finset_sum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      E_ac, Finsupp.linearCombination_single, one_smul]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Finsupp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro k' _ hk'; simp [hk'.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  let u_elem : S ⊗[R] ((Fin b →₀ R) →ₗ[R] (Fin c →₀ R)) :=
    ∑ j : Fin b, ∑ i : Fin c, coeff j i ⊗ₜ[R] E_bc j i
  have hΦ_u : LinearMap.lTensor S Φ u_elem = (1 : S) ⊗ₜ[R] g := by
    have hlhs : LinearMap.lTensor S Φ u_elem =
        ∑ k : Fin a, ∑ i : Fin c,
          (∑ j : Fin b, coeff j i * algebraMap R S (f (Finsupp.single k 1) j)) ⊗ₜ[R] E_ac k i := by
      simp only [u_elem, map_sum, LinearMap.lTensor_tmul, Φ, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ∀ (j : Fin b) (i : Fin c),
          E_bc j i ∘ₗ f = ∑ k : Fin a, (f (Finsupp.single k 1) j) • E_ac k i := by
        intro j i
        apply Finsupp.basisSingleOne.ext
        intro k
        change E_bc j i (f (Finsupp.single k 1)) =
          (∑ k' : Fin a, (f (Finsupp.single k' 1) j) • E_ac k' i) (Finsupp.single k 1)
        ext i'
        simp only [E_bc, E_ac, LinearMap.coeFn_sum, LinearMap.smul_apply, Finset.sum_apply,
          Finsupp.linearCombination_single, one_smul]
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, Finsupp.single_apply]
          rw [Finset.sum_eq_single k]
          · simp [Finsupp.single_apply]
          · intro k' _ hk'; simp [hk'.symm]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · intro j' _ hj'; simp [hj']
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [h1, tmul_sum, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm (algebraMap R S _)]
      rw [Finset.sum_comm]
      conv_lhs =>
        enter [2, i]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      rw [sum_tmul]
    have hrhs : (1 : S) ⊗ₜ[R] g =
        ∑ k : Fin a, ∑ i : Fin c, (algebraMap R S (g (Finsupp.single k 1) i)) ⊗ₜ[R] E_ac k i := by
      conv_lhs => rw [hdecomp g]
      simp_rw [tmul_sum, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hki := LinearMap.congr_fun huS (1 ⊗ₜ[R] Finsupp.single k (1 : R))
    simp only [LinearMap.comp_apply, AlgebraTensorModule.map_tmul, LinearMap.id_apply] at hki
    have hrep := congrArg (fun z => bC.repr z i) hki
    dsimp only at hrep
    have hfk : (1 : S) ⊗ₜ[R] f (Finsupp.single k 1) =
        ∑ j : Fin b, algebraMap R S (f (Finsupp.single k 1) j) • (1 ⊗ₜ[R] Finsupp.single j (1 : R)) := by
      have hf_eq : f (Finsupp.single k 1) = ∑ j : Fin b, (f (Finsupp.single k 1) j) • Finsupp.single j (1 : R) := by
        ext j; simp [Finsupp.single_apply]
      conv_lhs => rw [hf_eq]
      rw [tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul, smul_tmul']
    rw [hfk, map_sum, f56_lequiv_map_sum, Finsupp.coe_finset_sum, Finset.sum_apply] at hrep
    simp only [LinearMap.map_smul, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrep
    have hgk : bC.repr (1 ⊗ₜ[R] g (Finsupp.single k 1)) i = algebraMap R S (g (Finsupp.single k 1) i) := by
      rw [Basis.baseChange_repr_tmul]
      simp [Finsupp.basisSingleOne, Algebra.smul_def]
    rw [hgk] at hrep
    rw [← hrep]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [coeff]
    ring
  let qmap := (LinearMap.range Φ).mkQ
  have hq0 : LinearMap.lTensor S qmap ((1 : S) ⊗ₜ[R] g) = 0 := by
    rw [← hΦ_u, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have hcomp : qmap ∘ₗ Φ = 0 := by ext u; simp [qmap, Submodule.Quotient.mk_eq_zero]
    rw [hcomp, LinearMap.lTensor_zero, LinearMap.zero_apply]
  simp only [LinearMap.lTensor_tmul] at hq0
  have hg_zero : qmap g = 0 := (Module.FaithfullyFlat.one_tmul_eq_zero_iff R _ (A := S) (qmap g)).mp hq0
  exact (Submodule.Quotient.mk_eq_zero _).mp hg_zero

private lemma f56_exists_fin_span {R S A : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] (w : S ⊗[R] A) :
    ∃ F : Finset A, w ∈ Submodule.span S ((fun a : A => (1 : S) ⊗ₜ[R] a) '' (F : Set A)) := by
  classical
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨∅, Submodule.zero_mem _⟩
  | tmul s a =>
    refine ⟨{a}, ?_⟩
    have h1 : s ⊗ₜ[R] a = s • ((1 : S) ⊗ₜ[R] a) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ s (Submodule.subset_span ⟨a, Finset.mem_singleton_self a, rfl⟩)
  | add x y ihx ihy =>
    obtain ⟨Fx, hFx⟩ := ihx
    obtain ⟨Fy, hFy⟩ := ihy
    refine ⟨Fx ∪ Fy, Submodule.add_mem _ ?_ ?_⟩
    · exact Submodule.span_mono (Set.image_subset _ (Finset.coe_subset.mpr Finset.subset_union_left)) hFx
    · exact Submodule.span_mono (Set.image_subset _ (Finset.coe_subset.mpr Finset.subset_union_right)) hFy

private lemma f56_ker_countable (R S N : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [AddCommGroup N] [Module R N]
    [Module.Projective S (S ⊗[R] N)]
    (g : ℕ → N) (hg : Submodule.span R (Set.range g) = ⊤) :
    ∃ rel : ℕ → (ℕ →₀ R),
      (∀ m, Finsupp.linearCombination R g (rel m) = 0) ∧
      Submodule.span R (Set.range rel) = LinearMap.ker (Finsupp.linearCombination R g) := by
  classical
  let π : (ℕ →₀ R) →ₗ[R] N := Finsupp.linearCombination R g
  have hπ_surj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hg]
  let eF : S ⊗[R] (ℕ →₀ R) ≃ₗ[S] (ℕ →₀ S) :=
    (Finsupp.basisSingleOne : Basis ℕ R (ℕ →₀ R)).baseChange S |>.repr
  let πS : (ℕ →₀ S) →ₗ[S] (S ⊗[R] N) :=
    AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) π ∘ₗ eF.symm.toLinearMap
  have hπS_surj : Function.Surjective πS := by
    intro z
    obtain ⟨w, hw⟩ := LinearMap.lTensor_surjective S hπ_surj z
    exact ⟨eF w, by
      simp only [πS, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eF.symm_apply_apply,
        f56_algMap_id_eq_lTensor, hw]⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property πS LinearMap.id hπS_surj
  let uS : (ℕ →₀ S) →ₗ[S] (ℕ →₀ S) := σ ∘ₗ πS
  have huS_ker : ∀ z : ℕ →₀ S, πS (z - uS z) = 0 := by
    intro z
    rw [map_sub]
    have h1 : πS (uS z) = πS z := by
      change (πS ∘ₗ σ) (πS z) = πS z
      rw [hσ, LinearMap.id_apply]
    rw [h1, sub_self]
  have hker_exact : ∀ v : S ⊗[R] (ℕ →₀ R),
      LinearMap.lTensor S π v = 0 →
      v ∈ LinearMap.range (LinearMap.lTensor S (LinearMap.ker π).subtype) := by
    intro v hv
    have hex : Function.Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
    exact (Module.Flat.lTensor_exact S hex v).mp hv
  have hgen_ker : ∀ k : ℕ, ∃ (w : S ⊗[R] LinearMap.ker π) (F : Finset (LinearMap.ker π)),
      LinearMap.lTensor S (LinearMap.ker π).subtype w =
        eF.symm (Finsupp.single k 1 - uS (Finsupp.single k 1)) ∧
      w ∈ Submodule.span S ((fun r : LinearMap.ker π => (1 : S) ⊗ₜ[R] r) '' (F : Set _)) := by
    intro k
    have hv0 : LinearMap.lTensor S π (eF.symm (Finsupp.single k 1 - uS (Finsupp.single k 1))) = 0 := by
      rw [← f56_algMap_id_eq_lTensor]
      exact huS_ker (Finsupp.single k 1)
    obtain ⟨w, hw⟩ := hker_exact _ hv0
    obtain ⟨F, hF⟩ := f56_exists_fin_span w
    exact ⟨w, F, hw, hF⟩
  let wk : ℕ → S ⊗[R] LinearMap.ker π := fun k => Classical.choose (hgen_ker k)
  let Fk : ℕ → Finset (LinearMap.ker π) := fun k => Classical.choose (Classical.choose_spec (hgen_ker k))
  have hwk_eq : ∀ k, LinearMap.lTensor S (LinearMap.ker π).subtype (wk k) =
      eF.symm (Finsupp.single k 1 - uS (Finsupp.single k 1)) :=
    fun k => (Classical.choose_spec (Classical.choose_spec (hgen_ker k))).1
  have hwk_span : ∀ k, wk k ∈ Submodule.span S
      ((fun r : LinearMap.ker π => (1 : S) ⊗ₜ[R] r) '' (Fk k : Set _)) :=
    fun k => (Classical.choose_spec (Classical.choose_spec (hgen_ker k))).2
  let genSet : Set (LinearMap.ker π) := ⋃ k : ℕ, (Fk k : Set (LinearMap.ker π))
  have hgenSet_count : genSet.Countable := Set.countable_iUnion fun _ => Finset.countable_toSet _
  let K0 : Submodule R (LinearMap.ker π) := Submodule.span R genSet
  have hK0_top : K0 = ⊤ := by
    rw [← Submodule.subsingleton_quotient_iff_eq_top]
    haveI : Subsingleton (S ⊗[R] (LinearMap.ker π ⧸ K0)) := by
      rw [subsingleton_iff]
      intro z₁ z₂
      suffices h0 : ∀ z : S ⊗[R] (LinearMap.ker π ⧸ K0), z = 0 by rw [h0 z₁, h0 z₂]
      intro z
      obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective S K0.mkQ_surjective z
      let v : S ⊗[R] (ℕ →₀ R) := LinearMap.lTensor S (LinearMap.ker π).subtype w
      have hv_ker : πS (eF v) = 0 := by
        simp only [πS, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eF.symm_apply_apply,
          f56_algMap_id_eq_lTensor]
        change (LinearMap.lTensor S π ∘ₗ LinearMap.lTensor S (LinearMap.ker π).subtype) w = 0
        rw [← LinearMap.lTensor_comp]
        have hc : π ∘ₗ (LinearMap.ker π).subtype = 0 := by ext x; exact x.2
        rw [hc, LinearMap.lTensor_zero, LinearMap.zero_apply]
      have huSv : uS (eF v) = 0 := by simp [uS, hv_ker]
      have heFv : eF v = ∑ k ∈ (eF v).support,
          (eF v k) • (Finsupp.single k 1 - uS (Finsupp.single k 1)) := by
        have h1 : eF v = ∑ k ∈ (eF v).support, (eF v k) • Finsupp.single k (1 : S) := by
          conv_lhs => rw [← Finsupp.sum_single (eF v)]
          rw [Finsupp.sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        conv_lhs => rw [← sub_zero (eF v), ← huSv]
        conv_lhs => rw [h1]
        rw [map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearMap.map_smul, ← smul_sub]
      have hv_eq : v = LinearMap.lTensor S (LinearMap.ker π).subtype
          (∑ k ∈ (eF v).support, (eF v k) • wk k) := by
        have h1 : v = ∑ k ∈ (eF v).support,
            eF.symm ((eF v k) • (Finsupp.single k 1 - uS (Finsupp.single k 1))) := by
          have h0 : v = eF.symm (∑ k ∈ (eF v).support,
              (eF v k) • (Finsupp.single k 1 - uS (Finsupp.single k 1))) := by
            rw [← heFv, eF.symm_apply_apply]
          exact h0.trans (f56_lequiv_map_sum eF.symm _ _)
        conv_lhs => rw [h1]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearEquiv.map_smul, ← hwk_eq k, f56_lTensor_smul]
      have hsub_inj : Function.Injective (LinearMap.lTensor S (LinearMap.ker π).subtype) :=
        Module.Flat.lTensor_preserves_injective_linearMap (R := R) (M := S)
          (LinearMap.ker π).subtype Subtype.val_injective
      have hw_eq : w = ∑ k ∈ (eF v).support, (eF v k) • wk k := hsub_inj hv_eq
      rw [hw_eq, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [f56_lTensor_smul]
      have hwk0 : LinearMap.lTensor S K0.mkQ (wk k) = 0 := by
        refine Submodule.span_induction ?_ (map_zero _)
          (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
          (fun _ _ _ hx => by rw [f56_lTensor_smul, hx, smul_zero]) (hwk_span k)
        rintro _ ⟨r, hrFk, rfl⟩
        simp only [LinearMap.lTensor_tmul]
        have hrK0 : r ∈ K0 := Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, hrFk⟩)
        rw [K0.mkQ_apply, (Submodule.Quotient.mk_eq_zero K0).mpr hrK0, tmul_zero]
      rw [hwk0, smul_zero]
    exact Module.FaithfullyFlat.lTensor_reflects_triviality R S (LinearMap.ker π ⧸ K0)
  by_cases hne : genSet.Nonempty
  · obtain ⟨frel, hfrel⟩ := hgenSet_count.exists_eq_range hne
    refine ⟨fun m => (frel m).1, fun m => (frel m).2, ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩; exact (frel m).2
    · intro x hx
      have hxK0 : (⟨x, hx⟩ : LinearMap.ker π) ∈ K0 := hK0_top.symm ▸ trivial
      have hmap : Submodule.map (LinearMap.ker π).subtype K0 =
          Submodule.span R (Set.range (fun m => (frel m).1)) := by
        rw [Submodule.map_span, hfrel, ← Set.range_comp]; rfl
      rw [← hmap]; exact ⟨⟨x, hx⟩, hxK0, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ => 0, fun _ => map_zero π, ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨_, rfl⟩; exact Submodule.zero_mem _
    · intro x hx
      have hxK0 : (⟨x, hx⟩ : LinearMap.ker π) ∈ K0 := hK0_top.symm ▸ trivial
      rw [show K0 = ⊥ by simp [K0, hne]] at hxK0
      have hx0 : x = 0 := congrArg Subtype.val hxK0
      rw [hx0]; exact Submodule.zero_mem _

private structure F56Colimit (R N : Type) [CommRing R] [AddCommGroup N] [Module R N] where
  d : ℕ → ℕ
  ψ : ∀ n, (Fin (d n) →₀ R) →ₗ[R] N
  f : ∀ n, (Fin (d n) →₀ R) →ₗ[R] (Fin (d (n + 1)) →₀ R)
  hψ : ∀ n, ψ (n + 1) ∘ₗ f n = ψ n
  hsurj : ∀ m : N, ∃ n x, ψ n x = m
  hker : ∀ n x, ψ n x = 0 → ∃ k,
    (@Nat.rec (fun k => (Fin (d n) →₀ R) →ₗ[R] (Fin (d (n + k)) →₀ R))
      LinearMap.id (fun j prev => f (n + j) ∘ₗ prev) k) x = 0

private def F56Colimit.trans {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (col : F56Colimit R N) (n : ℕ) : ∀ k : ℕ, (Fin (col.d n) →₀ R) →ₗ[R] (Fin (col.d (n + k)) →₀ R)
  | 0 => LinearMap.id
  | k + 1 => col.f (n + k) ∘ₗ F56Colimit.trans col n k

private lemma F56Colimit.hker_trans {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (col : F56Colimit R N) (n : ℕ) (x : Fin (col.d n) →₀ R) (hx : col.ψ n x = 0) :
    ∃ k, col.trans n k x = 0 := by
  obtain ⟨k, hk⟩ := col.hker n x hx
  refine ⟨k, ?_⟩
  have heq : ∀ j, (@Nat.rec (fun j => (Fin (col.d n) →₀ R) →ₗ[R] (Fin (col.d (n + j)) →₀ R))
      LinearMap.id (fun t prev => col.f (n + t) ∘ₗ prev) j) = col.trans n j := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => change col.f (n + j) ∘ₗ _ = col.f (n + j) ∘ₗ col.trans n j; rw [ih]
  rwa [← heq k]

private lemma F56Colimit.hψ_trans {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (col : F56Colimit R N) (n k : ℕ) : col.ψ (n + k) ∘ₗ col.trans n k = col.ψ n := by
  induction k with
  | zero => exact LinearMap.comp_id _
  | succ k ih =>
    change col.ψ (n + k + 1) ∘ₗ (col.f (n + k) ∘ₗ col.trans n k) = col.ψ n
    rw [← LinearMap.comp_assoc, col.hψ, ih]

private lemma F56Colimit.trans_add_heq {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (col : F56Colimit R N) (n a b : ℕ) (x : Fin (col.d n) →₀ R) :
    HEq (col.trans (n + a) b (col.trans n a x)) (col.trans n (a + b) x) := by
  induction b with
  | zero => exact HEq.rfl
  | succ b ih =>
    change HEq (col.f (n + a + b) (col.trans (n + a) b (col.trans n a x)))
      (col.f (n + (a + b)) (col.trans n (a + b) x))
    exact f56_apply_heq (fun k => col.f k) (Nat.add_assoc n a b) ih

private lemma F56Colimit.trans_eq_zero_of_le {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (col : F56Colimit R N) {n k l : ℕ} (hkl : k ≤ l) {x : Fin (col.d n) →₀ R}
    (hx : col.trans n k x = 0) : col.trans n l x = 0 := by
  have hsub : k + (l - k) = l := Nat.add_sub_cancel' hkl
  have h1 : HEq (col.trans (n + k) (l - k) (col.trans n k x)) (col.trans n (k + (l - k)) x) :=
    col.trans_add_heq n k (l - k) x
  rw [hx, map_zero] at h1
  have h2 : HEq (col.trans n (k + (l - k)) x) (col.trans n l x) := by rw [hsub]
  have h3 : HEq (0 : Fin (col.d (n + k + (l - k))) →₀ R) (col.trans n l x) := h1.trans h2
  have hidx : n + k + (l - k) = n + l := by omega
  have h0 : ∀ {a b : ℕ} (h : a = b) (y : Fin (col.d b) →₀ R),
      HEq (0 : Fin (col.d a) →₀ R) y → y = 0 := by
    intro a b h y hy; subst h; exact (eq_of_heq hy).symm
  exact h0 hidx _ h3

private structure F56Step (R N : Type) [CommRing R] [AddCommGroup N] [Module R N] (g : ℕ → N) where
  B : ℕ
  d : ℕ
  ψ : (Fin d →₀ R) →ₗ[R] N
  ι : (Fin B →₀ R) →ₗ[R] (Fin d →₀ R)
  hψι : ∀ i : Fin B, ψ (ι (Finsupp.single i 1)) = g i.1

private lemma f56_exists_colimit (R N : Type) [CommRing R] [AddCommGroup N] [Module R N]
    [Module.Flat R N] (g : ℕ → N) (hg : Submodule.span R (Set.range g) = ⊤)
    (rel : ℕ → (ℕ →₀ R))
    (hrel_ker : ∀ m, Finsupp.linearCombination R g (rel m) = 0)
    (hrel_span : Submodule.span R (Set.range rel) = LinearMap.ker (Finsupp.linearCombination R g)) :
    Nonempty (F56Colimit R N) := by
  classical
  let π : (ℕ →₀ R) →ₗ[R] N := Finsupp.linearCombination R g
  have hπ_surj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hg]
  let embNat (B : ℕ) : (Fin B →₀ R) →ₗ[R] (ℕ →₀ R) :=
    Finsupp.linearCombination R (fun i : Fin B => Finsupp.single i.1 (1 : R))
  have hembNat_single : ∀ (B : ℕ) (i : Fin B), embNat B (Finsupp.single i 1) = Finsupp.single i.1 1 :=
    fun B i => by simp [embNat]
  let truncFin (B : ℕ) (v : ℕ →₀ R) : Fin B →₀ R :=
    Finsupp.equivFunOnFinite.symm (fun i : Fin B => v i.1)
  have hemb_trunc : ∀ (B : ℕ) (v : ℕ →₀ R), (∀ i ∈ v.support, i < B) →
      embNat B (truncFin B v) = v := by
    intro B v hv
    ext n
    change (Finsupp.linearCombination R (fun i : Fin B => Finsupp.single i.1 (1 : R)) (truncFin B v)) n = v n
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [truncFin, Finsupp.equivFunOnFinite_symm_apply_toFun, Finsupp.coe_finset_sum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    by_cases hn : n < B
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro i _ hi; have hne : i.1 ≠ n := fun h => hi (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hv0 : v n = 0 := by
        by_contra hne; exact hn (hv n (Finsupp.mem_support_iff.mpr hne))
      rw [hv0]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : i.1 ≠ n := by omega
      simp [hne]
  have hnext : ∀ (n : ℕ) (st : F56Step R N g),
      ∃ (st' : F56Step R N g) (hB : st.B + 1 ≤ st'.B)
        (f : (Fin st.d →₀ R) →ₗ[R] (Fin st'.d →₀ R))
        (β : (Fin st.d →₀ R) →ₗ[R] (Fin st'.B →₀ R)),
        st'.ψ ∘ₗ f = st.ψ ∧
        (∀ i : Fin st.B, f (st.ι (Finsupp.single i 1)) = st'.ι (Finsupp.single ⟨i.1, by omega⟩ 1)) ∧
        (∀ i ∈ (rel n).support, i < st'.B) ∧
        st'.ι (truncFin st'.B (rel n)) = 0 ∧
        (∀ x, π (embNat st'.B (β x)) = st.ψ x) ∧
        f = st'.ι ∘ₗ β := by
    intro n st
    have hβ_ex : ∀ j : Fin st.d, ∃ v : ℕ →₀ R, π v = st.ψ (Finsupp.single j 1) :=
      fun j => hπ_surj _
    let βv : Fin st.d → (ℕ →₀ R) := fun j => Classical.choose (hβ_ex j)
    have hβv : ∀ j : Fin st.d, π (βv j) = st.ψ (Finsupp.single j 1) :=
      fun j => Classical.choose_spec (hβ_ex j)
    let B' : ℕ := max (st.B + 1)
      (max ((rel n).support.sup id + 1)
        (Finset.univ.sup fun j : Fin st.d => (βv j).support.sup id + 1))
    have hB_le : st.B + 1 ≤ B' := le_max_left _ _
    have hrel_lt : ∀ i ∈ (rel n).support, i < B' := by
      intro i hi
      have h1 : i ≤ (rel n).support.sup id := Finset.le_sup (f := id) hi
      have h2 : (rel n).support.sup id + 1 ≤ B' := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have hβ_lt : ∀ (j : Fin st.d) (i : ℕ), i ∈ (βv j).support → i < B' := by
      intro j i hi
      have h1 : i ≤ (βv j).support.sup id := Finset.le_sup (f := id) hi
      have h2 : (βv j).support.sup id + 1 ≤
          Finset.univ.sup (fun j' : Fin st.d => (βv j').support.sup id + 1) :=
        Finset.le_sup (f := fun j' : Fin st.d => (βv j').support.sup id + 1) (Finset.mem_univ j)
      have h3 : Finset.univ.sup (fun j' : Fin st.d => (βv j').support.sup id + 1) ≤ B' :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    let m := B' - st.B
    let Fext := Fin (st.d + m) →₀ R
    let inl : (Fin st.d →₀ R) →ₗ[R] Fext :=
      Finsupp.linearCombination R (fun j : Fin st.d => Finsupp.single ⟨j.1, by omega⟩ (1 : R))
    let inr : (Fin m →₀ R) →ₗ[R] Fext :=
      Finsupp.linearCombination R (fun k : Fin m => Finsupp.single ⟨st.d + k.1, by omega⟩ (1 : R))
    let ψext : Fext →ₗ[R] N :=
      Finsupp.linearCombination R (fun t : Fin (st.d + m) =>
        if ht : t.1 < st.d then st.ψ (Finsupp.single ⟨t.1, ht⟩ 1) else g (st.B + (t.1 - st.d)))
    have hψext_inl : ψext ∘ₗ inl = st.ψ := by
      apply Finsupp.basisSingleOne.ext
      intro j
      simp only [LinearMap.comp_apply, Finsupp.coe_basisSingleOne, inl, ψext,
        Finsupp.linearCombination_single, one_smul]
      rw [Finsupp.linearCombination_single, one_smul, dif_pos j.2]
    have hψext_inr : ∀ k : Fin m, ψext (inr (Finsupp.single k 1)) = g (st.B + k.1) := by
      intro k
      have hnot : ¬ (st.d + k.1 < st.d) := by omega
      simp only [inr, ψext, Finsupp.linearCombination_single, one_smul]
      rw [Finsupp.linearCombination_single, one_smul, dif_neg hnot, Nat.add_sub_cancel_left]
    let ιext : (Fin B' →₀ R) →ₗ[R] Fext :=
      Finsupp.linearCombination R (fun i : Fin B' =>
        if hi : i.1 < st.B then inl (st.ι (Finsupp.single ⟨i.1, hi⟩ 1))
        else inr (Finsupp.single ⟨i.1 - st.B, by omega⟩ 1))
    have hψext_ιext : ∀ i : Fin B', ψext (ιext (Finsupp.single i 1)) = g i.1 := by
      intro i
      simp only [ιext, Finsupp.linearCombination_single, one_smul]
      by_cases hi : i.1 < st.B
      · rw [dif_pos hi]
        have h1 := LinearMap.congr_fun hψext_inl (st.ι (Finsupp.single ⟨i.1, hi⟩ 1))
        exact h1.trans (st.hψι ⟨i.1, hi⟩)
      · rw [dif_neg hi, hψext_inr]
        dsimp only
        rw [Nat.add_sub_cancel' (Nat.not_lt.mp hi)]
    have hψext_ιext_eq_π : ∀ v : Fin B' →₀ R, ψext (ιext v) = π (embNat B' v) := by
      intro v
      have hlin : ψext ∘ₗ ιext = π ∘ₗ embNat B' := by
        apply Finsupp.basisSingleOne.ext
        intro i
        simp only [LinearMap.comp_apply, Finsupp.coe_basisSingleOne, hψext_ιext, hembNat_single,
          π, Finsupp.linearCombination_single, one_smul]
      exact LinearMap.congr_fun hlin v
    let β : (Fin st.d →₀ R) →ₗ[R] (Fin B' →₀ R) :=
      Finsupp.linearCombination R (fun j : Fin st.d => truncFin B' (βv j))
    have hπβ : ∀ x : Fin st.d →₀ R, π (embNat B' (β x)) = st.ψ x := by
      intro x
      have hlin : (π ∘ₗ embNat B') ∘ₗ β = st.ψ := by
        apply Finsupp.basisSingleOne.ext
        intro j
        simp only [LinearMap.comp_apply, Finsupp.coe_basisSingleOne, β,
          Finsupp.linearCombination_single, one_smul]
        rw [hemb_trunc B' (βv j) (hβ_lt j), hβv j]
      exact LinearMap.congr_fun hlin x
    let Kmap : (Fin (1 + st.d) →₀ R) →ₗ[R] Fext :=
      Finsupp.linearCombination R (fun t : Fin (1 + st.d) =>
        if ht : t.1 = 0 then ιext (truncFin B' (rel n))
        else inl (Finsupp.single ⟨t.1 - 1, by omega⟩ 1) -
             ιext (β (Finsupp.single ⟨t.1 - 1, by omega⟩ 1)))
    have hcomp0 : ψext ∘ₗ Kmap = 0 := by
      apply Finsupp.basisSingleOne.ext
      intro t
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.coe_basisSingleOne,
        Kmap, Finsupp.linearCombination_single, one_smul]
      by_cases ht : t.1 = 0
      · rw [dif_pos ht, hψext_ιext_eq_π, hemb_trunc B' (rel n) hrel_lt, hrel_ker n]
      · rw [dif_neg ht, map_sub, show ψext (inl (Finsupp.single ⟨t.1 - 1, by omega⟩ 1)) =
          st.ψ (Finsupp.single ⟨t.1 - 1, by omega⟩ 1) from LinearMap.congr_fun hψext_inl _,
          hψext_ιext_eq_π, hπβ, sub_self]
    obtain ⟨d', a, ψ', hψa, haK⟩ :=
      Module.Flat.exists_factorization_of_comp_eq_zero_of_free (R := R) (M := N) hcomp0
    let st' : F56Step R N g :=
      { B := B', d := d', ψ := ψ', ι := a ∘ₗ ιext
        hψι := fun i => by
          rw [LinearMap.comp_apply, ← LinearMap.comp_apply (f := ψ') (g := a), ← hψa, hψext_ιext] }
    refine ⟨st', hB_le, a ∘ₗ inl, β, ?_, ?_, hrel_lt, ?_, hπβ, ?_⟩
    · rw [← LinearMap.comp_assoc, ← hψa, hψext_inl]
    · intro i
      simp only [st', LinearMap.comp_apply, ιext, Finsupp.linearCombination_single, one_smul]
      rw [dif_pos i.2]
    · have h0 := LinearMap.congr_fun haK (Finsupp.single ⟨0, by omega⟩ 1)
      simpa [st', Kmap] using h0
    · apply Finsupp.basisSingleOne.ext
      intro j
      simp only [Finsupp.coe_basisSingleOne]
      change (a ∘ₗ inl) (Finsupp.single j 1) = (st'.ι ∘ₗ β) (Finsupp.single j 1)
      have hj := LinearMap.congr_fun haK (Finsupp.single ⟨j.1 + 1, by omega⟩ 1)
      simp only [LinearMap.comp_apply, Kmap,
        Finsupp.linearCombination_single, one_smul, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel, LinearMap.zero_apply, map_sub] at hj
      exact sub_eq_zero.mp hj
  let st0 : F56Step R N g := { B := 0, d := 0, ψ := 0, ι := 0, hψι := fun i => Fin.elim0 i }
  let seq : ℕ → F56Step R N g := Nat.rec st0 (fun n prev => Classical.choose (hnext n prev))
  let fStep (n : ℕ) : (Fin (seq n).d →₀ R) →ₗ[R] (Fin (seq (n + 1)).d →₀ R) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hnext n (seq n))))
  let βStep (n : ℕ) : (Fin (seq n).d →₀ R) →ₗ[R] (Fin (seq (n + 1)).B →₀ R) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hnext n (seq n)))))
  have hB_succ : ∀ n, (seq n).B + 1 ≤ (seq (n + 1)).B :=
    fun n => Classical.choose (Classical.choose_spec (hnext n (seq n)))
  have hStep_spec (n : ℕ) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hnext n (seq n)))))
  have hψ_comp : ∀ n, (seq (n + 1)).ψ ∘ₗ fStep n = (seq n).ψ := fun n => (hStep_spec n).1
  have hf_ι : ∀ (n : ℕ) (i : Fin (seq n).B),
      fStep n ((seq n).ι (Finsupp.single i 1)) =
        (seq (n + 1)).ι (Finsupp.single ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le (hB_succ n))⟩ 1) :=
    fun n => (hStep_spec n).2.1
  have hrel_lt : ∀ (n : ℕ) (i : ℕ), i ∈ (rel n).support → i < (seq (n + 1)).B :=
    fun n => (hStep_spec n).2.2.1
  have hrel_kill : ∀ n, (seq (n + 1)).ι (truncFin (seq (n + 1)).B (rel n)) = 0 :=
    fun n => (hStep_spec n).2.2.2.1
  have hπβ_step : ∀ (n : ℕ) (x : Fin (seq n).d →₀ R),
      π (embNat (seq (n + 1)).B (βStep n x)) = (seq n).ψ x :=
    fun n => (hStep_spec n).2.2.2.2.1
  have hf_eq_ιβ : ∀ n, fStep n = (seq (n + 1)).ι ∘ₗ βStep n :=
    fun n => (hStep_spec n).2.2.2.2.2
  have hB_ge : ∀ n, n ≤ (seq n).B := by
    intro n; induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have := hB_succ n; omega
  have hB_mono : ∀ {a b : ℕ}, a ≤ b → (seq a).B ≤ (seq b).B := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans ih (Nat.le_of_succ_le (hB_succ m))
  let tr : ∀ (n k : ℕ), (Fin (seq n).d →₀ R) →ₗ[R] (Fin (seq (n + k)).d →₀ R) :=
    fun n k => Nat.rec LinearMap.id (fun j prev => fStep (n + j) ∘ₗ prev) k
  have htr_add_heq : ∀ (n a b : ℕ) (x : Fin (seq n).d →₀ R),
      HEq (tr (n + a) b (tr n a x)) (tr n (a + b) x) := by
    intro n a b; induction b with
    | zero => intro x; exact HEq.rfl
    | succ b ih =>
      intro x
      change HEq (fStep (n + a + b) (tr (n + a) b (tr n a x))) (fStep (n + (a + b)) (tr n (a + b) x))
      exact f56_apply_heq (fun k => fStep k) (Nat.add_assoc n a b) (ih x)
  have htr_ι : ∀ (n k : ℕ) (v : ℕ →₀ R), (∀ i ∈ v.support, i < (seq n).B) →
      tr n k ((seq n).ι (truncFin (seq n).B v)) = (seq (n + k)).ι (truncFin (seq (n + k)).B v) := by
    intro n k v hv; induction k with
    | zero => rfl
    | succ k ih =>
      change fStep (n + k) (tr n k ((seq n).ι (truncFin (seq n).B v))) =
        (seq (n + k + 1)).ι (truncFin (seq (n + k + 1)).B v)
      rw [ih]
      have hlt : ∀ i ∈ v.support, i < (seq (n + k)).B :=
        fun i hi => Nat.lt_of_lt_of_le (hv i hi) (hB_mono (Nat.le_add_right n k))
      have htrunc_eq : truncFin (seq (n + k)).B v =
          ∑ i : Fin (seq (n + k)).B, v i.1 • Finsupp.single i (1 : R) := by
        ext i; simp [truncFin, Finsupp.single_apply]
      have htrunc_eq' : truncFin (seq (n + k + 1)).B v =
          ∑ i : Fin (seq (n + k)).B,
            v i.1 • Finsupp.single ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le (hB_succ (n + k)))⟩ (1 : R) := by
        ext j
        simp only [truncFin, Finsupp.equivFunOnFinite_symm_apply_toFun, Finsupp.coe_finset_sum,
          Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
        symm
        by_cases hj : j.1 < (seq (n + k)).B
        · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
          · simp
          · intro i _ hi
            have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le (hB_succ (n + k)))⟩ : Fin (seq (n + k + 1)).B) ≠ j := by
              intro h; exact hi (Fin.ext (by simpa using congrArg Fin.val h))
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hv0 : v j.1 = 0 := by
            by_contra hne; exact hj (hlt j.1 (Finsupp.mem_support_iff.mpr hne))
          rw [hv0]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le (hB_succ (n + k)))⟩ : Fin (seq (n + k + 1)).B) ≠ j := by
            intro h; exact hj (by have := congrArg Fin.val h; dsimp at this; omega)
          simp [hne]
      rw [htrunc_eq, htrunc_eq', map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, map_smul, hf_ι]
  have hψ_cast : ∀ {a b : ℕ} (h : a = b) (x : Fin (seq a).d →₀ R),
      (seq b).ψ (cast (by rw [h]) x) = (seq a).ψ x := fun h x => by subst h; rfl
  have hι_zero_cast : ∀ {a b : ℕ} (h : a = b) (w : ℕ →₀ R),
      (seq a).ι (truncFin (seq a).B w) = 0 → (seq b).ι (truncFin (seq b).B w) = 0 :=
    fun h _ hw => by subst h; exact hw
  have hzero_of_heq : ∀ {a b : ℕ} (h : a = b) (x : Fin (seq b).d →₀ R),
      HEq (0 : Fin (seq a).d →₀ R) x → x = 0 :=
    fun h x hx => by subst h; exact (eq_of_heq hx).symm
  refine ⟨{
    d := fun n => (seq n).d
    ψ := fun n => (seq n).ψ
    f := fStep
    hψ := hψ_comp
    hsurj := fun m => by
      have hm : m ∈ Submodule.span R (Set.range g) := hg.symm ▸ trivial
      refine Submodule.span_induction ?_ ⟨0, 0, map_zero _⟩ ?_ ?_ hm
      · rintro _ ⟨i, rfl⟩
        have hiB : i < (seq (i + 1)).B := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hB_ge (i + 1))
        exact ⟨i + 1, (seq (i + 1)).ι (Finsupp.single ⟨i, hiB⟩ 1), (seq (i + 1)).hψι ⟨i, hiB⟩⟩
      · rintro m₁ m₂ _ _ ⟨n₁, x₁, hx₁⟩ ⟨n₂, x₂, hx₂⟩
        let M := max n₁ n₂
        have h1 : n₁ + (M - n₁) = M := Nat.add_sub_cancel' (le_max_left _ _)
        have h2 : n₂ + (M - n₂) = M := Nat.add_sub_cancel' (le_max_right _ _)
        let y₁ : Fin (seq M).d →₀ R := cast (by rw [h1]) (tr n₁ (M - n₁) x₁)
        let y₂ : Fin (seq M).d →₀ R := cast (by rw [h2]) (tr n₂ (M - n₂) x₂)
        have hψ_tr : ∀ n k x, (seq (n + k)).ψ (tr n k x) = (seq n).ψ x := by
          intro n k; induction k with
          | zero => intro x; rfl
          | succ k ih =>
            intro x
            change (seq (n + k + 1)).ψ (fStep (n + k) (tr n k x)) = (seq n).ψ x
            rw [← LinearMap.comp_apply, hψ_comp, ih x]
        refine ⟨M, y₁ + y₂, ?_⟩
        rw [map_add]
        have hy₁ : (seq M).ψ y₁ = m₁ := (hψ_cast h1 _).trans ((hψ_tr n₁ (M - n₁) x₁).trans hx₁)
        have hy₂ : (seq M).ψ y₂ = m₂ := (hψ_cast h2 _).trans ((hψ_tr n₂ (M - n₂) x₂).trans hx₂)
        rw [hy₁, hy₂]
      · rintro r m₁ _ ⟨n₁, x₁, hx₁⟩
        exact ⟨n₁, r • x₁, by rw [map_smul, hx₁]⟩
    hker := fun n x hx => by
      let v : ℕ →₀ R := embNat (seq (n + 1)).B (βStep n x)
      have hv_ker : v ∈ LinearMap.ker π := by change π v = 0; rw [hπβ_step n x, hx]
      rw [← hrel_span] at hv_ker
      have hv_supp : ∀ i ∈ v.support, i < (seq (n + 1)).B := by
        intro i hi
        by_contra hge
        have h0 : v i = 0 := by
          change (Finsupp.linearCombination R (fun j : Fin (seq (n + 1)).B => Finsupp.single j.1 (1 : R)) (βStep n x)) i = 0
          rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
            Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : j.1 ≠ i := by omega
          simp [hne]
        exact (Finsupp.mem_support_iff.mp hi) h0
      have hv_trunc : truncFin (seq (n + 1)).B v = βStep n x := by
        ext j
        change (Finsupp.linearCombination R (fun i : Fin (seq (n + 1)).B => Finsupp.single i.1 (1 : R)) (βStep n x)) j.1 = βStep n x j
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; have hne : i.1 ≠ j.1 := fun h => hi (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hex_kill : ∀ w ∈ Submodule.span R (Set.range rel),
          ∃ M : ℕ, n + 1 ≤ M ∧ (∀ i ∈ w.support, i < (seq M).B) ∧
            (seq M).ι (truncFin (seq M).B w) = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨t, rfl⟩
          let M := max (n + 1) (t + 1)
          refine ⟨M, le_max_left _ _, fun i hi => Nat.lt_of_lt_of_le (hrel_lt t i hi) (hB_mono (le_max_right (n + 1) (t + 1))), ?_⟩
          have hsub : t + 1 + (M - (t + 1)) = M := Nat.add_sub_cancel' (le_max_right _ _)
          have htr := htr_ι (t + 1) (M - (t + 1)) (rel t) (hrel_lt t)
          rw [hrel_kill t, map_zero] at htr
          exact hι_zero_cast hsub (rel t) htr.symm
        · refine ⟨n + 1, le_rfl, by simp, ?_⟩
          have : truncFin (seq (n + 1)).B 0 = 0 := by ext i; simp [truncFin]
          rw [this, map_zero]
        · rintro w₁ w₂ _ _ ⟨M₁, hM₁, hlt₁, hk₁⟩ ⟨M₂, hM₂, hlt₂, hk₂⟩
          let M := max M₁ M₂
          refine ⟨M, le_trans hM₁ (le_max_left _ _), ?_, ?_⟩
          · intro i hi
            rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi₁ | hi₂
            · exact Nat.lt_of_lt_of_le (hlt₁ i hi₁) (hB_mono (le_max_left _ _))
            · exact Nat.lt_of_lt_of_le (hlt₂ i hi₂) (hB_mono (le_max_right _ _))
          · have hadd : truncFin (seq M).B (w₁ + w₂) = truncFin (seq M).B w₁ + truncFin (seq M).B w₂ := by
              ext i; simp [truncFin]
            rw [hadd, map_add]
            have h1 : (seq M).ι (truncFin (seq M).B w₁) = 0 := by
              have hsub : M₁ + (M - M₁) = M := Nat.add_sub_cancel' (le_max_left _ _)
              have htr := htr_ι M₁ (M - M₁) w₁ hlt₁
              rw [hk₁, map_zero] at htr
              exact hι_zero_cast hsub w₁ htr.symm
            have h2 : (seq M).ι (truncFin (seq M).B w₂) = 0 := by
              have hsub : M₂ + (M - M₂) = M := Nat.add_sub_cancel' (le_max_right _ _)
              have htr := htr_ι M₂ (M - M₂) w₂ hlt₂
              rw [hk₂, map_zero] at htr
              exact hι_zero_cast hsub w₂ htr.symm
            rw [h1, h2, add_zero]
        · rintro r w₁ _ ⟨M₁, hM₁, hlt₁, hk₁⟩
          refine ⟨M₁, hM₁, fun i hi => hlt₁ i (Finsupp.support_smul hi), ?_⟩
          have hsm : truncFin (seq M₁).B (r • w₁) = r • truncFin (seq M₁).B w₁ := by ext i; simp [truncFin]
          rw [hsm, map_smul, hk₁, smul_zero]
      obtain ⟨M, hM, _, hMkill⟩ := hex_kill v hv_ker
      refine ⟨1 + (M - (n + 1)), ?_⟩
      have htr1 : tr n 1 x = (seq (n + 1)).ι (truncFin (seq (n + 1)).B v) := by
        change fStep n x = _
        rw [hf_eq_ιβ, LinearMap.comp_apply, hv_trunc]
      have htr2 := htr_ι (n + 1) (M - (n + 1)) v hv_supp
      have hsub : M = n + 1 + (M - (n + 1)) := (Nat.add_sub_cancel' hM).symm
      have hzero : tr (n + 1) (M - (n + 1)) (tr n 1 x) = 0 := by
        rw [htr1, htr2]
        exact hι_zero_cast hsub v hMkill
      have hheq := htr_add_heq n 1 (M - (n + 1)) x
      rw [hzero] at hheq
      exact hzero_of_heq (Nat.add_assoc n 1 (M - (n + 1))) _ hheq
  }⟩

private lemma f56_ml_descent (R S N : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [AddCommGroup N] [Module R N]
    [Module.Projective S (S ⊗[R] N)] (col : F56Colimit R N) :
    ∀ n : ℕ, ∃ m₁ : ℕ, 1 ≤ m₁ ∧ ∀ k : ℕ, m₁ ≤ k →
      ∃ u : (Fin (col.d (n + k)) →₀ R) →ₗ[R] (Fin (col.d (n + m₁)) →₀ R),
        u ∘ₗ col.trans n k = col.trans n m₁ := by
  classical
  let TS := Π₀ n : ℕ, (S ⊗[R] (Fin (col.d n) →₀ R))
  let ψS (n : ℕ) : (S ⊗[R] (Fin (col.d n) →₀ R)) →ₗ[S] (S ⊗[R] N) :=
    AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) (col.ψ n)
  let transS (n k : ℕ) : (S ⊗[R] (Fin (col.d n) →₀ R)) →ₗ[S] (S ⊗[R] (Fin (col.d (n + k)) →₀ R)) :=
    AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) (col.trans n k)
  let pTS : TS →ₗ[S] (S ⊗[R] N) := DFinsupp.lsum S ψS
  have hpTS_surj : Function.Surjective pTS := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y ihx ihy =>
      obtain ⟨tx, htx⟩ := ihx
      obtain ⟨ty, hty⟩ := ihy
      exact ⟨tx + ty, by rw [map_add, htx, hty]⟩
    | tmul s m =>
      obtain ⟨n, x, hx⟩ := col.hsurj m
      refine ⟨DFinsupp.single n (s ⊗ₜ[R] x), ?_⟩
      dsimp only [pTS]
      rw [f56_lsum_single]
      simp [ψS, hx]
  obtain ⟨σT, hσT⟩ := Module.projective_lifting_property pTS LinearMap.id hpTS_surj
  intro n
  let k₀ : ℕ := Finset.univ.sup fun i : Fin (col.d n) =>
    (σT (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1))).support.sup id
  let m₀ := n + k₀
  have hsupp_le : ∀ (i : Fin (col.d n)) (j : ℕ),
      j ∈ (σT (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1))).support → j ≤ m₀ := by
    intro i j hj
    have h1 : j ≤ (σT (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1))).support.sup id :=
      Finset.le_sup (f := id) hj
    have h2 : (σT (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1))).support.sup id ≤ k₀ :=
      Finset.le_sup (f := fun i' : Fin (col.d n) =>
        (σT (1 ⊗ₜ[R] col.ψ n (Finsupp.single i' 1))).support.sup id) (Finset.mem_univ i)
    omega
  let transS_le : ∀ (j : Fin (m₀ + 1)),
      (S ⊗[R] (Fin (col.d j.1) →₀ R)) →ₗ[S] (S ⊗[R] (Fin (col.d m₀) →₀ R)) := fun j =>
    cast (by have h : j.1 + (m₀ - j.1) = m₀ := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp j.2); rw [h])
      (transS j.1 (m₀ - j.1))
  have hψ_transS_le : ∀ (j : Fin (m₀ + 1)) (z : S ⊗[R] (Fin (col.d j.1) →₀ R)),
      ψS m₀ (transS_le j z) = ψS j.1 z := by
    intro j z
    have h : j.1 + (m₀ - j.1) = m₀ := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp j.2)
    have hψ_cast : ∀ {a b : ℕ} (hab : a = b)
        (f : (S ⊗[R] (Fin (col.d j.1) →₀ R)) →ₗ[S] (S ⊗[R] (Fin (col.d a) →₀ R))),
        ψS b ((cast (by rw [hab]) f : (S ⊗[R] (Fin (col.d j.1) →₀ R)) →ₗ[S] (S ⊗[R] (Fin (col.d b) →₀ R))) z) =
          ψS a (f z) := by
      intro a b hab f; subst hab; rfl
    rw [hψ_cast h (transS j.1 (m₀ - j.1))]
    clear hψ_cast
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul s x =>
      simp only [ψS, transS, AlgebraTensorModule.map_tmul, LinearMap.id_apply]
      rw [← LinearMap.comp_apply, col.hψ_trans]
  let θS : (S ⊗[R] N) →ₗ[S] (S ⊗[R] (Fin (col.d m₀) →₀ R)) :=
    ∑ j : Fin (m₀ + 1), transS_le j ∘ₗ DFinsupp.lapply j.1 ∘ₗ σT
  have hker_Δ : ∀ i : Fin (col.d n),
      ψS m₀ (θS (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1)) -
        transS n k₀ (1 ⊗ₜ[R] Finsupp.single i 1)) = 0 := by
    intro i
    rw [map_sub]
    have h1 : ψS m₀ (θS (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1))) =
        1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1) := by
      have hθ : ψS m₀ (θS (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1))) =
          ∑ j : Fin (m₀ + 1), ψS j.1 (σT (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1)) j.1) := by
        simp only [θS, LinearMap.coeFn_sum, Finset.sum_apply, map_sum, LinearMap.comp_apply,
          DFinsupp.lapply_apply]
        refine Finset.sum_congr rfl fun j _ => hψ_transS_le j _
      have hsum_eq : ∑ j : Fin (m₀ + 1), ψS j.1 (σT (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1)) j.1) =
          pTS (σT (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1))) := by
        let t := σT (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1))
        change ∑ j : Fin (m₀ + 1), ψS j.1 (t j.1) = pTS t
        conv_rhs => rw [← DFinsupp.sum_single (f := t)]
        rw [DFinsupp.sum, map_sum]
        have hsub : t.support ⊆ Finset.range (m₀ + 1) := by
          intro j hj; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (hsupp_le i j hj)
        have hterm : ∑ j ∈ t.support, pTS (DFinsupp.single j (t j)) =
            ∑ j ∈ t.support, ψS j (t j) :=
          Finset.sum_congr rfl fun j _ => f56_lsum_single ψS j (t j)
        rw [hterm, Finset.sum_subset hsub (fun j _ hj => by rw [DFinsupp.not_mem_support_iff.mp hj, map_zero])]
        exact Fin.sum_univ_eq_sum_range (fun j => ψS j (t j)) (m₀ + 1)
      rw [hθ, hsum_eq, ← LinearMap.comp_apply, hσT, LinearMap.id_apply]
    have h2 : ψS m₀ (transS n k₀ (1 ⊗ₜ[R] Finsupp.single i 1)) =
        1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1) := by
      simp only [ψS, transS, AlgebraTensorModule.map_tmul, LinearMap.id_apply]
      rw [← LinearMap.comp_apply, col.hψ_trans]
    rw [h1, h2, sub_self]
  have htransS_add_heq : ∀ (a b c : ℕ) (z : S ⊗[R] (Fin (col.d a) →₀ R)),
      HEq (transS (a + b) c (transS a b z)) (transS a (b + c) z) := by
    intro a b c z
    have hidx : a + b + c = a + (b + c) := Nat.add_assoc a b c
    have h1 : ∀ {u v : ℕ} (h : u = v) (f : (S ⊗[R] (Fin (col.d a) →₀ R)) →ₗ[S] (S ⊗[R] (Fin (col.d u) →₀ R)))
        (g : (S ⊗[R] (Fin (col.d a) →₀ R)) →ₗ[S] (S ⊗[R] (Fin (col.d v) →₀ R))),
        (∀ s x, HEq (f (s ⊗ₜ[R] x)) (g (s ⊗ₜ[R] x))) → ∀ w, HEq (f w) (g w) := by
      intro u v h f g hfg w
      subst h
      apply heq_of_eq
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul s x => exact eq_of_heq (hfg s x)
    refine h1 hidx (transS (a + b) c ∘ₗ transS a b) (transS a (b + c)) (fun s x => ?_) z
    simp only [LinearMap.comp_apply, transS, AlgebraTensorModule.map_tmul, LinearMap.id_apply]
    exact f56_apply_heq (fun k (y : Fin (col.d k) →₀ R) => s ⊗ₜ[R] y) hidx (col.trans_add_heq a b c x)
  have htransS_eq_zero_of_le : ∀ {a k l : ℕ} (hkl : k ≤ l) {z : S ⊗[R] (Fin (col.d a) →₀ R)},
      transS a k z = 0 → transS a l z = 0 := by
    intro a k l hkl z hz
    have hsub : k + (l - k) = l := Nat.add_sub_cancel' hkl
    have h1 := htransS_add_heq a k (l - k) z
    rw [hz, map_zero] at h1
    have h2 : HEq (transS a (k + (l - k)) z) (transS a l z) := by rw [hsub]
    have h3 : HEq (0 : S ⊗[R] (Fin (col.d (a + k + (l - k))) →₀ R)) (transS a l z) := h1.trans h2
    have hidx : a + k + (l - k) = a + l := by omega
    have h0 : ∀ {u v : ℕ} (h : u = v) (y : S ⊗[R] (Fin (col.d v) →₀ R)),
        HEq (0 : S ⊗[R] (Fin (col.d u) →₀ R)) y → y = 0 := by
      intro u v h y hy; subst h; exact (eq_of_heq hy).symm
    exact h0 hidx _ h3
  have hkill_i : ∀ i : Fin (col.d n), ∃ l : ℕ,
      transS m₀ l (θS (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1)) -
        transS n k₀ (1 ⊗ₜ[R] Finsupp.single i 1)) = 0 := by
    intro i
    have hex : Function.Exact (LinearMap.ker (col.ψ m₀)).subtype (col.ψ m₀) :=
      LinearMap.exact_subtype_ker_map (col.ψ m₀)
    have hker_lT : LinearMap.lTensor S (col.ψ m₀)
        (θS (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1)) -
          transS n k₀ (1 ⊗ₜ[R] Finsupp.single i 1)) = 0 := by
      rw [← f56_algMap_id_eq_lTensor]; exact hker_Δ i
    obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact S hex _).mp hker_lT
    obtain ⟨Fw, hFw⟩ := f56_exists_fin_span w
    have hex_l : ∀ r : LinearMap.ker (col.ψ m₀), ∃ l : ℕ, col.trans m₀ l r.1 = 0 :=
      fun r => col.hker_trans m₀ r.1 r.2
    let l : ℕ := Fw.sup fun r => Classical.choose (hex_l r)
    refine ⟨l, ?_⟩
    rw [← hw]
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add, map_add, ha, hb, add_zero])
      (fun s a _ ha => by
        rw [f56_lTensor_smul, map_smul, ha, smul_zero]) hFw
    rintro _ ⟨r, hrFw, rfl⟩
    simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, transS, AlgebraTensorModule.map_tmul,
      LinearMap.id_apply]
    have hl_ge : Classical.choose (hex_l r) ≤ l :=
      Finset.le_sup (f := fun r' => Classical.choose (hex_l r')) hrFw
    have htr0 : col.trans m₀ l r.1 = 0 :=
      col.trans_eq_zero_of_le hl_ge (Classical.choose_spec (hex_l r))
    rw [htr0, tmul_zero]
  let l_all : ℕ := max 1 (Finset.univ.sup fun i : Fin (col.d n) => Classical.choose (hkill_i i))
  have hl_ge1 : 1 ≤ l_all := le_max_left _ _
  have hkill_all : ∀ i : Fin (col.d n),
      transS m₀ l_all (θS (1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1))) =
        transS m₀ l_all (transS n k₀ (1 ⊗ₜ[R] Finsupp.single i 1)) := by
    intro i
    rw [← sub_eq_zero, ← map_sub]
    have hli_le : Classical.choose (hkill_i i) ≤ l_all := le_trans
      (Finset.le_sup (f := fun i' : Fin (col.d n) => Classical.choose (hkill_i i')) (Finset.mem_univ i))
      (le_max_right _ _)
    exact htransS_eq_zero_of_le hli_le (Classical.choose_spec (hkill_i i))
  refine ⟨k₀ + l_all, by omega, ?_⟩
  intro k _
  let uS_raw : (S ⊗[R] (Fin (col.d (n + k)) →₀ R)) →ₗ[S] (S ⊗[R] (Fin (col.d (m₀ + l_all)) →₀ R)) :=
    transS m₀ l_all ∘ₗ θS ∘ₗ ψS (n + k)
  let uS : (S ⊗[R] (Fin (col.d (n + k)) →₀ R)) →ₗ[S] (S ⊗[R] (Fin (col.d (n + (k₀ + l_all))) →₀ R)) :=
    cast (by rw [Nat.add_assoc]) uS_raw
  have huS : uS ∘ₗ AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) (col.trans n k) =
      AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) (col.trans n (k₀ + l_all)) := by
    apply (Finsupp.basisSingleOne.baseChange S).ext
    intro i
    simp only [LinearMap.comp_apply, Basis.baseChange_apply, Finsupp.coe_basisSingleOne]
    have h1 : uS_raw (transS n k (1 ⊗ₜ[R] Finsupp.single i 1)) =
        transS m₀ l_all (transS n k₀ (1 ⊗ₜ[R] Finsupp.single i 1)) := by
      simp only [uS_raw, LinearMap.comp_apply]
      have hψk : ψS (n + k) (transS n k (1 ⊗ₜ[R] Finsupp.single i 1)) =
          1 ⊗ₜ[R] col.ψ n (Finsupp.single i 1) := by
        simp only [ψS, transS, AlgebraTensorModule.map_tmul, LinearMap.id_apply]
        rw [← LinearMap.comp_apply, col.hψ_trans]
      rw [hψk, hkill_all i]
    have h2 : HEq (transS m₀ l_all (transS n k₀ (1 ⊗ₜ[R] Finsupp.single i 1)))
        (transS n (k₀ + l_all) (1 ⊗ₜ[R] Finsupp.single i 1)) :=
      htransS_add_heq n k₀ l_all (1 ⊗ₜ[R] Finsupp.single i 1)
    have hcast_eq : ∀ {a b : ℕ} (h : a = b)
        (f : (S ⊗[R] (Fin (col.d (n + k)) →₀ R)) →ₗ[S] (S ⊗[R] (Fin (col.d a) →₀ R)))
        (x : S ⊗[R] (Fin (col.d (n + k)) →₀ R)) (y : S ⊗[R] (Fin (col.d b) →₀ R)),
        HEq (f x) y →
          (cast (by rw [h]) f : (S ⊗[R] (Fin (col.d (n + k)) →₀ R)) →ₗ[S] (S ⊗[R] (Fin (col.d b) →₀ R))) x = y := by
      intro a b h f x y hxy; subst h; exact eq_of_heq hxy
    exact hcast_eq (Nat.add_assoc n k₀ l_all) uS_raw _ _ (h1 ▸ h2)
  exact f56_linear_eq_descent R S (col.trans n k) (col.trans n (k₀ + l_all)) uS huS

private lemma f56_projective_of_ml (R N : Type) [CommRing R] [AddCommGroup N] [Module R N]
    (col : F56Colimit R N)
    (hML : ∀ n : ℕ, ∃ m₁ : ℕ, 1 ≤ m₁ ∧ ∀ k : ℕ, m₁ ≤ k →
      ∃ u : (Fin (col.d (n + k)) →₀ R) →ₗ[R] (Fin (col.d (n + m₁)) →₀ R),
        u ∘ₗ col.trans n k = col.trans n m₁) :
    Module.Projective R N := by
  classical
  let mlStep (n : ℕ) : ℕ := Classical.choose (hML n)
  have hmlStep_ge1 : ∀ n, 1 ≤ mlStep n := fun n => (Classical.choose_spec (hML n)).1
  have hmlStep_fac : ∀ n k, mlStep n ≤ k →
      ∃ u : (Fin (col.d (n + k)) →₀ R) →ₗ[R] (Fin (col.d (n + mlStep n)) →₀ R),
        u ∘ₗ col.trans n k = col.trans n (mlStep n) :=
    fun n => (Classical.choose_spec (hML n)).2
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ prev => prev + mlStep prev)
  have hidx_succ : ∀ j, idx (j + 1) = idx j + mlStep (idx j) := fun _ => rfl
  have hidx_ge : ∀ j, j ≤ idx j := by
    intro j; induction j with
    | zero => exact le_rfl
    | succ j ih => have := hmlStep_ge1 (idx j); rw [hidx_succ]; omega
  let G (j : ℕ) := Fin (col.d (idx j)) →₀ R
  let gMap (j : ℕ) : G j →ₗ[R] G (j + 1) := col.trans (idx j) (mlStep (idx j))
  let ψG (j : ℕ) : G j →ₗ[R] N := col.ψ (idx j)
  have hψG_gMap : ∀ j, ψG (j + 1) ∘ₗ gMap j = ψG j := fun j => col.hψ_trans (idx j) (mlStep (idx j))
  have hex_u : ∀ j : ℕ, ∃ u : G (j + 2) →ₗ[R] G (j + 1), u ∘ₗ gMap (j + 1) ∘ₗ gMap j = gMap j := by
    intro j
    obtain ⟨u0, hu0⟩ := hmlStep_fac (idx j) (mlStep (idx j) + mlStep (idx (j + 1))) (Nat.le_add_right _ _)
    have hassoc : idx j + (mlStep (idx j) + mlStep (idx (j + 1))) = idx (j + 2) := by
      simp [hidx_succ, Nat.add_assoc]
    let u : G (j + 2) →ₗ[R] G (j + 1) := cast (by rw [hassoc]) u0
    refine ⟨u, ?_⟩
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply]
    have h1 : HEq (gMap (j + 1) (gMap j x))
        (col.trans (idx j) (mlStep (idx j) + mlStep (idx (j + 1))) x) :=
      col.trans_add_heq (idx j) (mlStep (idx j)) (mlStep (idx (j + 1))) x
    have h2 : u0 (col.trans (idx j) (mlStep (idx j) + mlStep (idx (j + 1))) x) = gMap j x :=
      LinearMap.congr_fun hu0 x
    have hcast_u : ∀ {a b : ℕ} (h : a = b) (f : (Fin (col.d a) →₀ R) →ₗ[R] G (j + 1))
        (y : Fin (col.d b) →₀ R) (z : Fin (col.d a) →₀ R),
        HEq y z → (cast (by rw [h]) f : (Fin (col.d b) →₀ R) →ₗ[R] G (j + 1)) y = f z := by
      intro a b h f y z hyz; subst h; rw [eq_of_heq hyz]; rfl
    exact (hcast_u hassoc u0 _ _ h1).trans h2
  let uMap (j : ℕ) : G (j + 2) →ₗ[R] G (j + 1) := Classical.choose (hex_u j)
  have huMap : ∀ j, uMap j ∘ₗ gMap (j + 1) ∘ₗ gMap j = gMap j := fun j => Classical.choose_spec (hex_u j)
  let TG := Π₀ j : ℕ, G j
  haveI : Module.Projective R TG := inferInstance
  let pG : TG →ₗ[R] N := DFinsupp.lsum R ψG
  have hpG_surj : Function.Surjective pG := by
    intro m
    obtain ⟨n, x, hx⟩ := col.hsurj m
    have hle : n ≤ idx n := hidx_ge n
    have hsub : n + (idx n - n) = idx n := Nat.add_sub_cancel' hle
    let y : G n := cast (by rw [hsub]) (col.trans n (idx n - n) x)
    refine ⟨DFinsupp.single n y, ?_⟩
    dsimp only [pG]
    rw [f56_lsum_single]
    have hψ_cast : ∀ {a b : ℕ} (h : a = b) (v : Fin (col.d a) →₀ R),
        col.ψ b (cast (by rw [h]) v) = col.ψ a v := fun h v => by subst h; rfl
    dsimp only [ψG, y]
    rw [hψ_cast hsub, ← LinearMap.comp_apply, col.hψ_trans, hx]
  let δG : TG →ₗ[R] TG :=
    DFinsupp.lsum R (fun j => DFinsupp.lsingle j - (DFinsupp.lsingle (j + 1)).comp (gMap j))
  have hδ_single : ∀ (j : ℕ) (x : G j),
      δG (DFinsupp.single j x) = DFinsupp.single j x - DFinsupp.single (j + 1) (gMap j x) := by
    intro j x
    dsimp only [δG]
    rw [f56_lsum_single]
    rfl
  have hpG_δG : pG ∘ₗ δG = 0 := by
    apply DFinsupp.lhom_ext'; intro j; apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, DFinsupp.lsingle_apply]
    rw [hδ_single, map_sub]
    dsimp only [pG]
    rw [f56_lsum_single, f56_lsum_single]
    change ψG j x - (ψG (j + 1) ∘ₗ gMap j) x = 0
    rw [hψG_gMap j, sub_self]
  let gTrans : ∀ (j k : ℕ), G j →ₗ[R] G (j + k) :=
    fun j k => Nat.rec LinearMap.id (fun t prev => gMap (j + t) ∘ₗ prev) k
  have hsingle_sub_gTrans : ∀ (j k : ℕ) (x : G j),
      DFinsupp.single j x - DFinsupp.single (j + k) (gTrans j k x) ∈ LinearMap.range δG := by
    intro j k; induction k with
    | zero => intro x; simp [gTrans]
    | succ k ih =>
      intro x
      have hδ : δG (DFinsupp.single (j + k) (gTrans j k x)) =
          DFinsupp.single (j + k) (gTrans j k x) - DFinsupp.single (j + (k + 1)) (gTrans j (k + 1) x) :=
        hδ_single (j + k) (gTrans j k x)
      have h1 : DFinsupp.single j x - DFinsupp.single (j + (k + 1)) (gTrans j (k + 1) x) =
          (DFinsupp.single j x - DFinsupp.single (j + k) (gTrans j k x)) +
          δG (DFinsupp.single (j + k) (gTrans j k x)) := by rw [hδ]; abel
      rw [h1]; exact Submodule.add_mem _ (ih x) ⟨_, rfl⟩
  have hgTrans_eq_trans : ∀ (j k : ℕ) (x : G j),
      ∃ d0 : ℕ, ∃ _ : idx j + d0 = idx (j + k),
        HEq (gTrans j k x) (col.trans (idx j) d0 x) := by
    intro j k; induction k with
    | zero => intro x; exact ⟨0, rfl, HEq.rfl⟩
    | succ k ih =>
      intro x
      obtain ⟨d0, hd0, htr⟩ := ih x
      refine ⟨d0 + mlStep (idx (j + k)), by rw [show j + (k + 1) = (j + k) + 1 from rfl, hidx_succ, ← hd0, Nat.add_assoc], ?_⟩
      change HEq (col.trans (idx (j + k)) (mlStep (idx (j + k))) (gTrans j k x))
        (col.trans (idx j) (d0 + mlStep (idx (j + k))) x)
      have h1 : HEq (col.trans (idx (j + k)) (mlStep (idx (j + k))) (gTrans j k x))
          (col.trans (idx j + d0) (mlStep (idx j + d0)) (col.trans (idx j) d0 x)) :=
        f56_apply_heq (fun m (v : Fin (col.d m) →₀ R) => col.trans m (mlStep m) v) hd0.symm htr
      have h2 : HEq (col.trans (idx j + d0) (mlStep (idx j + d0)) (col.trans (idx j) d0 x))
          (col.trans (idx j) (d0 + mlStep (idx j + d0)) x) :=
        col.trans_add_heq (idx j) d0 (mlStep (idx j + d0)) x
      have h3 : HEq (col.trans (idx j) (d0 + mlStep (idx j + d0)) x)
          (col.trans (idx j) (d0 + mlStep (idx (j + k))) x) := by rw [hd0]
      exact (h1.trans h2).trans h3
  have hker_pG_le : LinearMap.ker pG ≤ LinearMap.range δG := by
    intro z hz
    let M : ℕ := z.support.sup id
    have hz_eq : z = ∑ j ∈ z.support, DFinsupp.single j (z j) := (DFinsupp.sum_single (f := z)).symm
    let y : G M := ∑ j ∈ z.support.attach,
      cast (by have h : j.1 + (M - j.1) = M := Nat.add_sub_cancel' (Finset.le_sup (f := id) j.2); rw [h])
        (gTrans j.1 (M - j.1) (z j.1))
    have hdiff : z - DFinsupp.single M y ∈ LinearMap.range δG := by
      have h1 : z - DFinsupp.single M y =
          ∑ j ∈ z.support.attach,
            (DFinsupp.single j.1 (z j.1) -
             DFinsupp.single M (cast (by have h : j.1 + (M - j.1) = M := Nat.add_sub_cancel' (Finset.le_sup (f := id) j.2); rw [h])
               (gTrans j.1 (M - j.1) (z j.1)))) := by
        have hsy : DFinsupp.single M y =
            ∑ j ∈ z.support.attach,
              DFinsupp.single M (cast (by have h : j.1 + (M - j.1) = M := Nat.add_sub_cancel' (Finset.le_sup (f := id) j.2); rw [h])
                (gTrans j.1 (M - j.1) (z j.1))) := by
          change (DFinsupp.lsingle M : G M →ₗ[R] TG) y = _
          rw [map_sum]
          rfl
        conv_lhs => rw [hz_eq, hsy]
        rw [← Finset.sum_attach z.support (fun j => DFinsupp.single j (z j)),
          ← Finset.sum_sub_distrib]
      rw [h1]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hsub : j.1 + (M - j.1) = M := Nat.add_sub_cancel' (Finset.le_sup (f := id) j.2)
      have hcast_sing : ∀ {a b : ℕ} (h : a = b) (v : G a),
          DFinsupp.single b (cast (by rw [h]) v) = DFinsupp.single a v := by
        intro a b h v; subst h; rfl
      rw [hcast_sing hsub]
      exact hsingle_sub_gTrans j.1 (M - j.1) (z j.1)
    have hy_ker : ψG M y = 0 := by
      have hp0 : pG (z - DFinsupp.single M y) = 0 := by
        obtain ⟨w, hw⟩ := hdiff
        rw [← hw, ← LinearMap.comp_apply, hpG_δG, LinearMap.zero_apply]
      rw [map_sub, show pG z = 0 from hz, zero_sub, neg_eq_zero] at hp0
      have hpM : pG (DFinsupp.single M y) = ψG M y := f56_lsum_single ψG M y
      rwa [hpM] at hp0
    obtain ⟨k0, hk0⟩ := col.hker_trans (idx M) y hy_ker
    have hK : gTrans M k0 y = 0 := by
      obtain ⟨d0, hd0, htr⟩ := hgTrans_eq_trans M k0 y
      have hd0_ge : k0 ≤ d0 := by
        have h1 : ∀ t, idx M + t ≤ idx (M + t) := by
          intro t; induction t with
          | zero => exact le_rfl
          | succ t iht =>
            rw [show M + (t + 1) = (M + t) + 1 from rfl, hidx_succ]
            have := hmlStep_ge1 (idx (M + t)); omega
        have := h1 k0; omega
      have htr0 : col.trans (idx M) d0 y = 0 := col.trans_eq_zero_of_le hd0_ge hk0
      rw [htr0] at htr
      have h0 : ∀ {a b : ℕ} (h : a = b) (v : Fin (col.d b) →₀ R),
          HEq v (0 : Fin (col.d a) →₀ R) → v = 0 := fun h v hv => by subst h; exact eq_of_heq hv
      exact h0 hd0 _ htr
    have hsing_mem : DFinsupp.single M y ∈ LinearMap.range δG := by
      have h1 := hsingle_sub_gTrans M k0 y
      rw [hK, DFinsupp.single_zero, sub_zero] at h1
      exact h1
    have hz_eq' : z = (z - DFinsupp.single M y) + DFinsupp.single M y := by abel
    rw [hz_eq']; exact Submodule.add_mem _ hdiff hsing_mem
  let yRec : ∀ j : ℕ, G (j + 1) →ₗ[R] TG :=
    Nat.rec 0 (fun j prev => (prev - DFinsupp.lsingle (j + 1)) ∘ₗ uMap j)
  let rMap (j : ℕ) : G j →ₗ[R] TG := yRec j ∘ₗ gMap j + DFinsupp.lsingle j
  let Rmap : TG →ₗ[R] TG := DFinsupp.lsum R rMap
  have hRδ : Rmap ∘ₗ δG = LinearMap.id := by
    apply DFinsupp.lhom_ext'; intro j; apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, DFinsupp.lsingle_apply]
    rw [hδ_single, map_sub]
    dsimp only [Rmap]
    rw [f56_lsum_single, f56_lsum_single]
    have hstep : rMap (j + 1) (gMap j x) = yRec j (gMap j x) := by
      change yRec (j + 1) (gMap (j + 1) (gMap j x)) + DFinsupp.single (j + 1) (gMap j x) = yRec j (gMap j x)
      have hy : yRec (j + 1) (gMap (j + 1) (gMap j x)) =
          ((yRec j - DFinsupp.lsingle (j + 1)) : G (j + 1) →ₗ[R] TG) (uMap j (gMap (j + 1) (gMap j x))) := rfl
      rw [hy, show uMap j (gMap (j + 1) (gMap j x)) = gMap j x from LinearMap.congr_fun (huMap j) x,
        LinearMap.sub_apply, DFinsupp.lsingle_apply, sub_add_cancel]
    rw [hstep]
    change (yRec j (gMap j x) + DFinsupp.single j x) - yRec j (gMap j x) = DFinsupp.single j x
    abel
  let projN : TG →ₗ[R] TG := LinearMap.id - δG ∘ₗ Rmap
  have hker_le_projN : LinearMap.ker pG ≤ LinearMap.ker projN := by
    intro z hz
    obtain ⟨w, rfl⟩ := hker_pG_le hz
    have hw : Rmap (δG w) = w := LinearMap.congr_fun hRδ w
    change ((LinearMap.id - δG ∘ₗ Rmap) : TG →ₗ[R] TG) (δG w) = 0
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hw, sub_self]
  let sec : N →ₗ[R] TG :=
    Submodule.liftQ (LinearMap.ker pG) projN hker_le_projN ∘ₗ
      (pG.quotKerEquivOfSurjective hpG_surj).symm.toLinearMap
  refine Module.Projective.of_split sec pG ?_
  apply LinearMap.ext; intro m
  obtain ⟨t, rfl⟩ := hpG_surj m
  simp only [LinearMap.comp_apply, LinearMap.id_apply, sec, LinearEquiv.coe_toLinearMap]
  have hq : (pG.quotKerEquivOfSurjective hpG_surj).symm (pG t) = Submodule.Quotient.mk t := by
    apply (pG.quotKerEquivOfSurjective hpG_surj).injective
    rw [LinearEquiv.apply_symm_apply]; rfl
  rw [hq, Submodule.liftQ_apply]
  change pG (t - δG (Rmap t)) = pG t
  rw [map_sub, ← LinearMap.comp_apply, hpG_δG, LinearMap.zero_apply, sub_zero]

private lemma f56_countable_case (R S N : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [AddCommGroup N] [Module R N]
    [Module.Projective S (S ⊗[R] N)]
    (g : ℕ → N) (hg : Submodule.span R (Set.range g) = ⊤) :
    Module.Projective R N := by
  haveI : Module.Flat R N := f56_flat_of_baseChange R S N
  obtain ⟨rel, hrel_ker, hrel_span⟩ := f56_ker_countable R S N g hg
  obtain ⟨col⟩ := f56_exists_colimit R N g hg rel hrel_ker hrel_span
  exact f56_projective_of_ml R N col (f56_ml_descent R S N col)

private lemma f56_range_lTensor_subtype {R S M : Type} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] (N : Submodule R M) :
    LinearMap.range (AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) N.subtype) =
      N.baseChange S := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul s x =>
      simp only [AlgebraTensorModule.map_tmul, LinearMap.id_apply, Submodule.coe_subtype]
      exact Submodule.tmul_mem_baseChange_of_mem s x.2
  · rw [Submodule.baseChange, Submodule.span_le]
    rintro _ ⟨x, hxN, rfl⟩
    exact ⟨1 ⊗ₜ[R] ⟨x, hxN⟩, rfl⟩

private lemma f56_quot_projectiveS {R S M I : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [AddCommGroup M] [Module R M] [DecidableEq I]
    (P : I → Submodule S (S ⊗[R] M)) (hP_proj : ∀ i, Module.Projective S (P i))
    (eP : (⨁ i : I, P i) ≃ₗ[S] (S ⊗[R] M))
    (heP_mem_biSup : ∀ (J : Set I) (z : S ⊗[R] M),
      z ∈ (⨆ i ∈ J, P i) ↔ ∀ i : I, (eP.symm z i : S ⊗[R] M) ≠ 0 → i ∈ J)
    (heP_of : ∀ (i : I) (v : P i), eP (DirectSum.of (fun j => P j) i v) = v.1)
    {N N' : Submodule R M} (hNN' : N ≤ N')
    {J Cinf : Set I} (hCinf_disj : Disjoint J Cinf)
    (hN_base : N.baseChange S = ⨆ i ∈ J, P i)
    (hN'_base : N'.baseChange S = ⨆ i ∈ J ∪ Cinf, P i) :
    Module.Projective S (S ⊗[R] (N' ⧸ N.comap N'.subtype)) := by
  classical
  let N_in_N' : Submodule R N' := N.comap N'.subtype
  let Q_R := N' ⧸ N_in_N'
  let inc : N →ₗ[R] N' := Submodule.inclusion hNN'
  have hex_R : Function.Exact inc N_in_N'.mkQ := by
    intro x
    simp only [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range, inc, N_in_N', Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · intro hxN; exact ⟨⟨x.1, hxN⟩, rfl⟩
    · rintro ⟨⟨y, hyN⟩, rfl⟩; exact hyN
  let mkQS : (S ⊗[R] N') →ₗ[S] (S ⊗[R] Q_R) :=
    AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) N_in_N'.mkQ
  let incS : (S ⊗[R] N) →ₗ[S] (S ⊗[R] N') :=
    AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) inc
  have hmkQS_surj : Function.Surjective mkQS := by
    intro z
    obtain ⟨w, hw⟩ := LinearMap.lTensor_surjective S N_in_N'.mkQ_surjective z
    exact ⟨w, by rw [f56_algMap_id_eq_lTensor, hw]⟩
  have hex_S : ∀ w : S ⊗[R] N', mkQS w = 0 ↔ w ∈ Set.range incS := by
    intro w
    have h1 := Module.Flat.lTensor_exact S hex_R w
    simp only [f56_algMap_id_eq_lTensor, Set.mem_range]
    exact h1
  let subN'S : (S ⊗[R] N') →ₗ[S] (S ⊗[R] M) :=
    AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) N'.subtype
  have hsubN'S_inj : Function.Injective subN'S := by
    intro a b hab
    have h1 : LinearMap.lTensor S N'.subtype a = LinearMap.lTensor S N'.subtype b := by
      rwa [← f56_algMap_id_eq_lTensor, ← f56_algMap_id_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap (R := R) (M := S)
      N'.subtype Subtype.val_injective h1
  let projC : (⨁ i : I, P i) →ₗ[S] (⨁ i : Cinf, P i.1) :=
    DirectSum.toModule S I _ fun i : I =>
      if hi : i ∈ Cinf then DirectSum.lof S Cinf (fun j : Cinf => P j.1) ⟨i, hi⟩ else 0
  have hprojC_of : ∀ (i : I) (v : P i),
      projC (DFinsupp.single i v) =
        if hi : i ∈ Cinf then DirectSum.of (fun j : Cinf => P j.1) ⟨i, hi⟩ v else 0 := by
    intro i v
    change projC (DirectSum.lof S I (fun k => P k) i v) = _
    dsimp only [projC]
    rw [DirectSum.toModule_lof]
    by_cases hi : i ∈ Cinf
    · rw [dif_pos hi, dif_pos hi, DirectSum.lof_eq_of]
    · rw [dif_neg hi, dif_neg hi, LinearMap.zero_apply]
  have hprojC_apply : ∀ (d : ⨁ i : I, P i) (j : Cinf), projC d j = d j.1 := by
    intro d j
    conv_lhs => rw [← DFinsupp.sum_single (f := d)]
    rw [DFinsupp.sum, map_sum, DFinsupp.finset_sum_apply]
    by_cases hj : j.1 ∈ d.support
    · rw [Finset.sum_eq_single j.1]
      · rw [hprojC_of, dif_pos j.2]
        exact DirectSum.of_eq_same (β := fun k : Cinf => P k.1) j (d j.1)
      · intro i _ hij
        rw [hprojC_of]
        split_ifs with hi
        · rw [DirectSum.of_eq_of_ne (β := fun k : Cinf => P k.1) ⟨i, hi⟩ j _ (fun h => hij (congrArg Subtype.val h))]
        · rfl
      · intro h; exact absurd hj h
    · rw [DFinsupp.not_mem_support_iff.mp hj]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i ≠ j.1 := fun h => hj (h ▸ hi)
      rw [hprojC_of]
      split_ifs with hiC
      · rw [DirectSum.of_eq_of_ne (β := fun k : Cinf => P k.1) ⟨i, hiC⟩ j _ (fun h => hij (congrArg Subtype.val h))]
      · rfl
  let incC : (⨁ i : Cinf, P i.1) →ₗ[S] (⨁ i : I, P i) :=
    DirectSum.toModule S Cinf _ fun i : Cinf => DirectSum.lof S I (fun j => P j) i.1
  have hincC_of : ∀ (j : Cinf) (v : P j.1),
      incC (DFinsupp.single j v) = DirectSum.of (fun k : I => P k) j.1 v := by
    intro j v
    change incC (DirectSum.lof S Cinf (fun k => P k.1) j v) = _
    dsimp only [incC]
    rw [DirectSum.toModule_lof, DirectSum.lof_eq_of]
  have hprojC_incC : projC ∘ₗ incC = LinearMap.id := by
    apply DirectSum.linearMap_ext S
    intro j
    apply LinearMap.ext
    intro v
    change projC (incC (DirectSum.lof S Cinf (fun k : Cinf => P k.1) j v)) =
      DirectSum.lof S Cinf (fun k : Cinf => P k.1) j v
    dsimp only [incC, projC]
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof, dif_pos j.2]
  let Φ : (S ⊗[R] N') →ₗ[S] (⨁ i : Cinf, P i.1) := projC ∘ₗ eP.symm.toLinearMap ∘ₗ subN'S
  have hΦ_surj : Function.Surjective Φ := by
    intro d
    let z : S ⊗[R] M := eP (incC d)
    have hz_mem : z ∈ N'.baseChange S := by
      rw [hN'_base]
      have h1 : z = ∑ i ∈ d.support, (d i : S ⊗[R] M) := by
        dsimp [z]
        conv_lhs => rw [← DFinsupp.sum_single (f := d)]
        rw [DFinsupp.sum, map_sum, f56_lequiv_map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hincC_of]
        exact heP_of i.1 (d i)
      rw [h1]
      refine Submodule.sum_mem _ fun i _ =>
        le_iSup₂ (f := fun j (_ : j ∈ J ∪ Cinf) => P j) i.1 (Or.inr i.2) (d i).2
    rw [← f56_range_lTensor_subtype N'] at hz_mem
    obtain ⟨w, hw⟩ := hz_mem
    refine ⟨w, ?_⟩
    have hsubw : subN'S w = eP (incC d) := hw
    simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsubw, eP.symm_apply_apply]
    exact LinearMap.congr_fun hprojC_incC d
  have hker_eq : LinearMap.ker Φ = LinearMap.ker mkQS := by
    ext w
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hex_S w]
    constructor
    · intro hΦw
      have hw_mem : subN'S w ∈ N.baseChange S := by
        rw [hN_base, heP_mem_biSup]
        intro i hi
        have hwN' : subN'S w ∈ N'.baseChange S := by
          rw [← f56_range_lTensor_subtype N']; exact ⟨w, rfl⟩
        rw [hN'_base, heP_mem_biSup] at hwN'
        rcases hwN' i hi with hiJ | hiC
        · exact hiJ
        · exfalso
          have h0 : eP.symm (subN'S w) i = 0 := by
            have h1 := congrArg (fun d : ⨁ j : Cinf, P j.1 => d ⟨i, hiC⟩) hΦw
            simpa [Φ, hprojC_apply] using h1
          exact hi (by simp [h0])
      rw [← f56_range_lTensor_subtype N] at hw_mem
      obtain ⟨v, hv⟩ := hw_mem
      refine ⟨v, hsubN'S_inj ?_⟩
      rw [← hv]
      change (AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) N'.subtype ∘ₗ
        AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) inc) v =
        AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) N.subtype v
      rw [← AlgebraTensorModule.map_comp]; rfl
    · rintro ⟨v, rfl⟩
      have hv_mem : subN'S (incS v) ∈ N.baseChange S := by
        rw [← f56_range_lTensor_subtype N]
        refine ⟨v, ?_⟩
        change AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) N.subtype v =
          (AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) N'.subtype ∘ₗ
            AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) inc) v
        rw [← AlgebraTensorModule.map_comp]; rfl
      rw [hN_base, heP_mem_biSup] at hv_mem
      ext ⟨i, hiC⟩
      simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hprojC_apply, DFinsupp.zero_apply]
      by_cases h0 : (eP.symm (subN'S (incS v)) i : S ⊗[R] M) = 0
      · simpa using h0
      · exfalso
        exact Set.disjoint_left.mp hCinf_disj (hv_mem i h0) hiC
  let eQuot : (S ⊗[R] Q_R) ≃ₗ[S] (⨁ i : Cinf, P i.1) :=
    (mkQS.quotKerEquivOfSurjective hmkQS_surj).symm ≪≫ₗ
      (Submodule.quotEquivOfEq _ _ hker_eq.symm) ≪≫ₗ
      (Φ.quotKerEquivOfSurjective hΦ_surj)
  haveI : ∀ i : Cinf, Module.Projective S (P i.1) := fun i => hP_proj i.1
  haveI : Module.Projective S (⨁ i : Cinf, P i.1) := f56_projective_directSum
  exact Module.Projective.of_equiv eQuot.symm

private lemma f56_baseChange_mono {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] {N₁ N₂ : Submodule R M} (hle : N₁ ≤ N₂) :
    N₁.baseChange S ≤ N₂.baseChange S := by
  rw [Submodule.baseChange, Submodule.baseChange]
  exact Submodule.span_mono (Set.image_subset _ hle)

private lemma f56_baseChange_sup {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (N₁ N₂ : Submodule R M) :
    (N₁ ⊔ N₂).baseChange S = N₁.baseChange S ⊔ N₂.baseChange S := by
  apply le_antisymm
  · rw [Submodule.baseChange, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    simp only [TensorProduct.mk_apply, tmul_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.tmul_mem_baseChange_of_mem 1 hx₁))
      (Submodule.mem_sup_right (Submodule.tmul_mem_baseChange_of_mem 1 hx₂))
  · exact sup_le (f56_baseChange_mono le_sup_left) (f56_baseChange_mono le_sup_right)

private lemma f56_exists_fin_M {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (z : S ⊗[R] M) :
    ∃ F : Finset M, z ∈ (Submodule.span R (F : Set M)).baseChange S := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, Submodule.zero_mem _⟩
  | tmul s m =>
    refine ⟨{m}, Submodule.tmul_mem_baseChange_of_mem s (Submodule.subset_span (Finset.mem_singleton_self m))⟩
  | add x y ihx ihy =>
    obtain ⟨Fx, hFx⟩ := ihx
    obtain ⟨Fy, hFy⟩ := ihy
    refine ⟨Fx ∪ Fy, Submodule.add_mem _ ?_ ?_⟩
    · exact f56_baseChange_mono (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)) hFx
    · exact f56_baseChange_mono (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right)) hFy

private lemma f56_mem_biSup_iff {R S M I : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [DecidableEq I]
    (P : I → Submodule S (S ⊗[R] M)) (eP : (⨁ i : I, P i) ≃ₗ[S] (S ⊗[R] M))
    (heP_of : ∀ (i : I) (v : P i), eP (DirectSum.of (fun j => P j) i v) = v.1)
    (J : Set I) (z : S ⊗[R] M) :
    z ∈ (⨆ i ∈ J, P i) ↔ ∀ i : I, (eP.symm z i : S ⊗[R] M) ≠ 0 → i ∈ J := by
  classical
  constructor
  · intro hz
    have hle : (⨆ i ∈ J, P i) ≤
        Submodule.map eP.toLinearMap (Submodule.span S (⋃ i ∈ J, Set.range (DirectSum.of (fun i : I => P i) i))) := by
      refine iSup₂_le fun i hiJ => ?_
      intro x hx
      refine ⟨DirectSum.of (fun i : I => P i) i ⟨x, hx⟩, ?_, heP_of i ⟨x, hx⟩⟩
      exact Submodule.subset_span (Set.mem_biUnion hiJ ⟨⟨x, hx⟩, rfl⟩)
    obtain ⟨d, hd_span, rfl⟩ := hle hz
    rw [LinearEquiv.coe_toLinearMap, eP.symm_apply_apply]
    intro i hi
    by_contra hiJ
    apply hi
    have h0 : d i = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb => by simp [ha, hb])
        (fun _ _ _ ha => by rw [DirectSum.smul_apply, ha, smul_zero]) hd_span
      intro x hx
      simp only [Set.mem_iUnion, exists_prop, Set.mem_range] at hx
      rcases hx with ⟨j, hjJ, v, rfl⟩
      have hne : j ≠ i := fun h => hiJ (h ▸ hjJ)
      exact DirectSum.of_eq_of_ne (β := fun k => P k) j i v hne
    simp [h0]
  · intro hsupp
    have hz_eq : z = ∑ i ∈ (eP.symm z).support, (eP.symm z i : S ⊗[R] M) := by
      conv_lhs => rw [← eP.apply_symm_apply z]
      conv_lhs => rw [← DFinsupp.sum_single (f := eP.symm z)]
      rw [DFinsupp.sum, f56_lequiv_map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact heP_of i (eP.symm z i)
    rw [hz_eq]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hne : (eP.symm z i : S ⊗[R] M) ≠ 0 := fun h0 => (DFinsupp.mem_support_iff.mp hi) (Subtype.ext h0)
    exact le_iSup₂ (f := fun i (_ : i ∈ J) => P i) i (hsupp i hne) (eP.symm z i).2

private lemma f56_zorn_chain {R S M I : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (P : I → Submodule S (S ⊗[R] M))
    (c : Set (Set I × Set (Submodule R M)))
    (hcT : c ⊆ {st | (∀ q ∈ st.2, Module.Projective R q) ∧ sSupIndep st.2 ∧
      (sSup st.2).baseChange S = ⨆ i ∈ st.1, P i})
    (hchain : IsChain (· ≤ ·) c) :
    ∃ ub ∈ {st : Set I × Set (Submodule R M) | (∀ q ∈ st.2, Module.Projective R q) ∧ sSupIndep st.2 ∧
      (sSup st.2).baseChange S = ⨆ i ∈ st.1, P i}, ∀ z ∈ c, z ≤ ub := by
  classical
  by_cases hce : c = ∅
  · subst hce; refine ⟨(∅, ∅), ⟨by simp, sSupIndep_empty, by simp⟩, by simp⟩
  · have hne : c.Nonempty := Set.nonempty_iff_ne_empty.mpr hce
    let J : Set I := ⋃ z ∈ c, z.1
    let Q : Set (Submodule R M) := ⋃ z ∈ c, z.2
    refine ⟨(J, Q), ⟨?_, ?_, ?_⟩, fun z hzc => ⟨Set.subset_biUnion_of_mem hzc, Set.subset_biUnion_of_mem hzc⟩⟩
    · intro q hq
      simp only [Q, Set.mem_iUnion, exists_prop] at hq
      rcases hq with ⟨z, hzc, hqz⟩; exact (hcT hzc).1 q hqz
    · rw [sSupIndep_iff_finite]
      intro t ht
      have hex : ∃ z ∈ c, (t : Set (Submodule R M)) ⊆ z.2 := by
        induction t using Finset.induction_on with
        | empty => obtain ⟨z, hzc⟩ := hne; exact ⟨z, hzc, by simp⟩
        | @insert q s _ ih =>
          rw [Finset.coe_insert, Set.insert_subset_iff] at ht
          obtain ⟨z₁, hz₁c, hs₁⟩ := ih ht.2
          have hqQ := ht.1; simp only [Q, Set.mem_iUnion, exists_prop] at hqQ
          rcases hqQ with ⟨z₂, hz₂c, hqz₂⟩
          rcases hchain.total hz₁c hz₂c with h12 | h21
          · exact ⟨z₂, hz₂c, by rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨hqz₂, hs₁.trans h12.2⟩⟩
          · exact ⟨z₁, hz₁c, by rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨h21.2 hqz₂, hs₁⟩⟩
      obtain ⟨z, hzc, htz⟩ := hex; exact (hcT hzc).2.1.mono htz
    · apply le_antisymm
      · rw [Submodule.baseChange, Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hsSup_eq : sSup Q = ⨆ z ∈ c, sSup z.2 := by simp only [Q, sSup_iUnion]
        rw [hsSup_eq] at hx
        have hne_c : Nonempty c := hne.to_subtype
        rw [iSup_subtype'] at hx
        obtain ⟨⟨z, hzc⟩, hxz⟩ := (Submodule.mem_iSup_of_directed (fun z : c => sSup z.1.2)
          (fun a b => by
            rcases hchain.total a.2 b.2 with h12 | h21
            · exact ⟨b, sSup_le_sSup h12.2, le_rfl⟩
            · exact ⟨a, le_rfl, sSup_le_sSup h21.2⟩)).mp hx
        have hmem : (1 : S) ⊗ₜ[R] x ∈ (sSup z.2).baseChange S :=
          Submodule.tmul_mem_baseChange_of_mem 1 hxz
        rw [(hcT hzc).2.2] at hmem
        exact (biSup_mono (f := fun i => P i) (Set.subset_biUnion_of_mem hzc) :
          (⨆ i ∈ z.1, P i) ≤ ⨆ i ∈ J, P i) hmem
      · refine iSup₂_le fun i hiJ => ?_
        simp only [J, Set.mem_iUnion, exists_prop] at hiJ
        rcases hiJ with ⟨z, hzc, hiz⟩
        have hle1 : P i ≤ ⨆ i' ∈ z.1, P i' := le_iSup₂ (f := fun i' (_ : i' ∈ z.1) => P i') i hiz
        rw [← (hcT hzc).2.2] at hle1
        exact hle1.trans (f56_baseChange_mono (sSup_le_sSup (Set.subset_biUnion_of_mem hzc)))

/--
Let \( R \to S \) be a faithfully flat ring map. Let \( M \) be an \( R \)-module.
If the \( S \)-module \( S \otimes_{R} M \) is projective, then \( M \) is projective.
-/
theorem projective_of_faithfullyFlat_base_change (R S M : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [AddCommGroup M] [Module R M]
    [Module.Projective S (TensorProduct R S M)] : Module.Projective R M := by
  classical
  obtain ⟨QS, hQS_prop, hQS_ind, hQS_top⟩ := f56_kaplansky S (S ⊗[R] M)
  let I := QS
  let P : I → Submodule S (S ⊗[R] M) := fun i => i.1
  have hP_proj : ∀ i : I, Module.Projective S (P i) := fun i => (hQS_prop i.1 i.2).1
  have hP_count : ∀ i : I, ∃ c : Set (S ⊗[R] M), c.Countable ∧ Submodule.span S c = P i :=
    fun i => (hQS_prop i.1 i.2).2
  have hP_ind : iSupIndep P := (sSupIndep_iff QS).mp hQS_ind
  have hP_top : (⨆ i : I, P i) = ⊤ := by rw [← sSup_eq_iSup']; exact hQS_top
  have hP_int : DirectSum.IsInternal P :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hP_ind hP_top
  let eP : (⨁ i : I, P i) ≃ₗ[S] (S ⊗[R] M) :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hP_int
  have heP_of : ∀ (i : I) (v : P i), eP (DirectSum.of (fun j => P j) i v) = v.1 := fun i v => by
    simp [eP]
  have heP_mem_biSup : ∀ (J : Set I) (z : S ⊗[R] M),
      z ∈ (⨆ i ∈ J, P i) ↔ ∀ i : I, (eP.symm z i : S ⊗[R] M) ≠ 0 → i ∈ J :=
    f56_mem_biSup_iff P eP heP_of
  let T : Set (Set I × Set (Submodule R M)) :=
    {st | (∀ q ∈ st.2, Module.Projective R q) ∧
          sSupIndep st.2 ∧
          (sSup st.2).baseChange S = ⨆ i ∈ st.1, P i}
  obtain ⟨⟨J, Q⟩, hJQ_mem, hJQ_max⟩ := zorn_le₀ T (f56_zorn_chain P)
  have hQ_top : sSup Q = ⊤ := by
    by_contra hne_top
    have hex_x : ∃ x : M, x ∉ sSup Q := by
      by_contra hall; push_neg at hall; exact hne_top (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨x₀, hx₀⟩ := hex_x
    let N : Submodule R M := sSup Q
    let genP (i : I) : Set (S ⊗[R] M) := Classical.choose (hP_count i)
    have hgenP_count : ∀ i : I, (genP i).Countable := fun i => (Classical.choose_spec (hP_count i)).1
    have hgenP_span : ∀ i : I, Submodule.span S (genP i) = P i := fun i => (Classical.choose_spec (hP_count i)).2
    let finM (z : S ⊗[R] M) : Finset M := Classical.choose (f56_exists_fin_M z)
    have hfinM : ∀ z : S ⊗[R] M, z ∈ (Submodule.span R (finM z : Set M)).baseChange S :=
      fun z => Classical.choose_spec (f56_exists_fin_M z)
    let stepC (K : Set M) : Set I := (⋃ y ∈ K, ((eP.symm (1 ⊗ₜ[R] y)).support : Set I)) \ J
    let stepK (C : Set I) : Set M := ⋃ i ∈ C, ⋃ z ∈ genP i, (finM z : Set M)
    let KC : ℕ → Set M × Set I :=
      Nat.rec ({x₀}, ∅) (fun _ prev =>
        let C' := prev.2 ∪ stepC prev.1
        (prev.1 ∪ stepK C', C'))
    have hKC_count : ∀ n, (KC n).1.Countable ∧ (KC n).2.Countable := by
      intro n; induction n with
      | zero => exact ⟨Set.countable_singleton x₀, Set.countable_empty⟩
      | succ n ih =>
        have hC' : ((KC n).2 ∪ stepC (KC n).1).Countable :=
          ih.2.union ((ih.1.biUnion fun _ _ => Finset.countable_toSet _).mono Set.diff_subset)
        have hK' : ((KC n).1 ∪ stepK ((KC n).2 ∪ stepC (KC n).1)).Countable :=
          ih.1.union (hC'.biUnion fun i _ => (hgenP_count i).biUnion fun _ _ => Finset.countable_toSet _)
        exact ⟨hK', hC'⟩
    let Kinf : Set M := ⋃ n, (KC n).1
    let Cinf : Set I := ⋃ n, (KC n).2
    have hKinf_count : Kinf.Countable := Set.countable_iUnion fun n => (hKC_count n).1
    have hx₀K : x₀ ∈ Kinf := Set.mem_iUnion.mpr ⟨0, Set.mem_singleton x₀⟩
    have hCinf_disj : Disjoint J Cinf := by
      rw [Set.disjoint_right]
      intro i hiC hiJ
      rcases Set.mem_iUnion.mp hiC with ⟨n, hin⟩
      induction n with
      | zero => exact hin
      | succ n ih => rcases hin with hin | hin; exact ih hin; exact hin.2 hiJ
    let J' : Set I := J ∪ Cinf
    let N' : Submodule R M := N ⊔ Submodule.span R Kinf
    have hNN' : N ≤ N' := le_sup_left
    have hN'_base : N'.baseChange S = ⨆ i ∈ J', P i := by
      rw [f56_baseChange_sup, hJQ_mem.2.2]
      apply le_antisymm
      · refine sup_le (biSup_mono Set.subset_union_left) ?_
        rw [Submodule.baseChange_span, Submodule.span_le]
        rintro _ ⟨y, hyK, rfl⟩
        rw [SetLike.mem_coe, heP_mem_biSup]
        simp only [TensorProduct.mk_apply]
        intro i hi
        by_cases hiJ : i ∈ J
        · exact Or.inl hiJ
        · right
          rcases Set.mem_iUnion.mp hyK with ⟨n, hyn⟩
          refine Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨?_, hiJ⟩⟩
          refine Set.mem_biUnion hyn ?_
          rw [Finset.mem_coe, DFinsupp.mem_support_iff]
          exact fun h0 => hi (by simp [h0])
      · refine iSup₂_le fun i hiJ' => ?_
        rcases hiJ' with hiJ | hiC
        · exact le_trans (le_iSup₂ (f := fun i' (_ : i' ∈ J) => P i') i hiJ) le_sup_left
        · rw [← hgenP_span i, Submodule.span_le]
          intro z hz
          rcases Set.mem_iUnion.mp hiC with ⟨n, hin⟩
          have hfin_sub : (finM z : Set M) ⊆ Kinf := fun m hm =>
            Set.mem_iUnion.mpr ⟨n + 1, Or.inr (Set.mem_biUnion (Or.inl hin) (Set.mem_biUnion hz hm))⟩
          exact Submodule.mem_sup_right (f56_baseChange_mono (Submodule.span_mono hfin_sub) (hfinM z))
    let N_in_N' : Submodule R N' := N.comap N'.subtype
    let Q_R := N' ⧸ N_in_N'
    haveI hQR_projS : Module.Projective S (S ⊗[R] Q_R) :=
      f56_quot_projectiveS P hP_proj eP heP_mem_biSup heP_of hNN' hCinf_disj hJQ_mem.2.2 hN'_base
    obtain ⟨gK, hgK⟩ := hKinf_count.exists_eq_range ⟨x₀, hx₀K⟩
    let gQ : ℕ → Q_R := fun n =>
      N_in_N'.mkQ ⟨gK n, Submodule.mem_sup_right (Submodule.subset_span (hgK ▸ Set.mem_range_self n))⟩
    have hgQ_span : Submodule.span R (Set.range gQ) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro q
      obtain ⟨⟨x, hxN'⟩, rfl⟩ := N_in_N'.mkQ_surjective q
      rcases Submodule.mem_sup.mp hxN' with ⟨xN, hxN, xK, hxK, rfl⟩
      have hmkN : N_in_N'.mkQ ⟨xN, Submodule.mem_sup_left hxN⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero N_in_N').mpr hxN
      have hsplit : (⟨xN + xK, hxN'⟩ : N') = ⟨xN, Submodule.mem_sup_left hxN⟩ + ⟨xK, Submodule.mem_sup_right hxK⟩ := rfl
      rw [hsplit, map_add, hmkN, zero_add]
      refine Submodule.span_induction ?_
        (by change N_in_N'.mkQ 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b ha hb iha ihb => by
          have : (⟨a + b, Submodule.mem_sup_right (Submodule.add_mem _ ha hb)⟩ : N') =
              ⟨a, Submodule.mem_sup_right ha⟩ + ⟨b, Submodule.mem_sup_right hb⟩ := rfl
          rw [this, map_add]; exact Submodule.add_mem _ iha ihb)
        (fun r a ha iha => by
          have : (⟨r • a, Submodule.mem_sup_right (Submodule.smul_mem _ r ha)⟩ : N') =
              r • ⟨a, Submodule.mem_sup_right ha⟩ := rfl
          rw [this, map_smul]; exact Submodule.smul_mem _ r iha) hxK
      intro y hyK; rw [hgK] at hyK; rcases hyK with ⟨n, rfl⟩; exact Submodule.subset_span ⟨n, rfl⟩
    haveI hQR_projR : Module.Projective R Q_R := f56_countable_case R S Q_R gQ hgQ_span
    obtain ⟨secQ, hsecQ⟩ := Module.projective_lifting_property N_in_N'.mkQ LinearMap.id N_in_N'.mkQ_surjective
    let ιQ : Q_R →ₗ[R] M := N'.subtype ∘ₗ secQ
    have hιQ_inj : Function.Injective ιQ := by
      intro a b hab
      have h1 : secQ a = secQ b := Subtype.val_injective hab
      have h2 := congrArg N_in_N'.mkQ h1
      have ha : N_in_N'.mkQ (secQ a) = a := LinearMap.congr_fun hsecQ a
      have hb : N_in_N'.mkQ (secQ b) = b := LinearMap.congr_fun hsecQ b
      rwa [ha, hb] at h2
    let Q_new : Submodule R M := LinearMap.range ιQ
    have hQnew_proj : Module.Projective R Q_new :=
      Module.Projective.of_equiv (LinearEquiv.ofInjective ιQ hιQ_inj)
    have hdisj : Disjoint Q_new N := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨q, rfl⟩ hxN
      have hq0 : q = 0 := by
        have h1 : N_in_N'.mkQ (secQ q) = 0 := (Submodule.Quotient.mk_eq_zero N_in_N').mpr hxN
        rwa [← LinearMap.comp_apply, hsecQ, LinearMap.id_apply] at h1
      simp [hq0]
    have hsup : Q_new ⊔ N = N' := by
      apply le_antisymm
      · refine sup_le ?_ hNN'; rintro _ ⟨q, rfl⟩; exact (secQ q).2
      · intro x hxN'
        let q := N_in_N'.mkQ ⟨x, hxN'⟩
        let d : N' := ⟨x, hxN'⟩ - secQ q
        have hdN : d.1 ∈ N := by
          change d ∈ N_in_N'
          rw [← Submodule.Quotient.mk_eq_zero N_in_N', ← N_in_N'.mkQ_apply, map_sub,
            ← LinearMap.comp_apply, hsecQ, LinearMap.id_apply, sub_self]
        rw [Submodule.mem_sup]; refine ⟨ιQ q, ⟨q, rfl⟩, d.1, hdN, by dsimp [ιQ, d]; abel⟩
    have hQnew_ne_bot : Q_new ≠ ⊥ := by
      intro hbot
      rw [hbot, bot_sup_eq] at hsup
      have hx₀N' : x₀ ∈ N' := Submodule.mem_sup_right (Submodule.subset_span hx₀K)
      rw [← hsup] at hx₀N'
      exact hx₀ hx₀N'
    have hQnew_nmem : Q_new ∉ Q := by
      intro hmem
      exact hQnew_ne_bot (disjoint_self.mp (hdisj.mono_right (le_sSup hmem)))
    have hmem' : (J', insert Q_new Q) ∈ T := by
      refine ⟨?_, f56_sSupIndep_insert hJQ_mem.2.1 hdisj hQnew_nmem, ?_⟩
      · rintro q (rfl | hq); exact hQnew_proj; exact hJQ_mem.1 q hq
      · rw [sSup_insert, hsup, hN'_base]
    exact hQnew_nmem ((hJQ_max hmem' ⟨Set.subset_union_left, Set.subset_insert _ _⟩).2 (Set.mem_insert Q_new Q))
  exact f56_projective_of_sSupIndep hJQ_mem.1 hJQ_mem.2.1 hQ_top
