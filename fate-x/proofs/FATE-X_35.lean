import Mathlib

/-- Maximal non-finitely-generated ideal is prime. -/
private lemma prime_of_maximal_not_fg {R : Type*} [CommRing R] (I : Ideal R)
    (hI : ¬ I.FG) (hmax : ∀ J : Ideal R, I < J → J.FG) : I.IsPrime := by
  classical
  refine ⟨?_, ?_⟩
  · intro htop
    apply hI
    rw [htop]
    refine ⟨{1}, ?_⟩
    simp
  · intro a b hab
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨ha, hb⟩
    -- J1 = I ⊔ Ideal.span {a} is strictly larger than I, hence FG
    have hlt1 : I < I ⊔ Ideal.span {a} := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      apply ha
      rw [heq]
      exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton a))
    have hfg1 : (I ⊔ Ideal.span {a}).FG := hmax _ hlt1
    -- J2 = I.colon (Ideal.span {a}) is strictly larger than I, hence FG
    let J2 : Ideal R := I.colon (Ideal.span {a})
    have hle2 : I ≤ J2 := by
      intro x hx
      rw [Ideal.mem_colon_singleton]
      exact I.mul_mem_right a hx
    have hlt2 : I < J2 := by
      refine lt_of_le_of_ne hle2 ?_
      intro heq
      apply hb
      rw [heq]
      rw [Ideal.mem_colon_singleton]
      simpa [mul_comm] using hab
    have hfg2 : J2.FG := hmax _ hlt2
    -- Extract finite generators of J1 and J2
    rcases hfg1 with ⟨s1, hs1⟩
    rcases hfg2 with ⟨s2, hs2⟩
    -- Every x ∈ s1 can be written as i + r * a with i ∈ I
    have hdecomp : ∀ x ∈ s1, ∃ i ∈ I, ∃ r : R, x = i + r * a := by
      intro x hx
      have hx' : x ∈ I ⊔ Ideal.span {a} := by
        rw [← hs1]
        exact Ideal.subset_span hx
      rw [Submodule.mem_sup] at hx'
      rcases hx' with ⟨i, hi, y, hy, rfl⟩
      rw [Ideal.mem_span_singleton] at hy
      rcases hy with ⟨r, rfl⟩
      exact ⟨i, hi, r, by ring⟩
    choose f hfI g hfg_eq using hdecomp
    let T1 : Finset R := s1.attach.image (fun x => f x.1 x.2)
    let T2 : Finset R := s2.image (fun y => y * a)
    have hT1_sub : (T1 : Set R) ⊆ I := by
      intro x hx
      simp only [T1, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and, Subtype.exists] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact hfI y hy
    have hT2_sub : (T2 : Set R) ⊆ I := by
      intro x hx
      simp only [T2, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hyJ2 : y ∈ J2 := by
        rw [← hs2]
        exact Ideal.subset_span hy
      exact (Ideal.mem_colon_singleton).mp hyJ2
    have hs1_le : I ⊔ Ideal.span {a} ≤ Ideal.span (T1 : Set R) ⊔ Ideal.span {a} := by
      rw [← hs1, Ideal.span_le]
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_sup]
      refine ⟨f x hx, ?_, g x hx * a, ?_, (hfg_eq x hx).symm⟩
      · apply Ideal.subset_span
        simp only [T1, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
          true_and, Subtype.exists]
        exact ⟨x, hx, rfl⟩
      · rw [Ideal.mem_span_singleton]
        exact ⟨g x hx, mul_comm _ _⟩
    have hmul_T2 : ∀ c ∈ J2, c * a ∈ Ideal.span (T2 : Set R) := by
      intro c hc
      rw [← hs2] at hc
      refine Submodule.span_induction (p := fun c _ => c * a ∈ Ideal.span (T2 : Set R)) ?_ ?_ ?_ ?_ hc
      · intro y hy
        apply Ideal.subset_span
        simp only [T2, Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨y, hy, rfl⟩
      · simp
      · intro x y _ _ hx hy
        rw [add_mul]
        exact Ideal.add_mem _ hx hy
      · intro r x _ hx
        rw [smul_eq_mul, mul_assoc]
        exact Ideal.mul_mem_left _ r hx
    -- Now show I = Ideal.span (T1 ∪ T2)
    apply hI
    refine ⟨T1 ∪ T2, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le, Finset.coe_union]
      exact Set.union_subset hT1_sub hT2_sub
    · intro z hz
      have hz' : z ∈ Ideal.span (T1 : Set R) ⊔ Ideal.span {a} :=
        hs1_le (Ideal.mem_sup_left hz)
      rw [Submodule.mem_sup] at hz'
      rcases hz' with ⟨u, hu, v, hv, rfl⟩
      rw [Ideal.mem_span_singleton] at hv
      rcases hv with ⟨c, rfl⟩
      have huI : u ∈ I := (Ideal.span_le.mpr hT1_sub) hu
      have hcaI : c * a ∈ I := by
        have hsub : u + a * c - u ∈ I := I.sub_mem hz huI
        simpa [mul_comm] using hsub
      have hcJ2 : c ∈ J2 := (Ideal.mem_colon_singleton).mpr hcaI
      have hca_span : a * c ∈ Ideal.span ((T1 ∪ T2 : Finset R) : Set R) := by
        rw [mul_comm]
        exact Ideal.span_mono (by simp [Finset.coe_union]) (hmul_T2 c hcJ2)
      have hu_span : u ∈ Ideal.span ((T1 ∪ T2 : Finset R) : Set R) :=
        Ideal.span_mono (by simp [Finset.coe_union]) hu
      exact Ideal.add_mem _ hu_span hca_span

/-- Union of a nonempty chain of non-FG ideals is a non-FG ideal upper bound. -/
private lemma exists_upper_bound_chain {R : Type*} [CommRing R]
    (c : Set (Ideal R)) (hne : c.Nonempty) (hchain : IsChain (· ≤ ·) c)
    (hnfg : ∀ I ∈ c, ¬ I.FG) :
    ∃ J : Ideal R, (¬ J.FG) ∧ ∀ I ∈ c, I ≤ J := by
  classical
  refine ⟨sSup c, ?_, fun I hI => le_sSup hI⟩
  intro hfg
  rcases hfg with ⟨s, hs⟩
  have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
  have hmem_sSup : ∀ x ∈ s, ∃ I ∈ c, x ∈ I := by
    intro x hx
    have hx' : x ∈ sSup c := by
      rw [← hs]
      exact Ideal.subset_span hx
    exact (Submodule.mem_sSup_of_directed hne hdir).mp hx'
  have hex : ∀ t : Finset R, (∀ x ∈ t, ∃ I ∈ c, x ∈ I) → ∃ I ∈ c, (t : Set R) ⊆ I := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      rcases hne with ⟨I₀, hI₀⟩
      exact ⟨I₀, hI₀, by simp⟩
    | @insert a t _ ih =>
      intro hmem
      have hmem_t : ∀ x ∈ t, ∃ I ∈ c, x ∈ I := fun x hx =>
        hmem x (Finset.mem_insert_of_mem hx)
      rcases ih hmem_t with ⟨It, hItc, hIt⟩
      rcases hmem a (Finset.mem_insert_self a t) with ⟨Ia, hIac, hIa⟩
      rcases hchain.total hIac hItc with hle | hle
      · refine ⟨It, hItc, ?_⟩
        intro x hx
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
        rcases hx with rfl | hxt
        · exact hle hIa
        · exact hIt hxt
      · refine ⟨Ia, hIac, ?_⟩
        intro x hx
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
        rcases hx with rfl | hxt
        · exact hIa
        · exact hle (hIt hxt)
  rcases hex s hmem_sSup with ⟨I, hIc, hsub⟩
  have hle : sSup c ≤ I := by
    rw [← hs, Ideal.span_le]
    exact hsub
  have heq : I = sSup c := le_antisymm (le_sSup hIc) hle
  exact hnfg I hIc (heq ▸ ⟨s, hs⟩)

/--
A commutative ring whose prime ideals are finitely generated is Noetherian. -/
theorem noetherian_of_prime_ideals_fg (R : Type) [CommRing R]
    (h_fg : ∀ (p : Ideal R), p.IsPrime → p.FG) : IsNoetherianRing R := by
  classical
  by_contra hN
  rw [isNoetherianRing_iff_ideal_fg] at hN
  push_neg at hN
  obtain ⟨I₀, hI₀⟩ := hN
  obtain ⟨I, hImax⟩ := zorn_le₀ {I : Ideal R | ¬ I.FG} (by
    intro c hc hchain
    by_cases hne : c.Nonempty
    · obtain ⟨J, hJ, hle⟩ := exists_upper_bound_chain c hne hchain (fun I hI => hc hI)
      exact ⟨J, hJ, hle⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨I₀, hI₀, by simp [hne]⟩)
  have hInfg : ¬ I.FG := hImax.prop
  have hIprime : I.IsPrime := by
    refine prime_of_maximal_not_fg I hInfg ?_
    intro J hIJ
    by_contra hJ
    have hle := hImax.le_of_ge hJ hIJ.le
    exact (not_le_of_gt hIJ) hle
  exact hInfg (h_fg I hIprime)
