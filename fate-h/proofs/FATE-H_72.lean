import Mathlib

/-- Let $A$ be a ring such that for each maximal ideal $\mathfrak{m}$ of $A$, the local ring
$A_{\mathfrak{m}}$ is Noetherian; and for each $x \neq 0$ in $A$, the set of maximal ideals of $A$
which contain $x$ is finite. Show that $A$ is Noetherian.-/
theorem isNoetherianRing_of_finite_isMaximal_and_mem {A : Type} [CommRing A]
    (h_local : ∀ (m : Ideal A), [m.IsMaximal] → IsNoetherianRing (Localization.AtPrime m))
    (h_finite : ∀ x : A, x ≠ 0 → Set.Finite {m : Ideal A | m.IsMaximal ∧ x ∈ m}) :
    IsNoetherianRing A := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hI : I = ⊥
  · subst hI
    exact Submodule.fg_bot
  · obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hI (le_antisymm (fun a ha => Ideal.mem_bot.mpr (h a ha)) bot_le)
    let S : Set (Ideal A) := {m : Ideal A | m.IsMaximal ∧ x ∈ m}
    have hSfin : S.Finite := h_finite x hx0
    let Sfin : Finset (Ideal A) := hSfin.toFinset
    have hgen : ∀ m : Sfin,
        ∃ T : Finset A, (↑T : Set A) ⊆ (I : Set A) ∧
          haveI : m.1.IsPrime := (hSfin.mem_toFinset.mp m.2).1.isPrime
          Ideal.map (algebraMap A (Localization.AtPrime m.1)) I =
          Ideal.map (algebraMap A (Localization.AtPrime m.1)) (Ideal.span (T : Set A)) := by
      intro ⟨m, hm⟩
      have hmS : m.IsMaximal ∧ x ∈ m := hSfin.mem_toFinset.mp hm
      haveI : m.IsMaximal := hmS.1
      haveI : m.IsPrime := hmS.1.isPrime
      haveI : IsNoetherianRing (Localization.AtPrime m) := h_local m
      let f := algebraMap A (Localization.AtPrime m)
      have hfg : (Ideal.map f I).FG := (isNoetherianRing_iff_ideal_fg _).mp inferInstance _
      rcases hfg with ⟨G, hG⟩
      have hG_mem : ∀ g ∈ G, ∃ a ∈ I, ∃ s : m.primeCompl, f a = f s * g := by
        intro g hg
        have hg' : g ∈ Ideal.map f I := hG ▸ Ideal.subset_span hg
        rw [IsLocalization.mem_map_algebraMap_iff m.primeCompl] at hg'
        rcases hg' with ⟨⟨⟨a, ha⟩, s⟩, hgs⟩
        refine ⟨a, ha, s, ?_⟩
        simpa [f, mul_comm] using hgs.symm
      choose a haI s hs using fun g : G => hG_mem g.1 g.2
      let T : Finset A := G.attach.image a
      refine ⟨T, ?_, le_antisymm ?_ (Ideal.map_mono (Ideal.span_le.mpr ?_))⟩
      · intro y hy
        simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and] at hy
        rcases hy with ⟨g, rfl⟩
        exact haI g
      · change Ideal.map f I ≤ Ideal.map f (Ideal.span (T : Set A))
        rw [← hG, Ideal.span_le]
        intro g hg
        have hunit : IsUnit (f (s ⟨g, hg⟩)) := IsLocalization.map_units _ (s ⟨g, hg⟩)
        rcases hunit with ⟨u, hu⟩
        have hmem : f (a ⟨g, hg⟩) ∈ Ideal.map f (Ideal.span (T : Set A)) := by
          apply Ideal.mem_map_of_mem
          apply Ideal.subset_span
          simp only [T, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and]
          exact ⟨⟨g, hg⟩, rfl⟩
        have hmul : (↑u⁻¹ : Localization.AtPrime m) * f (a ⟨g, hg⟩) ∈ Ideal.map f (Ideal.span (T : Set A)) :=
          Ideal.mul_mem_left _ _ hmem
        have hEq : (↑u⁻¹ : Localization.AtPrime m) * f (a ⟨g, hg⟩) = g := by
          rw [hs ⟨g, hg⟩, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
        rwa [hEq] at hmul
      · intro y hy
        simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and] at hy
        rcases hy with ⟨g, rfl⟩
        exact haI g
    choose T hTI hTmap using hgen
    let U : Finset A := insert x (Sfin.attach.biUnion T)
    refine ⟨U, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro y hy
      simp only [U, Finset.coe_insert, Finset.coe_biUnion, Set.mem_insert_iff, Set.mem_iUnion,
        Finset.mem_coe, Finset.mem_attach, true_and] at hy
      rcases hy with rfl | ⟨m, _, hmy⟩
      · exact hxI
      · exact hTI m hmy
    · intro y hy
      set J := Ideal.span (U : Set A)
      let K : Ideal A := J.colon (Ideal.span {y})
      suffices hK : K = ⊤ by
        have h1 : (1 : A) ∈ K := hK ▸ Submodule.mem_top
        rw [Ideal.mem_colon_singleton] at h1
        simpa using h1
      by_contra hK
      obtain ⟨m, hmMax, hKm⟩ := Ideal.exists_le_maximal K hK
      have hxK : x ∈ K := by
        rw [Ideal.mem_colon_singleton]
        exact Ideal.mul_mem_right y J (Ideal.subset_span (by simp [U]))
      have hxm : x ∈ m := hKm hxK
      have hmSfin : m ∈ Sfin := hSfin.mem_toFinset.mpr ⟨hmMax, hxm⟩
      haveI : m.IsMaximal := hmMax
      let f := algebraMap A (Localization.AtPrime m)
      have hTJ : Ideal.span (T ⟨m, hmSfin⟩ : Set A) ≤ J := by
        apply Ideal.span_mono
        intro z hz
        simp only [U, Finset.coe_insert, Finset.coe_biUnion, Set.mem_insert_iff, Set.mem_iUnion,
          Finset.mem_coe, Finset.mem_attach, true_and]
        exact Or.inr ⟨⟨m, hmSfin⟩, trivial, hz⟩
      have hy_map : f y ∈ Ideal.map f J := by
        have hy1 : f y ∈ Ideal.map f I := Ideal.mem_map_of_mem f hy
        rw [hTmap ⟨m, hmSfin⟩] at hy1
        exact Ideal.map_mono hTJ hy1
      rw [IsLocalization.mem_map_algebraMap_iff m.primeCompl] at hy_map
      rcases hy_map with ⟨⟨⟨j, hj⟩, s⟩, hjs⟩
      have hjs' : f (s.1 * y) = f j := by
        rw [map_mul]
        simpa [f, mul_comm] using hjs
      rw [IsLocalization.eq_iff_exists m.primeCompl] at hjs'
      rcases hjs' with ⟨t, ht⟩
      have hts_mem : (t.1 * s.1) * y ∈ J := by
        have h1 : t.1 * (s.1 * y) = t.1 * j := ht
        rw [mul_assoc, h1]
        exact Ideal.mul_mem_left J t.1 hj
      have hts_K : t.1 * s.1 ∈ K := by
        rw [Ideal.mem_colon_singleton]
        exact hts_mem
      have hts_m : t.1 * s.1 ∈ m := hKm hts_K
      have hts_not_m : t.1 * s.1 ∈ m.primeCompl := m.primeCompl.mul_mem t.2 s.2
      exact hts_not_m hts_m
