import Mathlib

private lemma exists_common_transversal_finite
    {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    ∃ S : Set G, Subgroup.IsComplement S H ∧ Subgroup.IsComplement H S := by
  classical
  let L := G ⧸ H
  let R := Quotient (QuotientGroup.rightRel H)
  let mkL : G → L := QuotientGroup.mk
  let mkR : G → R := Quotient.mk (QuotientGroup.rightRel H)
  let t : L → Finset R := fun l => Finset.univ.filter (fun r => ∃ g : G, mkL g = l ∧ mkR g = r)
  have hHall : ∀ s : Finset L, s.card ≤ (s.biUnion t).card := by
    intro s
    let u : Finset R := s.biUnion t
    let A : Finset G := Finset.univ.filter (fun g => mkL g ∈ s)
    let B : Finset G := Finset.univ.filter (fun g => mkR g ∈ u)
    have hAB : A ⊆ B := by
      intro g hg
      have hgs : mkL g ∈ s := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨mkL g, hgs, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, rfl, rfl⟩
    have hLfiber : ∀ l ∈ s, (A.filter (fun g => mkL g = l)).card = Fintype.card H := by
      intro l hl
      refine Quotient.inductionOn' l (fun x hl => ?_) hl
      have hset : A.filter (fun g => mkL g = mkL x) =
          Finset.univ.image (fun h : H => x * (h : G)) := by
        ext g
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨_, hgx⟩
          have hmem : x⁻¹ * g ∈ H := (QuotientGroup.eq).mp hgx.symm
          exact ⟨⟨x⁻¹ * g, hmem⟩, by simp⟩
        · rintro ⟨h, rfl⟩
          have heq : mkL (x * (h : G)) = mkL x := by
            symm
            rw [QuotientGroup.eq]
            simp [h.2]
          exact ⟨heq ▸ hl, heq⟩
      rw [hset, Finset.card_image_of_injective _ (fun h1 h2 hh => Subtype.ext (mul_left_cancel hh)),
        Finset.card_univ]
    have hRfiber : ∀ r ∈ u, (B.filter (fun g => mkR g = r)).card = Fintype.card H := by
      intro r hr
      refine Quotient.inductionOn' r (fun x hr => ?_) hr
      have hset : B.filter (fun g => mkR g = mkR x) =
          Finset.univ.image (fun h : H => (h : G) * x) := by
        ext g
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨_, hgx⟩
          have hrel : QuotientGroup.rightRel H g x := Quotient.exact hgx
          rw [QuotientGroup.rightRel_apply] at hrel
          have hmem : g * x⁻¹ ∈ H := by
            simpa using H.inv_mem hrel
          exact ⟨⟨g * x⁻¹, hmem⟩, by simp⟩
        · rintro ⟨h, rfl⟩
          have heq : mkR ((h : G) * x) = mkR x := by
            apply Quotient.sound
            change QuotientGroup.rightRel H ((h : G) * x) x
            rw [QuotientGroup.rightRel_apply]
            have hinv : (h : G)⁻¹ ∈ H := H.inv_mem h.2
            simpa [mul_assoc] using hinv
          exact ⟨heq ▸ hr, heq⟩
      rw [hset, Finset.card_image_of_injective _ (fun h1 h2 hh => Subtype.ext (mul_right_cancel hh)),
        Finset.card_univ]
    have hA : A.card = s.card * Fintype.card H := by
      rw [Finset.card_eq_sum_card_fiberwise (f := mkL) (t := s)
        (fun g hg => (Finset.mem_filter.mp hg).2)]
      rw [Finset.sum_congr rfl hLfiber, Finset.sum_const, smul_eq_mul]
    have hB : B.card = u.card * Fintype.card H := by
      rw [Finset.card_eq_sum_card_fiberwise (f := mkR) (t := u)
        (fun g hg => (Finset.mem_filter.mp hg).2)]
      rw [Finset.sum_congr rfl hRfiber, Finset.sum_const, smul_eq_mul]
    have hle : s.card * Fintype.card H ≤ u.card * Fintype.card H := by
      rw [← hA, ← hB]
      exact Finset.card_le_card hAB
    have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨⟨1, H.one_mem⟩⟩
    exact Nat.le_of_mul_le_mul_right hle hpos
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hcard : Fintype.card L = Fintype.card R :=
    (Fintype.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel (s := H))).symm
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  have hspec : ∀ l : L, ∃ g : G, mkL g = l ∧ mkR g = f l := fun l =>
    (Finset.mem_filter.mp (hf_mem l)).2
  let s : L → G := fun l => Classical.choose (hspec l)
  have hsL : ∀ l : L, mkL (s l) = l := fun l => (Classical.choose_spec (hspec l)).1
  have hsR : ∀ l : L, mkR (s l) = f l := fun l => (Classical.choose_spec (hspec l)).2
  refine ⟨Set.range s, ?_, ?_⟩
  · rw [Subgroup.isComplement_iff_existsUnique_inv_mul_mem]
    intro g
    refine ⟨⟨s (mkL g), ⟨mkL g, rfl⟩⟩, ?_, ?_⟩
    · exact (QuotientGroup.eq).mp (hsL (mkL g))
    · rintro ⟨x, ⟨l, rfl⟩⟩ hx
      apply Subtype.ext
      have hlg : l = mkL g := by
        rw [← hsL l]
        exact (QuotientGroup.eq).mpr hx
      simp [hlg]
  · rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
    intro g
    obtain ⟨l, hl⟩ := hf_bij.2 (mkR g)
    refine ⟨⟨s l, ⟨l, rfl⟩⟩, ?_, ?_⟩
    · have hrel : QuotientGroup.rightRel H (s l) g := Quotient.exact ((hsR l).trans hl)
      rwa [QuotientGroup.rightRel_apply] at hrel
    · rintro ⟨x, ⟨l', rfl⟩⟩ hx
      apply Subtype.ext
      have heq : mkR (s l') = mkR g := by
        apply Quotient.sound
        change QuotientGroup.rightRel H (s l') g
        rwa [QuotientGroup.rightRel_apply]
      have hfl : f l' = f l := by
        rw [← hsR l', heq, ← hl]
      simp [hf_inj hfl]

/--
Let $H$ be a subgroup of finite index of a group $G$. Show that there exists a subset $S$ of $G$, such that
$S$ is both a set of representatives of the left and the right cosets of $H$ in $G$.
-/
theorem exists_leftCoset_rightCoset_representative
    (G : Type) [Group G] (H : Subgroup G) [H.FiniteIndex] :
    ∃ S : Set G, Subgroup.IsComplement S H ∧ Subgroup.IsComplement H S := by
  classical
  haveI : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex H
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  let G' := φ.range
  let ψ : G →* G' := φ.rangeRestrict
  have hψ_surj : Function.Surjective ψ := φ.rangeRestrict_surjective
  let H' : Subgroup G' := H.map ψ
  have hker_le : φ.ker ≤ H := by
    intro g hg
    have h1 : φ g (QuotientGroup.mk (1 : G)) = QuotientGroup.mk (1 : G) := by
      rw [MonoidHom.mem_ker.mp hg]
      rfl
    change QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : G) at h1
    rw [mul_one, QuotientGroup.eq, mul_one] at h1
    exact H.inv_mem_iff.mp h1
  have hmem_iff : ∀ g : G, ψ g ∈ H' ↔ g ∈ H := by
    intro g
    constructor
    · rintro ⟨h, hh, hgh⟩
      have hker : h⁻¹ * g ∈ φ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv]
        have hφ : φ h = φ g := congr_arg Subtype.val hgh
        rw [hφ, inv_mul_cancel]
      have hmul : h * (h⁻¹ * g) ∈ H := H.mul_mem hh (hker_le hker)
      simpa using hmul
    · intro hg
      exact ⟨g, hg, rfl⟩
  obtain ⟨S', hSL', hSR'⟩ := exists_common_transversal_finite H'
  let lift : G' → G := fun x => Classical.choose (hψ_surj x)
  have hlift : ∀ x : G', ψ (lift x) = x := fun x => Classical.choose_spec (hψ_surj x)
  refine ⟨lift '' S', ?_, ?_⟩
  · rw [Subgroup.isComplement_iff_existsUnique_inv_mul_mem]
    intro g
    obtain ⟨⟨s', hs'⟩, h1, huniq⟩ :=
      (Subgroup.isComplement_iff_existsUnique_inv_mul_mem.mp hSL') (ψ g)
    refine ⟨⟨lift s', ⟨s', hs', rfl⟩⟩, ?_, ?_⟩
    · dsimp only
      rw [SetLike.mem_coe, ← hmem_iff, map_mul, map_inv, hlift]
      exact h1
    · rintro ⟨t, ⟨t', ht', rfl⟩⟩ ht
      apply Subtype.ext
      have ht'mem : t'⁻¹ * ψ g ∈ H' := by
        have := (hmem_iff _).mpr ht
        rwa [map_mul, map_inv, hlift] at this
      have heq : (⟨t', ht'⟩ : S') = ⟨s', hs'⟩ := huniq ⟨t', ht'⟩ ht'mem
      have : t' = s' := congr_arg Subtype.val heq
      simp [this]
  · rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
    intro g
    obtain ⟨⟨s', hs'⟩, h1, huniq⟩ :=
      (Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hSR') (ψ g)
    refine ⟨⟨lift s', ⟨s', hs', rfl⟩⟩, ?_, ?_⟩
    · dsimp only
      rw [SetLike.mem_coe, ← hmem_iff, map_mul, map_inv, hlift]
      exact h1
    · rintro ⟨t, ⟨t', ht', rfl⟩⟩ ht
      apply Subtype.ext
      have ht'mem : ψ g * t'⁻¹ ∈ H' := by
        have := (hmem_iff _).mpr ht
        rwa [map_mul, map_inv, hlift] at this
      have heq : (⟨t', ht'⟩ : S') = ⟨s', hs'⟩ := huniq ⟨t', ht'⟩ ht'mem
      have : t' = s' := congr_arg Subtype.val heq
      simp [this]
