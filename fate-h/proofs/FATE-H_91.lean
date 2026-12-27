import Mathlib

/--If a ring \( R \), not a field, is a maximal proper subring of a field \( K \), show \( R \) is
a valuation ring of Krull dimension 1.-/
theorem exists_toSubring_eq_and_ringKrullDim_eq_one {K : Type} [Field K] (R : Subring K)
    (h : IsCoatom R) (hR : ¬ IsField R) :
    (∃ V : ValuationSubring K, V.toSubring = R) ∧ ringKrullDim R = 1 := by
  have h_ofPrime_eq : ∀ (P : Ideal R) [P.IsPrime], P ≠ ⊥ →
      (LocalSubring.ofPrime R P).toSubring = R := by
    intro P _ hP
    by_contra hne
    have hlt : R < (LocalSubring.ofPrime R P).toSubring :=
      lt_of_le_of_ne (LocalSubring.le_ofPrime R P) (Ne.symm hne)
    have htop : (LocalSubring.ofPrime R P).toSubring = ⊤ := h.2 _ hlt
    have ⟨a, haP, ha0⟩ : ∃ a ∈ P, a ≠ 0 := by
      by_contra H
      push_neg at H
      apply hP
      ext x
      simp only [Ideal.mem_bot]
      exact ⟨fun hx => H x hx, fun hx => hx ▸ P.zero_mem⟩
    have haK : (a : K) ≠ 0 := by
      intro h0
      exact ha0 (Subtype.ext h0)
    have hu : IsUnit (algebraMap R (LocalSubring.ofPrime R P).toSubring a) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, htop.symm ▸ Subring.mem_top _⟩, ?_⟩
      ext
      exact mul_inv_cancel₀ haK
    have hnot : a ∈ P.primeCompl :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (LocalSubring.ofPrime R P).toSubring P a).mp hu
    exact hnot haP
  have h_unit_of_not_mem : ∀ (P : Ideal R) [P.IsPrime], P ≠ ⊥ → ∀ s : R, s ∉ P → IsUnit s := by
    intro P _ hP s hs
    have heq := h_ofPrime_eq P hP
    have hu : IsUnit (algebraMap R (LocalSubring.ofPrime R P).toSubring s) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (LocalSubring.ofPrime R P).toSubring P s).mpr hs
    obtain ⟨⟨y, hy⟩, hsy⟩ := isUnit_iff_exists_inv.mp hu
    refine isUnit_iff_exists_inv.mpr ⟨⟨y, heq ▸ hy⟩, ?_⟩
    ext
    exact congrArg (fun z : (LocalSubring.ofPrime R P).toSubring => (z : K)) hsy
  have ⟨a, ha0, ha_nu⟩ : ∃ a : R, a ≠ 0 ∧ ¬ IsUnit a := by
    by_contra H
    push_neg at H
    apply hR
    refine ⟨exists_pair_ne R, mul_comm, fun {x} hx => ?_⟩
    exact isUnit_iff_exists_inv.mp (H x hx)
  have hspan : Ideal.span ({a} : Set R) ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    intro hdvd
    exact ha_nu (isUnit_of_dvd_one hdvd)
  obtain ⟨M, hMmax, haM⟩ := Ideal.exists_le_maximal (Ideal.span {a}) hspan
  haveI : M.IsMaximal := hMmax
  have ha_mem : a ∈ M := haM (Ideal.subset_span rfl)
  have hMne : M ≠ ⊥ := fun hbot => ha0 (by simpa [hbot] using ha_mem)
  constructor
  · let L : LocalSubring K := LocalSubring.ofPrime R M
    have hL : L.toSubring = R := h_ofPrime_eq M hMne
    obtain ⟨V, hLV⟩ := L.exists_le_valuationSubring
    refine ⟨V, ?_⟩
    have hRV : R ≤ V.toSubring := hL ▸ hLV.1
    by_contra hne
    have hVtop : V.toSubring = ⊤ := h.2 _ (lt_of_le_of_ne hRV (Ne.symm hne))
    have haK : (a : K) ≠ 0 := fun h0 => ha0 (Subtype.ext h0)
    have huV : IsUnit (Subring.inclusion hLV.1 (algebraMap R L.toSubring a)) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, show (a : K)⁻¹ ∈ V.toSubring by rw [hVtop]; trivial⟩, ?_⟩
      ext
      exact mul_inv_cancel₀ haK
    have huL : IsUnit (algebraMap R L.toSubring a) := hLV.2.map_nonunit _ huV
    have hnot : a ∈ M.primeCompl :=
      (IsLocalization.AtPrime.isUnit_to_map_iff L.toSubring M a).mp huL
    exact hnot ha_mem
  · rw [ringKrullDim]
    apply le_antisymm
    · rw [Order.krullDim_le_one_iff]
      intro P
      by_cases hP : P.asIdeal = ⊥
      · left
        intro Q _
        show P.asIdeal ≤ Q.asIdeal
        rw [hP]
        exact bot_le
      · right
        intro Q _
        show Q.asIdeal ≤ P.asIdeal
        intro x hx
        by_contra hxP
        haveI := P.isPrime
        have hux : IsUnit x := h_unit_of_not_mem P.asIdeal hP x hxP
        exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q.asIdeal hx hux)
    · rw [Order.one_le_krullDim_iff]
      refine ⟨⟨⊥, Ideal.bot_prime⟩, ⟨M, hMmax.isPrime⟩, ?_⟩
      change (⊥ : Ideal R) < M
      exact bot_lt_iff_ne_bot.mpr hMne
