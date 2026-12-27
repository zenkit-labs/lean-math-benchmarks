import Mathlib

/-- Suppose that a ring $S$ is integral over the image of a ring homomorphism $R \to S$. Show that
the Krull dimension of $M$ as an $S$-module is the same as the Krull dimension of $M$ as an
$R$-module. -/
theorem ringKrullDim_quot_annihilator_eq {R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Algebra R S]
    [Module S M] [Module R M] [IsScalarTower R S M] [Algebra.IsIntegral R S] :
    ringKrullDim (S ⧸ (Module.annihilator S M)) = ringKrullDim (R ⧸ (Module.annihilator R M)) := by
  let A := R ⧸ Module.annihilator R M
  let B := S ⧸ Module.annihilator S M
  let f : A →+* B := Ideal.Quotient.lift (Module.annihilator R M)
    ((Ideal.Quotient.mk (Module.annihilator S M)).comp (algebraMap R S)) (fun r hr => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
      rw [Module.mem_annihilator] at hr
      intro m
      rw [algebraMap_smul]
      exact hr m)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Module.annihilator S M) (algebraMap R S r) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
    intro m
    rw [← algebraMap_smul S r m]
    exact hx m
  letI : Algebra A B := f.toAlgebra
  have hcomp : ∀ r : R, algebraMap A B (Ideal.Quotient.mk (Module.annihilator R M) r) =
      Ideal.Quotient.mk (Module.annihilator S M) (algebraMap R S r) := fun _ => rfl
  haveI : Algebra.IsIntegral A B := ⟨fun b => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := R) s
    refine ⟨p.map (Ideal.Quotient.mk (Module.annihilator R M)), hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hEq : (algebraMap A B).comp (Ideal.Quotient.mk (Module.annihilator R M)) =
        (Ideal.Quotient.mk (Module.annihilator S M)).comp (algebraMap R S) := by
      ext r; exact hcomp r
    rw [hEq, ← Polynomial.hom_eval₂, hp_eval, map_zero]⟩
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
    intro p q hpq
    have hle : p.asIdeal ≤ q.asIdeal := le_of_lt hpq
    obtain ⟨x, hxq, hxp⟩ : ∃ x ∈ q.asIdeal, x ∉ p.asIdeal := by
      by_contra h
      push_neg at h
      exact hpq.not_le h
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hxq, hxp⟩ (Algebra.IsIntegral.isIntegral x)
  · simp only [ringKrullDim, Order.krullDim]
    refine iSup_le fun l => ?_
    have hlift : ∀ (n : ℕ) (p : Fin (n + 1) → PrimeSpectrum A), StrictMono p →
        ∃ q : Fin (n + 1) → PrimeSpectrum B, StrictMono q ∧
          ∀ i, PrimeSpectrum.comap (algebraMap A B) (q i) = p i := by
      intro n
      induction n with
      | zero =>
        intro p _
        have hbot : (⊥ : Ideal B).comap (algebraMap A B) ≤ (p 0).asIdeal := by
          intro a ha
          simp only [Ideal.mem_comap, Ideal.mem_bot] at ha
          have : a = 0 := hf_inj (by simpa using ha)
          rw [this]
          exact Ideal.zero_mem _
        obtain ⟨Q, hQ_le, hQ_prime, hQ_over⟩ :=
          Ideal.exists_ideal_over_prime_of_isIntegral (p 0).asIdeal ⊥ hbot
        refine ⟨fun _ => ⟨Q, hQ_prime⟩, fun i j hij => absurd (Fin.ext (by omega) : i = j) (ne_of_lt hij), ?_⟩
        intro i
        have hi : i = 0 := Fin.ext (by omega)
        rw [hi]
        exact PrimeSpectrum.ext hQ_over
      | succ k ih =>
        intro p hp
        obtain ⟨q, hq_mono, hq_over⟩ := ih (fun i => p i.castSucc)
          (fun i j hij => hp (Fin.castSucc_lt_castSucc_iff.mpr hij))
        have hle : (q (Fin.last k)).asIdeal.comap (algebraMap A B) ≤ (p (Fin.last (k + 1))).asIdeal := by
          have h1 : (q (Fin.last k)).asIdeal.comap (algebraMap A B) = (p (Fin.last k).castSucc).asIdeal :=
            congrArg PrimeSpectrum.asIdeal (hq_over (Fin.last k))
          rw [h1]
          exact le_of_lt (hp (Fin.castSucc_lt_last (Fin.last k)))
        obtain ⟨Q, hQ_le, hQ_prime, hQ_over⟩ :=
          Ideal.exists_ideal_over_prime_of_isIntegral (p (Fin.last (k + 1))).asIdeal (q (Fin.last k)).asIdeal hle
        let Q' : PrimeSpectrum B := ⟨Q, hQ_prime⟩
        have hlt_last : q (Fin.last k) < Q' := by
          refine lt_of_le_of_ne hQ_le ?_
          intro heq
          have h1 : (q (Fin.last k)).asIdeal.comap (algebraMap A B) = (p (Fin.last k).castSucc).asIdeal :=
            congrArg PrimeSpectrum.asIdeal (hq_over (Fin.last k))
          have h2 : Q'.asIdeal.comap (algebraMap A B) = (p (Fin.last (k + 1))).asIdeal := hQ_over
          rw [heq] at h1
          have h3 : p (Fin.last k).castSucc = p (Fin.last (k + 1)) := PrimeSpectrum.ext (h1.symm.trans h2)
          exact ne_of_lt (hp (Fin.castSucc_lt_last (Fin.last k))) h3
        refine ⟨Fin.snoc q Q', ?_, ?_⟩
        · intro i j
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij
            exact absurd (Fin.le_last j) (not_le_of_gt hij)
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · intro _
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              exact lt_of_le_of_lt (hq_mono.monotone (Fin.le_last i')) hlt_last
            · intro hij
              simp only [Fin.snoc_castSucc]
              exact hq_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [Fin.snoc_last]
            exact PrimeSpectrum.ext hQ_over
          · simp only [Fin.snoc_castSucc]
            exact hq_over i'
    obtain ⟨q, hq_mono, _⟩ := hlift l.length l.toFun l.strictMono
    let l' : LTSeries (PrimeSpectrum B) := RelSeries.mk l.length q (fun i => hq_mono (Fin.castSucc_lt_succ i))
    exact le_iSup (fun s : LTSeries (PrimeSpectrum B) => (s.length : WithBot ℕ∞)) l'
