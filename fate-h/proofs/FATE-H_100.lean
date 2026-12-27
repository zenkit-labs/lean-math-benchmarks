import Mathlib

private abbrev V := ℕ →₀ ℚ
private abbrev R := TrivSqZeroExt ℚ V

private lemma inr_sq_zero (m : V) : (TrivSqZeroExt.inr m : R) * TrivSqZeroExt.inr m = 0 := by
  ext <;> simp [TrivSqZeroExt.inr]

private lemma inr_mem_of_prime (P : PrimeSpectrum R) (m : V) :
    (TrivSqZeroExt.inr m : R) ∈ P.asIdeal := by
  have h : (TrivSqZeroExt.inr m : R) * TrivSqZeroExt.inr m ∈ P.asIdeal := by
    rw [inr_sq_zero]; exact P.asIdeal.zero_mem
  exact (P.isPrime.mem_or_mem h).elim id id

private lemma mem_prime_iff_fst_eq_zero (P : PrimeSpectrum R) (x : R) :
    x ∈ P.asIdeal ↔ x.fst = 0 := by
  constructor
  · intro hx
    by_contra hfst
    have hm : (TrivSqZeroExt.inr x.snd : R) ∈ P.asIdeal := inr_mem_of_prime P x.snd
    have hsub : x - (TrivSqZeroExt.inr x.snd : R) = (TrivSqZeroExt.inl x.fst : R) := by
      ext <;> simp [TrivSqZeroExt.inr, TrivSqZeroExt.inl]
    have hInl : (TrivSqZeroExt.inl x.fst : R) ∈ P.asIdeal := by
      rw [← hsub]; exact P.asIdeal.sub_mem hx hm
    have hunit : (TrivSqZeroExt.inl x.fst⁻¹ : R) * (TrivSqZeroExt.inl x.fst : R) = 1 := by
      ext <;> simp [TrivSqZeroExt.inl, inv_mul_cancel₀ hfst]
    have h1 : (1 : R) ∈ P.asIdeal := by
      have hmem := P.asIdeal.mul_mem_left (TrivSqZeroExt.inl x.fst⁻¹) hInl
      rwa [hunit] at hmem
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one P.asIdeal).mpr h1)
  · intro hfst
    have hxeq : x = (TrivSqZeroExt.inr x.snd : R) := by
      ext <;> simp [TrivSqZeroExt.inr, hfst]
    rw [hxeq]
    exact inr_mem_of_prime P x.snd

private lemma primeSpectrum_subsingleton : Subsingleton (PrimeSpectrum R) := by
  constructor
  intro P Q
  have h : P.asIdeal = Q.asIdeal := by
    ext x
    rw [mem_prime_iff_fst_eq_zero P x, mem_prime_iff_fst_eq_zero Q x]
  cases P; cases Q
  simp only [PrimeSpectrum.mk.injEq]
  exact h

/--
There exists a commutative ring with finite prime spectrum but is not Noetherian.
-/
theorem exists_finite_primeSpectrum_not_isNoetherianRing :
    ∃ (R : Type) (_ : CommRing R), Finite (PrimeSpectrum R) ∧ ¬ IsNoetherianRing R := by
  refine ⟨R, inferInstance, ?_, ?_⟩
  · haveI : Subsingleton (PrimeSpectrum R) := primeSpectrum_subsingleton
    exact Finite.of_injective (fun _ : PrimeSpectrum R => ()) (fun a b _ => Subsingleton.elim a b)
  · intro hnoeth
    let I : Ideal R :=
      { carrier := {x : R | x.fst = 0}
        zero_mem' := rfl
        add_mem' := fun {a b} ha hb => by
          show (a + b).fst = 0
          change a.fst = 0 at ha
          change b.fst = 0 at hb
          simp [ha, hb]
        smul_mem' := fun r {x} hx => by
          show (r * x).fst = 0
          change x.fst = 0 at hx
          simp [hx] }
    let J : ℕ → Ideal R := fun n =>
      { carrier := {x : R | x.fst = 0 ∧ x.snd n = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' := fun {a b} ha hb => by
          refine ⟨?_, ?_⟩
          · show (a + b).fst = 0
            simp [ha.1, hb.1]
          · show (a + b).snd n = 0
            simp [ha.2, hb.2]
        smul_mem' := fun r {x} hx => by
          refine ⟨?_, ?_⟩
          · show (r * x).fst = 0
            simp [hx.1]
          · show (r * x).snd n = 0
            simp [hx.1, hx.2] }
    have hI_fg : I.FG := (isNoetherianRing_iff_ideal_fg R).mp hnoeth I
    rcases hI_fg with ⟨s, hs⟩
    let S : Finset ℕ := s.biUnion (fun g => g.snd.support)
    let n : ℕ := S.sup id + 1
    have hn : n ∉ S := by
      intro hmem
      have hle : n ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
    have hsJ : (s : Set R) ⊆ (J n : Set R) := by
      intro g hg
      have hgI : g ∈ I := by
        rw [← hs]
        exact Ideal.subset_span hg
      have hg_fst : g.fst = 0 := hgI
      have hg_n : g.snd n = 0 := by
        by_contra hne
        have hsupp : n ∈ g.snd.support := Finsupp.mem_support_iff.mpr hne
        have hmemS : n ∈ S := Finset.mem_biUnion.mpr ⟨g, hg, hsupp⟩
        exact hn hmemS
      exact ⟨hg_fst, hg_n⟩
    have hIJ : I ≤ J n := by
      rw [← hs]
      exact Ideal.span_le.mpr hsJ
    let y : R := TrivSqZeroExt.inr (Finsupp.single n (1 : ℚ))
    have hyI : y ∈ I := by
      show y.fst = 0
      simp [y]
    have hyJ : y ∈ J n := hIJ hyI
    have hy_n : y.snd n = 0 := hyJ.2
    simp [y] at hy_n
