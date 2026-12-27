import Mathlib

/--
The universal property:
Given any commutative diagram
\[
\begin{tikzcd}
S \arrow[r, "a"] & A/I \\
R \arrow[u] \arrow[r, "b"] & A \arrow[u]
\end{tikzcd}
\]
where \( I \subset A \) is an ideal of square zero, there is a unique \( R \)-algebra map \( \alpha': S' \to A \) such that \( S' \to A \to A/I \) is equal to \( S' \to S \to A/I \).
-/
def UniversalProperty.liftOfSqZeroIdeal {R S S' : Type} [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra R S'] (f : S' →ₐ[R] S) :=
  ∀ (A : Type) [CommRing A] [Algebra R A] (I : Ideal A) (g : S →ₐ[R] A⧸I),
  I^2 = 0 → (g.toRingHom.comp (algebraMap R S) = (Ideal.Quotient.mk I).comp (algebraMap R A)) →
  ∃! (g' : S' →ₐ[R] A), (Ideal.Quotient.mk I).comp g'.toRingHom  = g.comp f

/--
Let \( R \to S \) be a formally unramified ring map. Show there exists a surjection of \( R \)-algebras \( S' \to S \) whose kernel is an ideal of square zero with the following universal property:
Given any commutative diagram
\[
\begin{tikzcd}
S \arrow[r, "a"] & A/I \\
R \arrow[u] \arrow[r, "b"] & A \arrow[u]
\end{tikzcd}
\]
where \( I \subset A \) is an ideal of square zero, there is a unique \( R \)-algebra map \( \alpha': S' \to A \) such that \( S' \to A \to A/I \) is equal to \( S' \to S \to A/I \).
-/
theorem surjection_of_formally_unramified (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FormallyUnramified R S] :
    ∃ (S' : Type) (_ : CommRing S') (_ : Algebra R S') (f : S' →ₐ[R] S), (RingHom.ker f) ^ 2 = 0 ∧ UniversalProperty.liftOfSqZeroIdeal f := by
  classical
  let P := MvPolynomial S R
  let π : P →ₐ[R] S := MvPolynomial.aeval id
  have hπX : ∀ s : S, π (MvPolynomial.X s) = s := fun s => MvPolynomial.aeval_X id s
  have hπC : ∀ r : R, π (MvPolynomial.C r) = algebraMap R S r := fun r => MvPolynomial.aeval_C id r
  let J : Ideal P := RingHom.ker π.toRingHom
  let dP : P → (S →₀ S) := fun p =>
    Finsupp.onFinset p.vars (fun s => π (MvPolynomial.pderiv s p)) (by
      intro s hs
      by_contra hns
      exact hs (by dsimp only; rw [MvPolynomial.pderiv_eq_zero_of_not_mem_vars hns, map_zero]))
  have hdP_apply : ∀ (p : P) (s : S), dP p s = π (MvPolynomial.pderiv s p) := by
    intro p s
    simp [dP]
  have hdP_zero : dP 0 = 0 := by
    ext s; simp [hdP_apply]
  have hdP_add : ∀ p q : P, dP (p + q) = dP p + dP q := by
    intro p q; ext s; simp [hdP_apply]
  have hdP_mul : ∀ p q : P, dP (p * q) = π p • dP q + π q • dP p := by
    intro p q; ext s
    simp only [hdP_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finsupp.add_apply,
      Finsupp.smul_apply]
  have hdP_C : ∀ r : R, dP (MvPolynomial.C r) = 0 := by
    intro r; ext s; simp [hdP_apply]
  have hdP_X : ∀ s : S, dP (MvPolynomial.X s) = Finsupp.single s (1 : S) := by
    intro s; ext t
    by_cases hst : s = t
    · subst hst
      simp [hdP_apply, MvPolynomial.pderiv_X_self]
    · simp [hdP_apply, MvPolynomial.pderiv_X_of_ne hst, Finsupp.single_eq_of_ne hst]
  let L : Submodule S (S →₀ S) :=
    { carrier := dP '' (J : Set P)
      add_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨p + q, J.add_mem hp hq, hdP_add p q⟩
      zero_mem' := ⟨0, J.zero_mem, hdP_zero⟩
      smul_mem' := by
        rintro s _ ⟨p, hp, rfl⟩
        refine ⟨MvPolynomial.X s * p, J.mul_mem_left _ hp, ?_⟩
        rw [hdP_mul]
        have hp0 : π p = 0 := hp
        simp [hp0, hπX] }
  let Q := (S →₀ S) ⧸ L
  have hmk_dP_eq : ∀ p : P,
      Submodule.Quotient.mk (p := L) (dP p) =
      Submodule.Quotient.mk (p := L) (dP (MvPolynomial.X (π p))) := by
    intro p
    rw [Submodule.Quotient.eq]
    refine ⟨p - MvPolynomial.X (π p), ?_, ?_⟩
    · change π (p - MvPolynomial.X (π p)) = 0
      rw [map_sub, hπX, sub_self]
    · ext s
      simp [hdP_apply]
  let D : Derivation R S Q :=
    { toFun := fun s => Submodule.Quotient.mk (p := L) (dP (MvPolynomial.X s))
      map_add' := fun s t => by
        have h1 : s + t = π (MvPolynomial.X s + MvPolynomial.X t) := by rw [map_add, hπX, hπX]
        dsimp only
        rw [h1, ← hmk_dP_eq, hdP_add, Submodule.Quotient.mk_add]
      map_smul' := fun r s => by
        have h1 : r • s = π (MvPolynomial.C r * MvPolynomial.X s) := by
          rw [map_mul, hπC, hπX, Algebra.smul_def]
        dsimp only
        rw [h1, ← hmk_dP_eq, hdP_mul, hdP_C, smul_zero, add_zero, Submodule.Quotient.mk_smul,
          hπC, algebraMap_smul]
        rfl
      map_one_eq_zero' := by
        change Submodule.Quotient.mk (p := L) (dP (MvPolynomial.X 1)) = 0
        have h1 : (1 : S) = π (1 : P) := (map_one π).symm
        rw [h1, ← hmk_dP_eq]
        have h0 : dP (1 : P) = 0 := by ext s; simp [hdP_apply]
        rw [h0, Submodule.Quotient.mk_zero]
      leibniz' := fun s t => by
        change Submodule.Quotient.mk (p := L) (dP (MvPolynomial.X (s * t))) = _
        have h1 : s * t = π (MvPolynomial.X s * MvPolynomial.X t) := by rw [map_mul, hπX, hπX]
        rw [h1, ← hmk_dP_eq, hdP_mul, Submodule.Quotient.mk_add,
          Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, hπX, hπX]
        rfl }
  have hD_zero : D = 0 := by
    have hlin : (KaehlerDifferential.linearMapEquivDerivation R S).symm D = 0 := by
      apply LinearMap.ext
      intro x
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    exact (KaehlerDifferential.linearMapEquivDerivation R S).symm.injective
      (hlin.trans (map_zero _).symm)
  have hu_ex : ∀ s : S, ∃ u : P, u ∈ J ∧ dP u = Finsupp.single s (1 : S) := by
    intro s
    have h0 : D s = 0 := by rw [hD_zero]; rfl
    have hmem : dP (MvPolynomial.X s) ∈ L := (Submodule.Quotient.mk_eq_zero L).mp h0
    rw [hdP_X] at hmem
    exact hmem
  choose u huJ hudP using hu_ex
  let I₀ : Ideal P := Ideal.span (Set.range u) ⊔ J ^ 2
  have hI₀_le : I₀ ≤ J := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      exact huJ s
    · rw [pow_two]
      exact Ideal.mul_le_left
  let S' := P ⧸ I₀
  let f : S' →ₐ[R] S := Ideal.Quotient.liftₐ I₀ π (fun p hp => hI₀_le hp)
  refine ⟨S', inferInstance, inferInstance, f, ?_, ?_⟩
  · rw [Ideal.zero_eq_bot, ← le_bot_iff, pow_two, Ideal.mul_le]
    intro x hx y hy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hp : p ∈ J := hx
    have hq : q ∈ J := hy
    have hpq : p * q ∈ I₀ := Ideal.mem_sup_right (by rw [pow_two]; exact Ideal.mul_mem_mul hp hq)
    rw [Submodule.mem_bot, ← map_mul]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hpq
  · intro A _ _ I g hI2 _
    have hmul_I : ∀ x y : A, x ∈ I → y ∈ I → x * y = 0 := by
      intro x y hx hy
      have hmem : x * y ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hy
      rw [hI2] at hmem
      exact hmem
    have htaylor : ∀ (h₁ h₂ : P →ₐ[R] A),
        (Ideal.Quotient.mk I).comp h₁.toRingHom = (Ideal.Quotient.mk I).comp h₂.toRingHom →
        ∀ (p : P) (T : Finset S), p.vars ⊆ T →
          h₂ p = h₁ p + ∑ s ∈ T, h₁ (MvPolynomial.pderiv s p) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s)) := by
      intro h₁ h₂ hEq p
      have hdiff_mem : ∀ q : P, h₂ q - h₁ q ∈ I := by
        intro q
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        exact (RingHom.congr_fun hEq q).symm
      have hsum_eq : ∀ (q : P) (T : Finset S), q.vars ⊆ T →
          ∑ s ∈ T, h₁ (MvPolynomial.pderiv s q) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s)) =
          ∑ s ∈ q.vars, h₁ (MvPolynomial.pderiv s q) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s)) := by
        intro q T hsub
        symm
        apply Finset.sum_subset hsub
        intro s _ hs
        rw [MvPolynomial.pderiv_eq_zero_of_not_mem_vars hs, map_zero, zero_mul]
      have hmain : ∀ q : P,
          h₂ q = h₁ q + ∑ s ∈ q.vars, h₁ (MvPolynomial.pderiv s q) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s)) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | h_C r =>
          rw [MvPolynomial.vars_C, Finset.sum_empty, add_zero]
          change h₂ (algebraMap R P r) = h₁ (algebraMap R P r)
          rw [h₂.commutes, h₁.commutes]
        | h_add p₁ p₂ ih₁ ih₂ =>
          let T := p₁.vars ∪ p₂.vars
          have hsub₁ : p₁.vars ⊆ T := Finset.subset_union_left
          have hsub₂ : p₂.vars ⊆ T := Finset.subset_union_right
          have hsub₁₂ : (p₁ + p₂).vars ⊆ T := MvPolynomial.vars_add_subset p₁ p₂
          rw [← hsum_eq (p₁ + p₂) T hsub₁₂]
          rw [← hsum_eq p₁ T hsub₁] at ih₁
          rw [← hsum_eq p₂ T hsub₂] at ih₂
          simp only [map_add, add_mul, Finset.sum_add_distrib]
          rw [ih₁, ih₂]
          ring
        | h_X p₁ t ih =>
          by_cases hR : Nontrivial R
          swap
          · haveI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
            have h10 : (1 : A) = 0 := by
              rw [← map_one (algebraMap R A), ← map_zero (algebraMap R A), Subsingleton.elim (1 : R) 0]
            haveI : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
            exact Subsingleton.elim _ _
          let T := insert t p₁.vars
          have hsub₁ : p₁.vars ⊆ T := Finset.subset_insert t p₁.vars
          have hsub₂ : (p₁ * MvPolynomial.X t).vars ⊆ T := by
            refine (MvPolynomial.vars_mul p₁ (MvPolynomial.X t)).trans ?_
            intro s hs
            rcases Finset.mem_union.mp hs with hs | hs
            · exact Finset.mem_insert_of_mem hs
            · rw [MvPolynomial.vars_X] at hs
              exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hs))
          rw [← hsum_eq (p₁ * MvPolynomial.X t) T hsub₂]
          rw [← hsum_eq p₁ T hsub₁] at ih
          have hΔmem : ∑ s ∈ T, h₁ (MvPolynomial.pderiv s p₁) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s)) ∈ I :=
            I.sum_mem (fun s _ => I.mul_mem_left _ (hdiff_mem (MvPolynomial.X s)))
          have hbmem : h₂ (MvPolynomial.X t) - h₁ (MvPolynomial.X t) ∈ I := hdiff_mem (MvPolynomial.X t)
          have hprod0 : (∑ s ∈ T, h₁ (MvPolynomial.pderiv s p₁) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s))) *
              (h₂ (MvPolynomial.X t) - h₁ (MvPolynomial.X t)) = 0 := hmul_I _ _ hΔmem hbmem
          have hsum_mul : ∑ s ∈ T, h₁ (MvPolynomial.pderiv s (p₁ * MvPolynomial.X t)) *
              (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s)) =
              (∑ s ∈ T, h₁ (MvPolynomial.pderiv s p₁) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s))) * h₁ (MvPolynomial.X t) +
              h₁ p₁ * (h₂ (MvPolynomial.X t) - h₁ (MvPolynomial.X t)) := by
            have hterm : ∀ s ∈ T,
                h₁ (MvPolynomial.pderiv s (p₁ * MvPolynomial.X t)) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s)) =
                h₁ (MvPolynomial.pderiv s p₁) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s)) * h₁ (MvPolynomial.X t) +
                (if t = s then h₁ p₁ * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s)) else 0) := by
              intro s _
              rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
              by_cases hts : t = s
              · subst hts
                rw [MvPolynomial.pderiv_X_self, map_one, mul_one, if_pos rfl]
                ring
              · rw [MvPolynomial.pderiv_X_of_ne hts, map_zero, mul_zero, zero_add, if_neg hts, add_zero]
                ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
            congr 1
            rw [Finset.sum_ite_eq T t (fun s => h₁ p₁ * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s)))]
            simp [T]
          rw [hsum_mul, map_mul, map_mul, ih]
          have halg :
              (h₁ p₁ + ∑ s ∈ T, h₁ (MvPolynomial.pderiv s p₁) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s))) *
                h₂ (MvPolynomial.X t) -
              (h₁ p₁ * h₁ (MvPolynomial.X t) +
                ((∑ s ∈ T, h₁ (MvPolynomial.pderiv s p₁) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s))) * h₁ (MvPolynomial.X t) +
                  h₁ p₁ * (h₂ (MvPolynomial.X t) - h₁ (MvPolynomial.X t)))) =
              (∑ s ∈ T, h₁ (MvPolynomial.pderiv s p₁) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s))) *
                (h₂ (MvPolynomial.X t) - h₁ (MvPolynomial.X t)) := by ring
          rw [hprod0] at halg
          exact sub_eq_zero.mp halg
      intro T hsub
      rw [hsum_eq p T hsub]
      exact hmain p
    have h_u_shift : ∀ (h₁ h₂ : P →ₐ[R] A),
        (Ideal.Quotient.mk I).comp h₁.toRingHom = g.toRingHom.comp π.toRingHom →
        (Ideal.Quotient.mk I).comp h₂.toRingHom = g.toRingHom.comp π.toRingHom →
        ∀ t : S, h₂ (u t) = h₁ (u t) + (h₂ (MvPolynomial.X t) - h₁ (MvPolynomial.X t)) := by
      intro h₁ h₂ hh₁ hh₂ t
      have hEq : (Ideal.Quotient.mk I).comp h₁.toRingHom = (Ideal.Quotient.mk I).comp h₂.toRingHom :=
        hh₁.trans hh₂.symm
      let T := insert t (u t).vars
      have h1 := htaylor h₁ h₂ hEq (u t) T (Finset.subset_insert t _)
      rw [h1]
      congr 1
      have hterm : ∀ s ∈ T,
          h₁ (MvPolynomial.pderiv s (u t)) * (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s)) =
          if s = t then (h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s)) else 0 := by
        intro s _
        have hb : h₂ (MvPolynomial.X s) - h₁ (MvPolynomial.X s) ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
          exact (RingHom.congr_fun hEq (MvPolynomial.X s)).symm
        have hpd : π (MvPolynomial.pderiv s (u t)) = if t = s then 1 else 0 := by
          have := congrArg (fun φ : S →₀ S => φ s) (hudP t)
          simpa [hdP_apply, Finsupp.single_apply] using this
        have hmk1 : Ideal.Quotient.mk I (h₁ (MvPolynomial.pderiv s (u t))) =
            g (π (MvPolynomial.pderiv s (u t))) :=
          RingHom.congr_fun hh₁ (MvPolynomial.pderiv s (u t))
        rw [hpd] at hmk1
        split_ifs with hst
        · subst hst
          simp only [↓reduceIte, map_one] at hmk1
          have hmem : h₁ (MvPolynomial.pderiv s (u s)) - 1 ∈ I := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hmk1, sub_self]
          have hz := hmul_I _ _ hmem hb
          linear_combination hz
        · have hne : t ≠ s := Ne.symm hst
          simp only [hne, ↓reduceIte, map_zero] at hmk1
          have hmem : h₁ (MvPolynomial.pderiv s (u t)) ∈ I :=
            (Ideal.Quotient.eq_zero_iff_mem).mp hmk1
          exact hmul_I _ _ hmem hb
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' T t]
      simp [T]
    choose a ha using fun s : S => Ideal.Quotient.mk_surjective (I := I) (g s)
    let g₀ : P →ₐ[R] A := MvPolynomial.aeval a
    have hg₀_lift : (Ideal.Quotient.mk I).comp g₀.toRingHom = g.toRingHom.comp π.toRingHom := by
      have hAlg : (Ideal.Quotient.mkₐ R I).comp g₀ = g.comp π := by
        apply MvPolynomial.algHom_ext
        intro s
        simpa [g₀, π] using ha s
      exact congrArg AlgHom.toRingHom hAlg
    have hg₀_u_mem : ∀ t : S, g₀ (u t) ∈ I := by
      intro t
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := RingHom.congr_fun hg₀_lift (u t)
      have hu0 : π (u t) = 0 := huJ t
      simpa [hu0] using this
    let h : P →ₐ[R] A := MvPolynomial.aeval (fun t => a t - g₀ (u t))
    have hh_lift : (Ideal.Quotient.mk I).comp h.toRingHom = g.toRingHom.comp π.toRingHom := by
      have hAlg : (Ideal.Quotient.mkₐ R I).comp h = g.comp π := by
        apply MvPolynomial.algHom_ext
        intro t
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, h, MvPolynomial.aeval_X,
          map_sub, (Ideal.Quotient.eq_zero_iff_mem).mpr (hg₀_u_mem t), sub_zero, π, id_eq]
        exact ha t
      exact congrArg AlgHom.toRingHom hAlg
    have hh_ker : ∀ p ∈ I₀, h p = 0 := by
      intro p hp
      change p ∈ RingHom.ker h.toRingHom
      have hle : I₀ ≤ RingHom.ker h.toRingHom := by
        refine sup_le ?_ ?_
        · rw [Ideal.span_le]
          rintro _ ⟨t, rfl⟩
          change h (u t) = 0
          rw [h_u_shift g₀ h hg₀_lift hh_lift t]
          dsimp only [h, g₀]
          rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
          ring
        · rw [pow_two, Ideal.mul_le]
          intro p₁ hp₁ p₂ hp₂
          change h (p₁ * p₂) = 0
          rw [map_mul]
          have h1 : h p₁ ∈ I := by
            rw [← Ideal.Quotient.eq_zero_iff_mem]
            have := RingHom.congr_fun hh_lift p₁
            have hp10 : π p₁ = 0 := hp₁
            simpa [hp10] using this
          have h2 : h p₂ ∈ I := by
            rw [← Ideal.Quotient.eq_zero_iff_mem]
            have := RingHom.congr_fun hh_lift p₂
            have hp20 : π p₂ = 0 := hp₂
            simpa [hp20] using this
          exact hmul_I _ _ h1 h2
      exact hle hp
    let g' : S' →ₐ[R] A := Ideal.Quotient.liftₐ I₀ h hh_ker
    refine ⟨g', ?_, ?_⟩
    · apply RingHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk I (g' (Ideal.Quotient.mk I₀ p)) = g (f (Ideal.Quotient.mk I₀ p))
      exact RingHom.congr_fun hh_lift p
    · intro g'' hg''
      let h'' : P →ₐ[R] A := g''.comp (Ideal.Quotient.mkₐ R I₀)
      have hh''_lift : (Ideal.Quotient.mk I).comp h''.toRingHom = g.toRingHom.comp π.toRingHom := by
        apply RingHom.ext
        intro p
        have := RingHom.congr_fun hg'' (Ideal.Quotient.mk I₀ p)
        simpa [h'', f] using this
      have hEqX : ∀ t : S, h'' (MvPolynomial.X t) = h (MvPolynomial.X t) := by
        intro t
        have h1 : h'' (u t) = 0 := by
          change g'' (Ideal.Quotient.mk I₀ (u t)) = 0
          have huI : u t ∈ I₀ := Ideal.mem_sup_left (Ideal.subset_span ⟨t, rfl⟩)
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr huI, map_zero]
        have h2 : h (u t) = 0 := hh_ker (u t) (Ideal.mem_sup_left (Ideal.subset_span ⟨t, rfl⟩))
        have hshift := h_u_shift h h'' hh_lift hh''_lift t
        rw [h1, h2, zero_add] at hshift
        exact sub_eq_zero.mp hshift.symm
      have hhEq : h'' = h := MvPolynomial.algHom_ext hEqX
      apply AlgHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have := AlgHom.congr_fun hhEq p
      simpa [h'', g'] using this
