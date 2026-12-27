import Mathlib

open Polynomial

private lemma countable_polynomial {K : Type*} [Semiring K] [Countable K] :
    Countable K[X] := by
  let f : K[X] → List K := fun p => List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i)
  have hf : Function.Injective f := by
    intro p q hpq
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have h := congrArg List.length hpq
      simpa [f] using h
    have hdeg : p.natDegree = q.natDegree := Nat.succ.inj hlen
    ext n
    by_cases hn : n < p.natDegree + 1
    · have hget : (f p)[n]'(by simp [f, hn]) = (f q)[n]'(by simp [f, ← hdeg, hn]) := by
        simp [hpq]
      dsimp only [f] at hget
      rw [List.getElem_ofFn, List.getElem_ofFn] at hget
      exact hget
    · have hp : p.natDegree < n := by omega
      have hq : q.natDegree < n := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hp, Polynomial.coeff_eq_zero_of_natDegree_lt hq]
  exact Function.Injective.countable hf

private lemma subfield_closure_union_singleton_frac {F : Type*} [Field F] (K : Subfield F) (a : F) :
    ∀ x ∈ Subfield.closure ((K : Set F) ∪ {a}),
      ∃ p q : K[X], Polynomial.eval₂RingHom K.subtype a q ≠ 0 ∧
        x = Polynomial.eval₂RingHom K.subtype a p / Polynomial.eval₂RingHom K.subtype a q := by
  let ev : K[X] →+* F := Polynomial.eval₂RingHom K.subtype a
  let S : Subfield F :=
    { carrier := { x : F | ∃ p q : K[X], ev q ≠ 0 ∧ x = ev p / ev q }
      zero_mem' := ⟨0, 1, by simp [ev], by simp [ev]⟩
      one_mem' := ⟨1, 1, by simp [ev], by simp [ev]⟩
      add_mem' := by
        rintro x y ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, ?_, ?_⟩
        · rw [map_mul]; exact mul_ne_zero hq₁ hq₂
        · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]
          ring
      neg_mem' := by
        rintro x ⟨p, q, hq, rfl⟩
        exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩
      mul_mem' := by
        rintro x y ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * p₂, q₁ * q₂, ?_, ?_⟩
        · rw [map_mul]; exact mul_ne_zero hq₁ hq₂
        · rw [map_mul, map_mul, div_mul_div_comm]
      inv_mem' := by
        rintro x ⟨p, q, hq, rfl⟩
        by_cases hp : ev p = 0
        · refine ⟨0, 1, by simp [ev], ?_⟩
          simp [hp]
        · exact ⟨q, p, hp, inv_div _ _⟩ }
  have hle : Subfield.closure ((K : Set F) ∪ {a}) ≤ S := by
    rw [Subfield.closure_le]
    rintro x (hx | rfl)
    · refine ⟨Polynomial.C ⟨x, hx⟩, 1, by simp [ev], ?_⟩
      simp [ev]
    · refine ⟨Polynomial.X, 1, by simp [ev], ?_⟩
      simp [ev]
  intro x hx
  exact hle hx

private lemma extend_ringHom_of_kernel_eq {F : Type*} [Field F] (K L : Subfield F) (a : F)
    (hKL : L ≤ Subfield.closure ((K : Set F) ∪ {a})) (φ : K →+* ℂ) (z : ℂ)
    (hz : ∀ g : K[X], Polynomial.eval₂RingHom K.subtype a g = 0 ↔
      Polynomial.eval₂RingHom φ z g = 0) :
    Nonempty (L →+* ℂ) := by
  classical
  let ev : K[X] →+* F := Polynomial.eval₂RingHom K.subtype a
  let ev' : K[X] →+* ℂ := Polynomial.eval₂RingHom φ z
  have hfrac : ∀ x : L, ∃ pq : K[X] × K[X], ev pq.2 ≠ 0 ∧ (x : F) = ev pq.1 / ev pq.2 := by
    intro x
    obtain ⟨p, q, hq, hx⟩ := subfield_closure_union_singleton_frac K a x.1 (hKL x.2)
    exact ⟨(p, q), hq, hx⟩
  let P : L → K[X] := fun x => (Classical.choose (hfrac x)).1
  let Q : L → K[X] := fun x => (Classical.choose (hfrac x)).2
  have hQ : ∀ x : L, ev (Q x) ≠ 0 := fun x => (Classical.choose_spec (hfrac x)).1
  have hPQ : ∀ x : L, (x : F) = ev (P x) / ev (Q x) := fun x => (Classical.choose_spec (hfrac x)).2
  let f : L → ℂ := fun x => ev' (P x) / ev' (Q x)
  have hf_eq : ∀ (x : L) (p q : K[X]), ev q ≠ 0 → (x : F) = ev p / ev q →
      f x = ev' p / ev' q := by
    intro x p q hq hx
    have heq : ev (P x) / ev (Q x) = ev p / ev q := (hPQ x).symm.trans hx
    have hcross : ev (P x * q - p * Q x) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff (hQ x) hq).mp heq
    have hcross' : ev' (P x * q - p * Q x) = 0 := (hz _).mp hcross
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at hcross'
    have hQ' : ev' (Q x) ≠ 0 := mt (hz (Q x)).mpr (hQ x)
    have hq' : ev' q ≠ 0 := mt (hz q).mpr hq
    exact (div_eq_div_iff hQ' hq').mpr hcross'
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }⟩
  · have := hf_eq 1 1 1 (by simp [ev]) (by simp [ev])
    simpa [ev'] using this
  · intro x y
    dsimp only
    have hq : ev (Q x * Q y) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hQ x) (hQ y)
    have hxy : ((x * y : L) : F) = ev (P x * P y) / ev (Q x * Q y) := by
      rw [Subfield.coe_mul, hPQ x, hPQ y, map_mul, map_mul, div_mul_div_comm]
    rw [hf_eq (x * y) (P x * P y) (Q x * Q y) hq hxy, map_mul, map_mul, div_mul_div_comm]
  · have := hf_eq 0 0 1 (by simp [ev]) (by simp [ev])
    simpa [ev'] using this
  · intro x y
    dsimp only
    have hq : ev (Q x * Q y) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hQ x) (hQ y)
    have hxy : ((x + y : L) : F) = ev (P x * Q y + P y * Q x) / ev (Q x * Q y) := by
      rw [Subfield.coe_add, hPQ x, hPQ y, map_add, map_mul, map_mul, map_mul,
        div_add_div _ _ (hQ x) (hQ y)]
      ring
    have hQx' : ev' (Q x) ≠ 0 := mt (hz (Q x)).mpr (hQ x)
    have hQy' : ev' (Q y) ≠ 0 := mt (hz (Q y)).mpr (hQ y)
    rw [hf_eq (x + y) (P x * Q y + P y * Q x) (Q x * Q y) hq hxy,
      map_add, map_mul, map_mul, map_mul, div_add_div _ _ hQx' hQy']
    ring

private lemma exists_complex_kernel_eq {F : Type*} [Field F] (K : Subfield F) [Countable K]
    (a : F) (φ : K →+* ℂ) :
    ∃ z : ℂ, ∀ g : K[X], Polynomial.eval₂RingHom K.subtype a g = 0 ↔
      Polynomial.eval₂RingHom φ z g = 0 := by
  classical
  let ev : K[X] →+* F := Polynomial.eval₂RingHom K.subtype a
  by_cases halg : ∃ p : K[X], p ≠ 0 ∧ ev p = 0
  · let P : ℕ → Prop := fun n => ∃ p : K[X], p ≠ 0 ∧ ev p = 0 ∧ p.natDegree = n
    have hex : ∃ n, P n := by
      rcases halg with ⟨p, hp0, hpev⟩
      exact ⟨p.natDegree, p, hp0, hpev, rfl⟩
    let n := Nat.find hex
    obtain ⟨p, hp0, hpev, hpdeg⟩ := Nat.find_spec hex
    have hdeg_ne : p.natDegree ≠ 0 := by
      intro h0
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : p.coeff 0 ≠ 0 := by
        intro hc
        apply hp0
        rw [hpC, hc, map_zero]
      have : ev p ≠ 0 := by
        rw [hpC]
        simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact mt (fun h => Subtype.ext h) hc0
      exact this hpev
    have hdvd_iff : ∀ g : K[X], ev g = 0 ↔ p ∣ g := by
      intro g
      constructor
      · intro hgev
        have hrem_ev : ev (g % p) = 0 := by
          have hdiv := EuclideanDomain.div_add_mod g p
          have hev_div := congrArg ev hdiv
          rw [map_add, map_mul, hpev, zero_mul, zero_add, hgev] at hev_div
          exact hev_div
        have hrem_zero : g % p = 0 := by
          by_contra hr0
          have hlt : (g % p).natDegree < n := by
            dsimp only [n]
            rw [← hpdeg]
            exact Polynomial.natDegree_mod_lt g hdeg_ne
          exact Nat.find_min hex hlt ⟨g % p, hr0, hrem_ev, rfl⟩
        refine ⟨g / p, ?_⟩
        have hdiv := EuclideanDomain.div_add_mod g p
        rw [hrem_zero, add_zero] at hdiv
        exact hdiv.symm
      · rintro ⟨h, rfl⟩
        rw [map_mul, hpev, zero_mul]
    have hmap_deg : (p.map φ).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective φ.injective, Polynomial.degree_eq_natDegree hp0]
      intro h
      exact hdeg_ne (WithBot.coe_eq_coe.mp h)
    obtain ⟨z, hzroot⟩ := IsAlgClosed.exists_root (p.map φ) hmap_deg
    have hzp : Polynomial.eval₂RingHom φ z p = 0 := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hzroot
      exact hzroot
    refine ⟨z, fun g => ⟨?_, ?_⟩⟩
    · intro hgev
      obtain ⟨h, rfl⟩ := (hdvd_iff g).mp hgev
      rw [map_mul, hzp, zero_mul]
    · contrapose
      intro hgev
      let d := EuclideanDomain.gcd p g
      have hdp : d ∣ p := EuclideanDomain.gcd_dvd_left p g
      have hdg : d ∣ g := EuclideanDomain.gcd_dvd_right p g
      have hevd : ev d ≠ 0 := by
        intro hd0
        have hpd : p ∣ d := (hdvd_iff d).mp hd0
        exact hgev ((hdvd_iff g).mpr (dvd_trans hpd hdg))
      obtain ⟨h, hh⟩ := hdp
      have hevh : ev h = 0 := by
        have hmul : ev d * ev h = 0 := by rw [← map_mul, ← hh, hpev]
        exact (mul_eq_zero.mp hmul).resolve_left hevd
      obtain ⟨k, hk⟩ := (hdvd_iff h).mp hevh
      have hdk : d * k = 1 := by
        have hp_eq : p * (d * k) = p * 1 := by
          calc p * (d * k) = d * (p * k) := by ring
            _ = d * h := by rw [← hk]
            _ = p := hh.symm
            _ = p * 1 := (mul_one p).symm
        exact mul_left_cancel₀ hp0 hp_eq
      have hbez : (1 : K[X]) = (p * EuclideanDomain.gcdA p g + g * EuclideanDomain.gcdB p g) * k := by
        rw [← EuclideanDomain.gcd_eq_gcd_ab p g, hdk]
      intro hgz
      have h10 := congrArg (Polynomial.eval₂RingHom φ z) hbez
      rw [map_one, map_mul, map_add, map_mul, map_mul, hzp, hgz] at h10
      simp at h10
  · push_neg at halg
    haveI : Countable K[X] := countable_polynomial
    let A : Set ℂ := ⋃ p : {p : K[X] // p ≠ 0}, {z : ℂ | Polynomial.eval₂RingHom φ z p.1 = 0}
    have hA : A.Countable := by
      refine Set.countable_iUnion fun p => ?_
      have hmap0 : p.1.map φ ≠ 0 := by
        intro h
        apply p.2
        exact Polynomial.map_injective φ φ.injective (by simpa using h)
      have hsub : {z : ℂ | Polynomial.eval₂RingHom φ z p.1 = 0} ⊆
          ((p.1.map φ).roots.toFinset : Set ℂ) := by
        intro z hz
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap0,
          Polynomial.IsRoot.def, Polynomial.eval_map]
        exact hz
      exact ((p.1.map φ).roots.toFinset.finite_toSet.subset hsub).countable
    have hne : ∃ z : ℂ, z ∉ A := by
      by_contra hall
      push_neg at hall
      have huniv : (Set.univ : Set ℂ) = A := (Set.eq_univ_of_forall hall).symm
      exact not_countable_complex (huniv ▸ hA)
    obtain ⟨z, hzA⟩ := hne
    refine ⟨z, fun g => ?_⟩
    by_cases hg : g = 0
    · subst hg; simp
    · have h1 : ev g ≠ 0 := halg g hg
      have h2 : Polynomial.eval₂RingHom φ z g ≠ 0 := by
        intro hz0
        apply hzA
        exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hz0⟩
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

private lemma countable_and_embed_subfield_finset {F : Type*} [Field F] [CharZero F]
    (s : Finset F) :
    Countable (Subfield.closure (s : Set F)) ∧
      Nonempty (Subfield.closure (s : Set F) →+* ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : Subfield.closure ((∅ : Finset F) : Set F) = ⊥ := by
      simp
    rw [hbot]
    let f : ℚ →+* (⊥ : Subfield F) :=
      (Rat.castHom F).codRestrict (⊥ : Subfield F) (fun q => by
        simpa using SubfieldClass.ratCast_mem (⊥ : Subfield F) q)
    have hf_bij : Function.Bijective f := by
      refine ⟨f.injective, ?_⟩
      intro x
      have hle : (⊥ : Subfield F) ≤ (Rat.castHom F).fieldRange := bot_le
      obtain ⟨q, hq⟩ := hle x.2
      exact ⟨q, Subtype.ext hq⟩
    let e : (⊥ : Subfield F) ≃+* ℚ := (RingEquiv.ofBijective f hf_bij).symm
    exact ⟨Function.Injective.countable e.injective, ⟨(Rat.castHom ℂ).comp e.toRingHom⟩⟩
  | @insert a s has ih =>
    rcases ih with ⟨hcntK, ⟨φ⟩⟩
    let K : Subfield F := Subfield.closure (s : Set F)
    let L : Subfield F := Subfield.closure ((insert a s : Finset F) : Set F)
    have hKL : L ≤ Subfield.closure ((K : Set F) ∪ {a}) := by
      rw [Subfield.closure_le]
      intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hxs
      · exact Subfield.subset_closure (Or.inr rfl)
      · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure hxs))
    haveI : Countable K := hcntK
    haveI : Countable K[X] := countable_polynomial
    have hcntL : Countable L := by
      let ev : K[X] →+* F := Polynomial.eval₂RingHom K.subtype a
      let g : K[X] × K[X] → L := fun pq =>
        if h : ev pq.1 / ev pq.2 ∈ L then ⟨ev pq.1 / ev pq.2, h⟩ else 0
      have hg : Function.Surjective g := by
        intro x
        obtain ⟨p, q, _, hx⟩ := subfield_closure_union_singleton_frac K a x.1 (hKL x.2)
        refine ⟨(p, q), ?_⟩
        have hmem : ev p / ev q ∈ L := hx ▸ x.2
        simp only [g, dif_pos hmem]
        exact Subtype.ext hx.symm
      exact hg.countable
    obtain ⟨z, hz⟩ := exists_complex_kernel_eq K a φ
    exact ⟨hcntL, extend_ringHom_of_kernel_eq K L a hKL φ z hz⟩

/- Prove that every finitely generated extension of $\mathbb{Q}$ can be embeded into $\mathbb{C}$-/
theorem exists_algHom_complex_injective {F : Type} [Field F] [Algebra ℚ F]
    (h : (⊤ : IntermediateField ℚ F).FG) : ∃ f : F →ₐ[ℚ] ℂ, Function.Injective f := by
  classical
  rw [IntermediateField.fg_def] at h
  obtain ⟨t, htfin, htop⟩ := h
  let s : Finset F := htfin.toFinset
  have hs_top : Subfield.closure (s : Set F) = ⊤ := by
    let M : IntermediateField ℚ F :=
      { Subfield.closure (s : Set F) with
        algebraMap_mem' := fun q => by
          have hq : algebraMap ℚ F q = (q : F) := by
            simp
          rw [hq]
          exact SubfieldClass.ratCast_mem (Subfield.closure (s : Set F)) q }
    have htle : (⊤ : IntermediateField ℚ F) ≤ M := by
      rw [← htop, IntermediateField.adjoin_le_iff]
      intro x hx
      exact Subfield.subset_closure (by simpa [s] using hx)
    rw [eq_top_iff]
    intro x _
    exact htle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField ℚ F))
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  obtain ⟨_, ⟨φ⟩⟩ := countable_and_embed_subfield_finset s
  let toSub : F →+* Subfield.closure (s : Set F) :=
    { toFun := fun x => ⟨x, by rw [hs_top]; trivial⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let f0 : F →+* ℂ := φ.comp toSub
  let f : F →ₐ[ℚ] ℂ :=
    { f0 with
      commutes' := fun q => by
        have h1 : algebraMap ℚ F q = (q : F) := by simp
        have h2 : algebraMap ℚ ℂ q = (q : ℂ) := by simp
        rw [h1, h2]
        exact map_ratCast f0 q }
  exact ⟨f, f.injective⟩
