import Mathlib

/-
Let $n$ and $k$ be positive integers with $k < n$. Let $P(x)$ be a polynomial of degree $n$ with real coefficients, nonzero constant term, and no repeated roots. Suppose that for any real numbers $a_0, a_1, \dots, a_k$ such that the polynomial $a_k x^k + \dots + a_1 x + a_0$ divides $P(x)$, the product $a_0 a_1 \dots a_k$ is zero. Prove that $P(x)$ has a nonreal root.
-/
open scoped Polynomial

private lemma derivative_natDegree_eq (f : ℝ[X]) (hdeg : 1 ≤ f.natDegree) :
    f.derivative.natDegree = f.natDegree - 1 ∧ f.derivative ≠ 0 := by
  have hf_ne : f ≠ 0 := by
    intro h; subst h; simp at hdeg
  have hcoeff_ne : f.derivative.coeff (f.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have h1 : f.natDegree - 1 + 1 = f.natDegree := by omega
    rw [h1]
    refine mul_ne_zero ?_ ?_
    · exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    · positivity
  have hne' : f.derivative ≠ 0 := by
    intro h; rw [h, Polynomial.coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
  have hle : f.natDegree - 1 ≤ f.derivative.natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  have hge : f.derivative.natDegree ≤ f.natDegree - 1 :=
    Polynomial.natDegree_derivative_le f
  exact ⟨by omega, hne'⟩

private lemma rolle_distinct_real_roots (f : ℝ[X])
    (hf_card : f.roots.card = f.natDegree) (hf_nodup : f.roots.Nodup)
    (hdeg : 1 ≤ f.natDegree) :
    f.derivative.roots.card = f.derivative.natDegree ∧
    f.derivative.roots.Nodup ∧ f.derivative ≠ 0 := by
  obtain ⟨hdeg', hne'⟩ := derivative_natDegree_eq f hdeg
  have hf_ne : f ≠ 0 := by
    intro h; subst h; simp at hdeg
  let S : Finset ℝ := f.roots.toFinset
  have hScard : S.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hf_nodup, hf_card]
  let g : Fin f.natDegree ↪o ℝ := S.orderEmbOfFin hScard
  have hg_root : ∀ i : Fin f.natDegree, f.eval (g i) = 0 := by
    intro i
    have hmem : g i ∈ S := S.orderEmbOfFin_mem hScard i
    exact (Polynomial.mem_roots hf_ne).mp (Multiset.mem_toFinset.mp hmem)
  have hex : ∀ i : Fin (f.natDegree - 1),
      ∃ c ∈ Set.Ioo (g ⟨i.1, by omega⟩) (g ⟨i.1 + 1, by omega⟩),
        f.derivative.eval c = 0 := by
    intro i
    have hab : g ⟨i.1, by omega⟩ < g ⟨i.1 + 1, by omega⟩ :=
      g.strictMono (by simp [Fin.lt_def])
    have heq : f.eval (g ⟨i.1, by omega⟩) = f.eval (g ⟨i.1 + 1, by omega⟩) := by
      rw [hg_root, hg_root]
    obtain ⟨c, hcIoo, hcderiv⟩ := exists_deriv_eq_zero hab f.continuousOn heq
    refine ⟨c, hcIoo, ?_⟩
    rwa [Polynomial.deriv] at hcderiv
  let c : Fin (f.natDegree - 1) → ℝ := fun i => Classical.choose (hex i)
  have hc_spec : ∀ i : Fin (f.natDegree - 1),
      c i ∈ Set.Ioo (g ⟨i.1, by omega⟩) (g ⟨i.1 + 1, by omega⟩) ∧
      f.derivative.eval (c i) = 0 := fun i => Classical.choose_spec (hex i)
  have hc_strict : StrictMono c := by
    intro i j hij
    have h1 : c i < g ⟨i.1 + 1, by omega⟩ := (hc_spec i).1.2
    have h2 : g ⟨i.1 + 1, by omega⟩ ≤ g ⟨j.1, by omega⟩ :=
      g.monotone (by simp only [Fin.le_def]; exact hij)
    have h3 : g ⟨j.1, by omega⟩ < c j := (hc_spec j).1.1
    linarith
  let T : Finset ℝ := Finset.univ.image c
  have hTcard : T.card = f.natDegree - 1 := by
    rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_univ, Fintype.card_fin]
  have hTsub : T ⊆ f.derivative.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne').mpr (hc_spec i).2)
  have h1 : f.natDegree - 1 ≤ f.derivative.roots.toFinset.card :=
    hTcard ▸ Finset.card_le_card hTsub
  have h2 : f.derivative.roots.toFinset.card ≤ f.derivative.roots.card :=
    Multiset.toFinset_card_le f.derivative.roots
  have h3 : f.derivative.roots.card ≤ f.derivative.natDegree :=
    Polynomial.card_roots' f.derivative
  have hcard' : f.derivative.roots.card = f.derivative.natDegree := by omega
  have htoFinset_eq : f.derivative.roots.toFinset.card = f.derivative.roots.card := by omega
  have hnodup' : f.derivative.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp htoFinset_eq
  exact ⟨hcard', hnodup', hne'⟩

private lemma iterate_derivative_distinct_real_roots (m : ℕ) :
    ∀ f : ℝ[X], f ≠ 0 → f.roots.card = f.natDegree → f.roots.Nodup → m ≤ f.natDegree →
      ((Polynomial.derivative)^[m] f).natDegree = f.natDegree - m ∧
      ((Polynomial.derivative)^[m] f).roots.card = f.natDegree - m ∧
      ((Polynomial.derivative)^[m] f).roots.Nodup ∧
      (Polynomial.derivative)^[m] f ≠ 0 := by
  induction m with
  | zero =>
    intro f hf hcard hnodup _
    simpa using ⟨hcard, hnodup, hf⟩
  | succ m ih =>
    intro f hf hcard hnodup hm
    obtain ⟨hg_deg, hg_card, hg_nodup, hg_ne⟩ := ih f hf hcard hnodup (by omega)
    set g := (Polynomial.derivative)^[m] f
    have hg_deg_pos : 1 ≤ g.natDegree := by omega
    obtain ⟨hdeg', hne'⟩ := derivative_natDegree_eq g hg_deg_pos
    obtain ⟨hcard', hnodup', _⟩ := rolle_distinct_real_roots g (by omega) hg_nodup hg_deg_pos
    rw [Function.iterate_succ_apply']
    exact ⟨by rw [hdeg']; omega, by rw [hcard', hdeg']; omega, hnodup', hne'⟩

private lemma coeff_iterate_derivative_eq_zero :
    ∀ (m n : ℕ) (f : ℝ[X]), f.coeff (n + m) = 0 →
      ((Polynomial.derivative)^[m] f).coeff n = 0 := by
  intro m
  induction m with
  | zero =>
    intro n f h; simpa using h
  | succ m ih =>
    intro n f h
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative]
    have h' : ((Polynomial.derivative)^[m] f).coeff (n + 1) = 0 :=
      ih (n + 1) f (by convert h using 2; omega)
    rw [h', zero_mul]

private lemma no_two_consecutive_zero_coeffs (f : ℝ[X]) (hf : f ≠ 0)
    (hf_card : f.roots.card = f.natDegree) (hf_nodup : f.roots.Nodup)
    (m : ℕ) (hm : m + 1 ≤ f.natDegree)
    (h0 : f.coeff m = 0) (h1 : f.coeff (m + 1) = 0) : False := by
  obtain ⟨_, _, hg_nodup, hg_ne⟩ :=
    iterate_derivative_distinct_real_roots m f hf hf_card hf_nodup (by omega)
  set g := (Polynomial.derivative)^[m] f
  have hg0 : g.coeff 0 = 0 :=
    coeff_iterate_derivative_eq_zero m 0 f (by simpa using h0)
  have hg1 : g.coeff 1 = 0 :=
    coeff_iterate_derivative_eq_zero m 1 f (by simpa [add_comm] using h1)
  have hdvd : (Polynomial.X : ℝ[X]) ^ 2 ∣ g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    match d with
    | 0 => exact hg0
    | 1 => exact hg1
    | _ + 2 => omega
  have hdvd0 : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 ∣ g := by
    simpa using hdvd
  have hmult : 2 ≤ g.rootMultiplicity 0 :=
    (Polynomial.le_rootMultiplicity_iff hg_ne).mpr hdvd0
  have hcount : 2 ≤ g.roots.count 0 := by
    rwa [Polynomial.count_roots]
  have hle1 : g.roots.count 0 ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp hg_nodup 0
  omega

theorem PBAdvanced026
    (P : ℝ[X]) (hP : P.coeff 0 ≠ 0) (hP' : (P.aroots ℂ).Nodup)
    (k : ℕ) (hk : 0 < k) (hkn : k < P.natDegree)
    (H : ∀ Q, Q ∣ P → Q.natDegree ≤ k →
      ∏ i ∈ Finset.range k.succ, Q.coeff i = 0) :
    ∃ z, z.im ≠ 0 ∧ z ∈ P.aroots ℂ := by
  by_contra hall
  have hreal : ∀ z ∈ P.aroots ℂ, z.im = 0 := fun z hz =>
    by_contra fun him => hall ⟨z, him, hz⟩
  have hPne : P ≠ 0 := fun h => by subst h; simp at hP
  have hcard_aroots : (P.aroots ℂ).card = P.natDegree :=
    IsAlgClosed.card_aroots_eq_natDegree
  let R : Finset ℝ := (P.aroots ℂ).toFinset.image Complex.re
  have hR_card : R.card = P.natDegree := by
    rw [Finset.card_image_of_injOn, Multiset.toFinset_card_of_nodup hP', hcard_aroots]
    intro z1 hz1 z2 hz2 hre
    have h1 := hreal z1 (Multiset.mem_toFinset.mp hz1)
    have h2 := hreal z2 (Multiset.mem_toFinset.mp hz2)
    exact Complex.ext hre (h1.trans h2.symm)
  have hR_root : ∀ r ∈ R, P.IsRoot r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨z, hz, rfl⟩
    have hz_mem : z ∈ P.aroots ℂ := Multiset.mem_toFinset.mp hz
    have hzim : z.im = 0 := hreal z hz_mem
    have hz_eq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hzim])
    have haeval : Polynomial.aeval z P = 0 := (Polynomial.mem_aroots.mp hz_mem).2
    rw [← hz_eq] at haeval
    have hcast : ((P.eval z.re : ℝ) : ℂ) = 0 := by
      have h1 : Polynomial.aeval ((z.re : ℝ) : ℂ) P = ((P.eval z.re : ℝ) : ℂ) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
        push_cast
        rfl
      rw [← h1]
      exact haeval
    exact Complex.ofReal_eq_zero.mp hcast
  have hR_ne_zero : ∀ r ∈ R, r ≠ 0 := by
    intro r hr h0
    subst h0
    have h := hR_root 0 hr
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at h
    exact hP h
  obtain ⟨A, hAR, hAcard⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ R.card)
  have hprod_dvd : ∀ S ⊆ R, (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) ∣ P := by
    intro S hSR
    apply Finset.prod_dvd_of_coprime
    · intro a ha b hb hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
    · intro r hr
      exact Polynomial.dvd_iff_isRoot.mpr (hR_root r (hSR hr))
  let Q : ℝ → ℝ[X] := fun r => ∏ x ∈ A.erase r, (Polynomial.X - Polynomial.C x)
  have hex_zero : ∀ r ∈ A, ∃ j ∈ Finset.Ioo 0 k, (Q r).coeff j = 0 := by
    intro r hr
    have hQmonic : (Q r).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)
    have hQdeg : (Q r).natDegree = k := by
      dsimp only [Q]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)]
      simp [Finset.card_erase_of_mem hr, hAcard]
    have hQdvd : Q r ∣ P := hprod_dvd (A.erase r) ((Finset.erase_subset r A).trans hAR)
    have hprod0 : ∏ i ∈ Finset.range k.succ, (Q r).coeff i = 0 :=
      H (Q r) hQdvd (le_of_eq hQdeg)
    obtain ⟨j, hj_range, hj_zero⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hj_ne0 : j ≠ 0 := by
      intro h0
      subst h0
      have heval0 : (Q r).eval 0 = 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hj_zero
      have heval_prod : (Q r).eval 0 = ∏ x ∈ A.erase r, (0 - x) := by
        simp [Q, Polynomial.eval_prod]
      rw [heval_prod] at heval0
      obtain ⟨x, hx, hx0⟩ := Finset.prod_eq_zero_iff.mp heval0
      have hxR : x ∈ R := hAR (Finset.erase_subset r A hx)
      exact hR_ne_zero x hxR (by linarith)
    have hj_nek : j ≠ k := by
      intro hk_eq
      rw [hk_eq] at hj_zero
      have hlead : (Q r).coeff k = 1 := by
        rw [← hQdeg]; exact hQmonic.leadingCoeff
      linarith
    refine ⟨j, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hj_zero⟩
    · omega
    · have := Finset.mem_range.mp hj_range; omega
  let f : ℝ → ℕ := fun r => if hr : r ∈ A then Classical.choose (hex_zero r hr) else 0
  have hf_maps : Set.MapsTo f (A : Set ℝ) (Finset.Ioo 0 k : Set ℕ) := by
    intro r hr
    simp only [Finset.mem_coe] at hr ⊢
    simp only [f, dif_pos hr]
    exact (Classical.choose_spec (hex_zero r hr)).1
  have hcard_lt : (Finset.Ioo 0 k).card < A.card := by
    rw [Nat.card_Ioo, hAcard]; omega
  obtain ⟨r1, hr1, r2, hr2, hr12, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hf_maps
  set j := f r1
  have hj_mem : j ∈ Finset.Ioo 0 k := by
    simpa [j, f, dif_pos hr1] using (Classical.choose_spec (hex_zero r1 hr1)).1
  have hj1 : (Q r1).coeff j = 0 := by
    simpa [j, f, dif_pos hr1] using (Classical.choose_spec (hex_zero r1 hr1)).2
  have hj2 : (Q r2).coeff j = 0 := by
    have : f r2 = j := hfeq.symm
    simpa [← this, f, dif_pos hr2] using (Classical.choose_spec (hex_zero r2 hr2)).2
  obtain ⟨hj_pos, hj_lt⟩ := Finset.mem_Ioo.mp hj_mem
  let T : Finset ℝ := (A.erase r1).erase r2
  let F : ℝ[X] := ∏ x ∈ T, (Polynomial.X - Polynomial.C x)
  have hQ1_eq : Q r1 = (Polynomial.X - Polynomial.C r2) * F := by
    dsimp only [Q, F, T]
    have hr2_mem : r2 ∈ A.erase r1 := Finset.mem_erase.mpr ⟨hr12.symm, hr2⟩
    exact (Finset.mul_prod_erase (A.erase r1) (fun x => Polynomial.X - Polynomial.C x) hr2_mem).symm
  have hQ2_eq : Q r2 = (Polynomial.X - Polynomial.C r1) * F := by
    dsimp only [Q, F, T]
    rw [Finset.erase_right_comm]
    have hr1_mem : r1 ∈ A.erase r2 := Finset.mem_erase.mpr ⟨hr12, hr1⟩
    exact (Finset.mul_prod_erase (A.erase r2) (fun x => Polynomial.X - Polynomial.C x) hr1_mem).symm
  set m := j - 1
  have hj_eq : j = m + 1 := by omega
  have hcoeff_mul : ∀ a : ℝ, ((Polynomial.X - Polynomial.C a) * F).coeff (m + 1) =
      F.coeff m - a * F.coeff (m + 1) := by
    intro a
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  have heq1 : F.coeff m - r2 * F.coeff (m + 1) = 0 := by
    rw [← hcoeff_mul r2, ← hQ1_eq, ← hj_eq]; exact hj1
  have heq2 : F.coeff m - r1 * F.coeff (m + 1) = 0 := by
    rw [← hcoeff_mul r1, ← hQ2_eq, ← hj_eq]; exact hj2
  have hFm1 : F.coeff (m + 1) = 0 := by
    have hdiff : (r1 - r2) * F.coeff (m + 1) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hr12)
  have hFm : F.coeff m = 0 := by
    rw [hFm1, mul_zero, sub_zero] at heq1
    exact heq1
  have hFmonic : F.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)
  have hFne : F ≠ 0 := hFmonic.ne_zero
  have hTcard : T.card = k - 1 := by
    have hr2_mem : r2 ∈ A.erase r1 := Finset.mem_erase.mpr ⟨hr12.symm, hr2⟩
    dsimp only [T]
    rw [Finset.card_erase_of_mem hr2_mem, Finset.card_erase_of_mem hr1, hAcard]
    omega
  have hFdeg : F.natDegree = k - 1 := by
    dsimp only [F]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)]
    simp [hTcard]
  have hFroots : F.roots = T.val := Polynomial.roots_prod_X_sub_C T
  have hFroots_card : F.roots.card = F.natDegree := by
    rw [hFroots, hFdeg]; exact hTcard
  have hFroots_nodup : F.roots.Nodup := by
    rw [hFroots]; exact T.nodup
  exact no_two_consecutive_zero_coeffs F hFne hFroots_card hFroots_nodup m (by omega) hFm hFm1
