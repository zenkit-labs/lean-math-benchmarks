import Mathlib

structure peaceful_rooks (n : ℕ) : Type where
  carrier :  Matrix (Fin n) (Fin n) Bool
  is_peaceful_row : ∀ i, List.count true (List.ofFn (fun j => carrier i j)) = 1
  is_peaceful_col : ∀ j, List.count true (List.ofFn (fun i => carrier i j)) = 1
deriving Fintype

noncomputable abbrev imo_2014_p2_solution : ℕ → ℕ := fun n => Nat.sqrt n

private lemma count_true_ofFn : ∀ {n : ℕ} (f : Fin n → Bool),
    List.count true (List.ofFn f) = (Finset.univ.filter (fun i : Fin n => f i = true)).card := by
  intro n
  induction n with
  | zero =>
    intro f
    simp
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.count_cons, ih (fun i => f i.succ)]
    simp only [Finset.card_filter]
    conv_rhs => rw [Fin.sum_univ_succ]
    cases f 0 <;> simp [Nat.add_comm]

private lemma peaceful_rooks_to_perm {n : ℕ} (r : peaceful_rooks n) :
    ∃ π : Fin n → Fin n, Function.Injective π ∧ ∀ i j, r.carrier i j = true ↔ π i = j := by
  have hrow : ∀ i : Fin n, ∃ j : Fin n, ∀ j' : Fin n, r.carrier i j' = true ↔ j' = j := by
    intro i
    have hcard : (Finset.univ.filter (fun j : Fin n => r.carrier i j = true)).card = 1 := by
      rw [← count_true_ofFn]
      exact r.is_peaceful_row i
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    refine ⟨j, fun j' => ?_⟩
    have hmem : j' ∈ Finset.univ.filter (fun j'' : Fin n => r.carrier i j'' = true) ↔
        j' ∈ ({j} : Finset (Fin n)) := by
      rw [hj]
    simpa using hmem
  have hcol : ∀ j : Fin n, ∀ i₁ i₂ : Fin n,
      r.carrier i₁ j = true → r.carrier i₂ j = true → i₁ = i₂ := by
    intro j i₁ i₂ h1 h2
    have hcard : (Finset.univ.filter (fun i : Fin n => r.carrier i j = true)).card = 1 := by
      rw [← count_true_ofFn]
      exact r.is_peaceful_col j
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
    have hmem1 : i₁ ∈ ({i₀} : Finset (Fin n)) := by rw [← hi₀]; simp [h1]
    have hmem2 : i₂ ∈ ({i₀} : Finset (Fin n)) := by rw [← hi₀]; simp [h2]
    simp only [Finset.mem_singleton] at hmem1 hmem2
    exact hmem1.trans hmem2.symm
  let π : Fin n → Fin n := fun i => Classical.choose (hrow i)
  have hπ_spec : ∀ i j, r.carrier i j = true ↔ π i = j := by
    intro i j
    exact (Classical.choose_spec (hrow i) j).trans eq_comm
  refine ⟨π, ?_, hπ_spec⟩
  intro i₁ i₂ heq
  have h1 : r.carrier i₁ (π i₁) = true := (hπ_spec i₁ (π i₁)).mpr rfl
  have h2 : r.carrier i₂ (π i₁) = true := (hπ_spec i₂ (π i₁)).mpr heq.symm
  exact hcol (π i₁) i₁ i₂ h1 h2

private def mkPeacefulRooks {n : ℕ} (π : Fin n → Fin n) (hbij : Function.Bijective π) :
    peaceful_rooks n where
  carrier i j := decide (π i = j)
  is_peaceful_row i := by
    rw [count_true_ofFn]
    have hfilt : Finset.univ.filter (fun j : Fin n => decide (π i = j) = true) = {π i} := by
      ext j
      simp [eq_comm]
    rw [hfilt, Finset.card_singleton]
  is_peaceful_col j := by
    rw [count_true_ofFn]
    obtain ⟨i₀, hi₀⟩ := hbij.2 j
    have hfilt : Finset.univ.filter (fun i : Fin n => decide (π i = j) = true) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · intro h; exact hbij.1 (h.trans hi₀.symm)
      · intro h; rw [h, hi₀]
    rw [hfilt, Finset.card_singleton]

private lemma fin_add_val_of_lt {n : ℕ} (a b : Fin n) (h : a.val + b.val < n) :
    (a + b).val = a.val + b.val := by
  change (a.val + b.val) % n = a.val + b.val
  exact Nat.mod_eq_of_lt h

private lemma block_cover_closed {n k : ℕ} [NeZero n]
    (hk_ge2 : 2 ≤ k) (hsq : k * k = n)
    (S : Finset (Fin n)) (hScard : S.card = k)
    (hSuniv : S.biUnion (fun c => (Finset.univ.filter (fun l : Fin n => l.val < k)).image (fun l => c - l)) = Finset.univ) :
    ∀ c ∈ S, c + (⟨k, by nlinarith⟩ : Fin n) ∈ S := by
  have hk_lt_n : k < n := by nlinarith
  let K : Finset (Fin n) := Finset.univ.filter (fun l : Fin n => l.val < k)
  let B : Fin n → Finset (Fin n) := fun c => K.image (fun l => c - l)
  have hK_card : K.card = k := by
    let emb : Fin k → Fin n := fun t => ⟨t.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun a b h =>
      Fin.ext (show a.val = b.val from congrArg (Fin.val : Fin n → ℕ) h)
    have hK_eq : K = Finset.univ.image emb := by
      ext x
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
      · rintro ⟨t, rfl⟩; exact t.isLt
    rw [hK_eq, Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
  have hB_card : ∀ c : Fin n, (B c).card = k := by
    intro c
    have hinj : Function.Injective (fun l : Fin n => c - l) := fun a b h => by
      dsimp at h
      rw [← sub_sub_cancel c a, h, sub_sub_cancel]
    rw [Finset.card_image_of_injective _ hinj, hK_card]
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint B := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_iff_inter_eq_empty]
    by_contra hinter
    have hinter_pos : 0 < (B c₁ ∩ B c₂).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hinter)
    have hunion_lt : (B c₁ ∪ B c₂).card < 2 * k := by
      have h := Finset.card_union_add_card_inter (B c₁) (B c₂)
      rw [hB_card c₁, hB_card c₂] at h
      omega
    let R := (S.erase c₁).erase c₂
    have hRcard : R.card = k - 2 := by
      have hc₂_mem : c₂ ∈ S.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, hc₂⟩
      rw [Finset.card_erase_of_mem hc₂_mem, Finset.card_erase_of_mem hc₁, hScard]
      omega
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ (B c₁ ∪ B c₂) ∪ R.biUnion B := by
      intro x _
      have hx : x ∈ S.biUnion B := by rw [hSuniv]; exact Finset.mem_univ x
      obtain ⟨c', hc'S, hxc'⟩ := Finset.mem_biUnion.mp hx
      by_cases h1 : c' = c₁
      · subst h1; exact Finset.mem_union_left _ (Finset.mem_union_left _ hxc')
      · by_cases h2 : c' = c₂
        · subst h2; exact Finset.mem_union_left _ (Finset.mem_union_right _ hxc')
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c',
            Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hc'S⟩⟩, hxc'⟩)
    have hRbound : (R.biUnion B).card ≤ (k - 2) * k := by
      calc (R.biUnion B).card
          ≤ ∑ x ∈ R, (B x).card := Finset.card_biUnion_le
        _ = ∑ _x ∈ R, k := Finset.sum_congr rfl (fun x _ => hB_card x)
        _ = R.card * k := by simp
        _ = (k - 2) * k := by rw [hRcard]
    have hle : n ≤ (B c₁ ∪ B c₂).card + (R.biUnion B).card := by
      have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      simpa using this
    have hmul : 2 * k + (k - 2) * k = k * k := by
      zify [hk_ge2]
      ring
    omega
  intro c hcS
  let one : Fin n := ⟨1, by omega⟩
  have hy_mem : c + one ∈ S.biUnion B := by rw [hSuniv]; exact Finset.mem_univ _
  obtain ⟨c', hc'S, hy_Bc'⟩ := Finset.mem_biUnion.mp hy_mem
  obtain ⟨l, hlK, hcl⟩ := Finset.mem_image.mp hy_Bc'
  have hl_lt : l.val < k := (Finset.mem_filter.mp hlK).2
  have hc'_eq : c' = c + one + l := by
    calc c' = (c' - l) + l := (sub_add_cancel c' l).symm
      _ = c + one + l := by rw [hcl]
  by_cases hl_small : l.val < k - 1
  · exfalso
    let l' : Fin n := one + l
    have hl'_val : l'.val = 1 + l.val := fin_add_val_of_lt one l (by dsimp [one]; omega)
    have hl'_K : l' ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hc_Bc' : c ∈ B c' := by
      refine Finset.mem_image.mpr ⟨l', hl'_K, ?_⟩
      rw [hc'_eq, add_assoc]
      exact add_sub_cancel_right c (one + l)
    have hc_Bc : c ∈ B c := by
      refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      have h0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by simp)
      rw [h0, sub_zero]
    have hcc' : c = c' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hcS hc'S hne) hc_Bc hc_Bc'
    have hl'_zero : l' = 0 := by
      have : c + l' = c + 0 := by
        calc c + l' = c + one + l := by rw [add_assoc]
          _ = c' := hc'_eq.symm
          _ = c := hcc'.symm
          _ = c + 0 := (add_zero c).symm
      exact add_left_cancel this
    have hval0 : l'.val = 0 := by rw [hl'_zero]; simp
    omega
  · have hl_eq : l.val = k - 1 := by omega
    have hsum_k : one + l = (⟨k, by omega⟩ : Fin n) := by
      apply Fin.ext
      rw [fin_add_val_of_lt one l (by dsimp [one]; omega)]
      dsimp [one]
      omega
    have hc'_k : c' = c + (⟨k, by omega⟩ : Fin n) := by
      rw [hc'_eq, add_assoc, hsum_k]
    rw [← hc'_k]
    exact hc'S

private lemma block_cover_eq_coset {n k : ℕ} [NeZero n]
    (hk_ge2 : 2 ≤ k) (hsq : k * k = n)
    (S : Finset (Fin n)) (hScard : S.card = k)
    (hSuniv : S.biUnion (fun c => (Finset.univ.filter (fun l : Fin n => l.val < k)).image (fun l => c - l)) = Finset.univ)
    (c₀ : Fin n) (hc₀ : c₀ ∈ S) :
    S = Finset.univ.image (fun t : Fin k => c₀ + (⟨t.val * k, by nlinarith [t.isLt]⟩ : Fin n)) := by
  have hk_lt_n : k < n := by nlinarith
  have hk_pos : 0 < k := by omega
  let f : Fin k → Fin n := fun t => c₀ + ⟨t.val * k, by nlinarith [t.isLt]⟩
  have hf_mem : ∀ t : ℕ, (ht : t < k) → c₀ + (⟨t * k, by nlinarith⟩ : Fin n) ∈ S := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : (⟨0 * k, by omega⟩ : Fin n) = 0 := Fin.ext (by simp)
      simpa [h0] using hc₀
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep := block_cover_closed hk_ge2 hsq S hScard hSuniv _ hprev
      have heq_add : (⟨t * k, by nlinarith⟩ : Fin n) + (⟨k, by omega⟩ : Fin n) =
          (⟨(t + 1) * k, by nlinarith⟩ : Fin n) := by
        apply Fin.ext
        rw [fin_add_val_of_lt _ _ (by nlinarith)]
        ring
      simpa [add_assoc, heq_add] using hstep
  have hsub : Finset.univ.image f ⊆ S := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact hf_mem t.val t.isLt
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have hcancel := add_left_cancel h
    have hval := congrArg Fin.val hcancel
    dsimp at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk_pos hval)
  have hcard_eq : (Finset.univ.image f).card = S.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, hScard]
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)).symm

private lemma sqrt_mem_set (n : ℕ) (hn : n ≥ 2) :
    let k := Nat.sqrt n
    k > 0 ∧ ∀ r : peaceful_rooks n, ∃ i j : Fin n,
      i.val + k - 1 < n ∧ i.val + k - 1 < n ∧
      ∀ m l : Fin n, m.val < k ∧ l.val < k → r.carrier (i + m) (j + l) = false := by
  intro k
  haveI : NeZero n := ⟨by omega⟩
  have hk_pos : 0 < k := by
    have : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    omega
  have hk_sq : k * k ≤ n := Nat.sqrt_le n
  have hk_le_n : k ≤ n := by nlinarith
  refine ⟨hk_pos, ?_⟩
  intro r
  obtain ⟨π, hπ_inj, hπ_iff⟩ := peaceful_rooks_to_perm r
  let K : Finset (Fin n) := Finset.univ.filter (fun m : Fin n => m.val < k)
  have hK_card : K.card = k := by
    let emb : Fin k → Fin n := fun t => ⟨t.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun a b h =>
      Fin.ext (show a.val = b.val from congrArg (Fin.val : Fin n → ℕ) h)
    have hK_eq : K = Finset.univ.image emb := by
      ext x
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
      · rintro ⟨t, rfl⟩; exact t.isLt
    rw [hK_eq, Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
  let B : Fin n → Finset (Fin n) := fun c => K.image (fun l => c - l)
  have hB_card : ∀ c : Fin n, (B c).card = k := by
    intro c
    have hinj : Function.Injective (fun l : Fin n => c - l) := fun a b h => by
      dsimp at h
      rw [← sub_sub_cancel c a, h, sub_sub_cancel]
    rw [Finset.card_image_of_injective _ hinj, hK_card]
  let C : Fin n → Finset (Fin n) := fun i => K.image (fun m => π (i + m))
  have hC_card : ∀ i : Fin n, (C i).card = k := by
    intro i
    have hinj : Function.Injective (fun m : Fin n => π (i + m)) := fun a b h =>
      add_left_cancel (hπ_inj h)
    rw [Finset.card_image_of_injective _ hinj, hK_card]
  let Bad : Fin n → Finset (Fin n) := fun i => (C i).biUnion B
  have hBad_sound : ∀ i j : Fin n, j ∉ Bad i →
      ∀ m l : Fin n, m.val < k ∧ l.val < k → r.carrier (i + m) (j + l) = false := by
    intro i j hj m l ⟨hm, hl⟩
    cases hval : r.carrier (i + m) (j + l)
    · rfl
    · exfalso
      have hπeq : π (i + m) = j + l := (hπ_iff _ _).mp hval
      apply hj
      rw [Finset.mem_biUnion]
      refine ⟨π (i + m), Finset.mem_image.mpr ⟨m, by simp [K, hm], rfl⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨l, by simp [K, hl], ?_⟩
      rw [hπeq, add_sub_cancel_right]
  have hBad_card_le : ∀ i : Fin n, (Bad i).card ≤ k * k := by
    intro i
    calc (Bad i).card
        ≤ ∑ c ∈ C i, (B c).card := Finset.card_biUnion_le
      _ = ∑ _c ∈ C i, k := Finset.sum_congr rfl (fun c _ => hB_card c)
      _ = (C i).card * k := by simp
      _ = k * k := by rw [hC_card i]
  by_cases hlt : k * k < n
  · let i₀ : Fin n := ⟨0, by omega⟩
    have hi₀ : i₀.val + k - 1 < n := by dsimp [i₀]; omega
    have hne_univ : Bad i₀ ≠ Finset.univ := by
      intro heq
      have hcard := hBad_card_le i₀
      rw [heq, Finset.card_fin] at hcard
      omega
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ Bad i₀ := by
      by_contra hall
      push_neg at hall
      apply hne_univ
      ext x
      simp [hall x]
    exact ⟨i₀, j, hi₀, hi₀, hBad_sound i₀ j hj⟩
  · have hsq_eq : k * k = n := by omega
    have hk_ge2 : 2 ≤ k := by nlinarith
    have hk_lt_n : k < n := by nlinarith
    by_contra hno
    push_neg at hno
    have hBad_eq_univ : ∀ i : Fin n, i.val + k - 1 < n → Bad i = Finset.univ := by
      intro i hi
      ext j
      simp only [Finset.mem_univ, iff_true]
      by_contra hj
      obtain ⟨m, l, hml, htrue⟩ := hno i j hi hi
      have hfalse := hBad_sound i j hj m l hml
      rw [hfalse] at htrue
      exact htrue rfl
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₀ : i₀.val + k - 1 < n := by dsimp [i₀]; omega
    have hi₁ : i₁.val + k - 1 < n := by dsimp [i₁]; omega
    have hπ1_in_C0 : π i₁ ∈ C i₀ := by
      refine Finset.mem_image.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₁]; omega⟩, ?_⟩
      congr 1
      apply Fin.ext
      rw [fin_add_val_of_lt i₀ i₁ (by dsimp [i₀, i₁]; omega)]
      simp [i₀, i₁]
    have hπ1_in_C1 : π i₁ ∈ C i₁ := by
      refine Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₀]; omega⟩, ?_⟩
      congr 1
      apply Fin.ext
      rw [fin_add_val_of_lt i₁ i₀ (by dsimp [i₀, i₁]; omega)]
      simp [i₀, i₁]
    have hC0_eq_C1 : C i₀ = C i₁ := by
      rw [block_cover_eq_coset hk_ge2 hsq_eq (C i₀) (hC_card i₀) (hBad_eq_univ i₀ hi₀) (π i₁) hπ1_in_C0,
          block_cover_eq_coset hk_ge2 hsq_eq (C i₁) (hC_card i₁) (hBad_eq_univ i₁ hi₁) (π i₁) hπ1_in_C1]
    let ik : Fin n := ⟨k, hk_lt_n⟩
    have hπk_in_C1 : π ik ∈ C i₁ := by
      refine Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      congr 1
      apply Fin.ext
      rw [fin_add_val_of_lt i₁ ⟨k - 1, by omega⟩ (by dsimp [i₁]; omega)]
      dsimp [i₁, ik]
      omega
    rw [← hC0_eq_C1] at hπk_in_C1
    obtain ⟨m, hmK, hm_eq⟩ := Finset.mem_image.mp hπk_in_C1
    have hm_lt : m.val < k := (Finset.mem_filter.mp hmK).2
    have harg : i₀ + m = ik := hπ_inj hm_eq
    have hval := congrArg Fin.val harg
    rw [fin_add_val_of_lt i₀ m (by dsimp [i₀]; omega)] at hval
    dsimp [i₀, ik] at hval
    omega

private def twistPerm (n d L s : ℕ) (hn : 0 < n) : Fin n → Fin n :=
  fun r => ⟨((r.val / L) * s + (r.val % L) * d) % n, Nat.mod_lt _ hn⟩

private lemma twistPerm_bijective (n k d : ℕ) (hn : n ≥ 2) (hd_pos : 1 ≤ d) :
    let g := Nat.gcd d n
    let L := n / g
    let s := if d < k then 1 else n - 1
    Function.Bijective (twistPerm n d L s (by omega)) := by
  intro g L s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hd_pos
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d n
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right d n
  have hgL : g * L = n := Nat.mul_div_cancel' hg_dvd_n
  have hL_pos : 0 < L := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_n) hg_pos
  apply Finite.injective_iff_bijective.mp
  intro r₁ r₂ h
  have hmod : ((r₁.val / L) * s + (r₁.val % L) * d) % n =
      ((r₂.val / L) * s + (r₂.val % L) * d) % n := congrArg Fin.val h
  let c₁ := r₁.val / L
  let t₁ := r₁.val % L
  let c₂ := r₂.val / L
  let t₂ := r₂.val % L
  have hc₁_lt : c₁ < g := (Nat.div_lt_iff_lt_mul hL_pos).mpr (by rw [hgL]; exact r₁.isLt)
  have hc₂_lt : c₂ < g := (Nat.div_lt_iff_lt_mul hL_pos).mpr (by rw [hgL]; exact r₂.isLt)
  have ht₁_lt : t₁ < L := Nat.mod_lt _ hL_pos
  have ht₂_lt : t₂ < L := Nat.mod_lt _ hL_pos
  have hn_dvd_diff : (n : ℤ) ∣ (((c₁ : ℤ) - c₂) * s + ((t₁ : ℤ) - t₂) * d) := by
    have hmodZ : (((c₁ : ℤ) * s + (t₁ : ℤ) * d) % (n : ℤ)) =
        (((c₂ : ℤ) * s + (t₂ : ℤ) * d) % (n : ℤ)) := by exact_mod_cast hmod
    rw [Int.dvd_iff_emod_eq_zero]
    have hrew : ((c₁ : ℤ) - c₂) * s + ((t₁ : ℤ) - t₂) * d =
        ((c₁ : ℤ) * s + (t₁ : ℤ) * d) - ((c₂ : ℤ) * s + (t₂ : ℤ) * d) := by ring
    rw [hrew, Int.sub_emod, hmodZ, sub_self, Int.zero_emod]
  have hg_dvd_cs : (g : ℤ) ∣ ((c₁ : ℤ) - c₂) * s := by
    have h1 : (g : ℤ) ∣ (((c₁ : ℤ) - c₂) * s + ((t₁ : ℤ) - t₂) * d) :=
      dvd_trans (Int.ofNat_dvd.mpr hg_dvd_n) hn_dvd_diff
    have h2 : (g : ℤ) ∣ ((t₁ : ℤ) - t₂) * d :=
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hg_dvd_d) _
    have h3 := dvd_sub h1 h2
    simpa using h3
  have hg_dvd_c : (g : ℤ) ∣ ((c₁ : ℤ) - c₂) := by
    by_cases hdk : d < k
    · simp only [s, if_pos hdk, Nat.cast_one, mul_one] at hg_dvd_cs
      exact hg_dvd_cs
    · simp only [s, if_neg hdk] at hg_dvd_cs
      have hsZ : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hsZ] at hg_dvd_cs
      have h1 : (g : ℤ) ∣ ((c₁ : ℤ) - c₂) * (n : ℤ) :=
        dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hg_dvd_n) _
      have h2 := dvd_sub h1 hg_dvd_cs
      have hrew : ((c₁ : ℤ) - c₂) * (n : ℤ) - ((c₁ : ℤ) - c₂) * ((n : ℤ) - 1) = (c₁ : ℤ) - c₂ := by ring
      rwa [hrew] at h2
  have hc_eq : c₁ = c₂ := by
    rcases hg_dvd_c with ⟨q, hq⟩
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  have hn_dvd_td : (n : ℤ) ∣ ((t₁ : ℤ) - t₂) * d := by
    simpa [hc_eq] using hn_dvd_diff
  let d' : ℕ := d / g
  have hgd' : g * d' = d := Nat.mul_div_cancel' hg_dvd_d
  have hcop : Nat.Coprime d' L := Nat.coprime_div_gcd_div_gcd hg_pos
  have hL_dvd_td' : (L : ℤ) ∣ ((t₁ : ℤ) - t₂) * d' := by
    rcases hn_dvd_td with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hnZ : (n : ℤ) = (g : ℤ) * (L : ℤ) := by exact_mod_cast hgL.symm
    have hdZ : (d : ℤ) = (g : ℤ) * (d' : ℤ) := by exact_mod_cast hgd'.symm
    rw [hnZ, hdZ] at hq
    have : (g : ℤ) * (((t₁ : ℤ) - t₂) * d') = (g : ℤ) * ((L : ℤ) * q) := by linarith
    exact mul_left_cancel₀ (by omega : (g : ℤ) ≠ 0) this
  have hL_dvd_t : (L : ℤ) ∣ ((t₁ : ℤ) - t₂) := by
    have hcopZ : IsCoprime (L : ℤ) (d' : ℤ) := (Nat.coprime_comm.mp hcop).isCoprime
    exact hcopZ.dvd_of_dvd_mul_right hL_dvd_td'
  have ht_eq : t₁ = t₂ := by
    rcases hL_dvd_t with ⟨q, hq⟩
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  apply Fin.ext
  have hr1 := Nat.div_add_mod r₁.val L
  have hr2 := Nat.div_add_mod r₂.val L
  change L * c₁ + t₁ = r₁.val at hr1
  change L * c₂ + t₂ = r₂.val at hr2
  rw [← hr1, ← hr2, hc_eq, ht_eq]

private lemma twistPerm_step (n k d L : ℕ) (hn : n ≥ 2) (hd_pos : 1 ≤ d)
    (hL_pos : 0 < L) (hn_dvd_Ld : n ∣ L * d)
    (r : ℕ) (hr1 : r + 1 < n) :
    let s := if d < k then 1 else n - 1
    let Δ := if r % L = L - 1 then (if d < k then d + 1 else d - 1) else d
    (twistPerm n d L s (by omega) ⟨r + 1, hr1⟩).val =
      ((twistPerm n d L s (by omega) ⟨r, by omega⟩).val + Δ) % n := by
  intro s Δ
  simp only [twistPerm, Nat.mod_add_mod]
  by_cases hrem : r % L = L - 1
  · have hr_eq : r = L * (r / L) + (L - 1) := by
      have := Nat.div_add_mod r L
      omega
    have hr1_eq : r + 1 = L * (r / L + 1) := by
      have hdist : L * (r / L + 1) = L * (r / L) + L := by ring
      omega
    have hdiv1 : (r + 1) / L = r / L + 1 := by
      rw [hr1_eq, Nat.mul_div_right _ hL_pos]
    have hmod1 : (r + 1) % L = 0 := by
      rw [hr1_eq, Nat.mul_mod_right]
    rw [hdiv1, hmod1, hrem]
    simp only [Δ, if_pos hrem, zero_mul, add_zero]
    by_cases hdk : d < k
    · simp only [s, if_pos hdk, mul_one]
      obtain ⟨q, hq⟩ := hn_dvd_Ld
      have hLd : (L - 1) * d + d = L * d := by zify [hL_pos]; ring
      have hrew : r / L + (L - 1) * d + (d + 1) = (r / L + 1) + L * d := by omega
      rw [hrew, hq, Nat.add_mul_mod_self_left]
    · simp only [s, if_neg hdk]
      obtain ⟨q, hq⟩ := hn_dvd_Ld
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq
        have : 0 < L * d := Nat.mul_pos hL_pos (by omega)
        omega
      have hrew1 : (r / L + 1) * (n - 1) + n * (q - 1) =
          r / L * (n - 1) + (L - 1) * d + (d - 1) := by
        zify [hL_pos, hd_pos, hq_pos, (by omega : 1 ≤ n)] at hq ⊢
        nlinarith
      rw [← hrew1, Nat.add_mul_mod_self_left]
  · have hrem_lt : r % L + 1 < L := by
      have := Nat.mod_lt r hL_pos
      omega
    have hr_eq : r + 1 = (r % L + 1) + L * (r / L) := by
      have := Nat.div_add_mod r L
      omega
    have hdiv1 : (r + 1) / L = r / L := by
      rw [hr_eq, Nat.add_mul_div_left _ _ hL_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
    have hmod1 : (r + 1) % L = r % L + 1 := by
      rw [hr_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
    rw [hdiv1, hmod1]
    simp only [Δ, if_neg hrem]
    congr 1
    ring

private lemma counterexample_of_lt_sq (n k : ℕ) (hn : n ≥ 2) (hk_gt : n < k * k) :
    ∃ r : peaceful_rooks n, ¬ (∃ i j : Fin n,
      i.val + k - 1 < n ∧ i.val + k - 1 < n ∧
      ∀ m l : Fin n, m.val < k ∧ l.val < k → r.carrier (i + m) (j + l) = false) := by
  haveI : NeZero n := ⟨by omega⟩
  have hk_ge2 : 2 ≤ k := by nlinarith
  by_cases hnk : n ≤ k
  · refine ⟨mkPeacefulRooks id Function.bijective_id, ?_⟩
    rintro ⟨i, j, hi, _, hfree⟩
    have hi0 : i.val = 0 := by omega
    have hkn : k = n := by omega
    have hfalse := hfree j ⟨0, by omega⟩ ⟨by omega, by omega⟩
    have hi_zero : i = 0 := Fin.ext (by simpa using hi0)
    have h0_zero : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by simp)
    rw [hi_zero, zero_add, h0_zero, add_zero] at hfalse
    simp [mkPeacefulRooks] at hfalse
  · have hkn : k < n := by omega
    let d : ℕ := (n - 2) / (k - 1)
    have hk1_pos : 0 < k - 1 := by omega
    have hd_mul_le : (k - 1) * d ≤ n - 2 := Nat.mul_div_le (n - 2) (k - 1)
    have hd_mul_gt : n - 2 < (k - 1) * (d + 1) := by
      have h := Nat.lt_mul_div_succ (n - 2) hk1_pos
      simpa [d, Nat.mul_comm] using h
    have hn_sub_k_le : n - k ≤ (k - 1) * d := by
      have : (k - 1) * (d + 1) = (k - 1) * d + (k - 1) := by ring
      omega
    have hd_pos : 1 ≤ d := by
      have : k - 1 ≤ n - 2 := by omega
      exact (Nat.le_div_iff_mul_le hk1_pos).mpr (by simpa using this)
    have hd_le_k : d ≤ k := by
      by_contra hgt
      push_neg at hgt
      have h1 : (k - 1) * (k + 1) ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hgt
      have hk_ge1 : 1 ≤ k := by omega
      have hk_sq_ge1 : 1 ≤ k * k := by nlinarith
      have h2 : (k - 1) * (k + 1) = k * k - 1 := by
        zify [hk_ge1, hk_sq_ge1]
        ring
      omega
    let g : ℕ := Nat.gcd d n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hd_pos
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d n
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right d n
    have hg_le_d : g ≤ d := Nat.le_of_dvd hd_pos hg_dvd_d
    let L : ℕ := n / g
    have hgL : g * L = n := Nat.mul_div_cancel' hg_dvd_n
    have hL_ge_k : k ≤ L := by
      have h1 : (k - 1) * d < n := by omega
      have h2 : g * L ≤ d * L := Nat.mul_le_mul_right L hg_le_d
      have h3 : (k - 1) * d < L * d := by linarith
      have h4 : k - 1 < L := Nat.lt_of_mul_lt_mul_right h3
      omega
    have hL_pos : 0 < L := by omega
    have hn_dvd_Ld : n ∣ L * d := by
      obtain ⟨d', hd'⟩ := hg_dvd_d
      refine ⟨d', ?_⟩
      calc L * d = L * (g * d') := by rw [hd']
        _ = (g * L) * d' := by ring
        _ = n * d' := by rw [hgL]
    let s : ℕ := if d < k then 1 else n - 1
    let π : Fin n → Fin n := twistPerm n d L s (by omega)
    have hπ_bij : Function.Bijective π := twistPerm_bijective n k d hn hd_pos
    refine ⟨mkPeacefulRooks π hπ_bij, ?_⟩
    rintro ⟨i, j, hi, _, hfree⟩
    let Δ : ℕ → ℕ := fun r =>
      if r % L = L - 1 then
        if d < k then d + 1 else d - 1
      else d
    have hΔ_le : ∀ r, Δ r ≤ k := by
      intro r; dsimp [Δ]; split_ifs <;> omega
    let P : ℕ → ℕ := fun u => ∑ t ∈ Finset.range u, Δ (i.val + t)
    have hP_mod : ∀ u, (hu : u < k) →
        (π ⟨i.val + u, by omega⟩).val = ((π i).val + P u) % n := by
      intro u
      induction u with
      | zero =>
        intro _
        simp [P, Nat.mod_eq_of_lt (π i).isLt]
      | succ u ih =>
        intro hu
        have hprev := ih (by omega)
        have hst := twistPerm_step n k d L hn hd_pos hL_pos hn_dvd_Ld (i.val + u) (by omega)
        have hPsucc : P (u + 1) = P u + Δ (i.val + u) := Finset.sum_range_succ _ u
        rw [hPsucc]
        calc (π ⟨i.val + (u + 1), by omega⟩).val
            = ((π ⟨i.val + u, by omega⟩).val + Δ (i.val + u)) % n := hst
          _ = ((((π i).val + P u) % n) + Δ (i.val + u)) % n := by rw [hprev]
          _ = ((π i).val + (P u + Δ (i.val + u))) % n := by
              rw [Nat.mod_add_mod, add_assoc]
    have hAtMostOne : ((Finset.range (k - 1)).filter (fun t => (i.val + t) % L = L - 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro t₁ ht₁ t₂ ht₂
      simp only [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
      by_contra hne
      have hcontra : ∀ a b, a < k - 1 → b < k - 1 →
          (i.val + a) % L = L - 1 → (i.val + b) % L = L - 1 → a < b → False := by
        intro a b ha hb hma hmb hlt
        have hdvd : L ∣ (b - a) := by
          have hmod : (i.val + a) % L = (i.val + b) % L := hma.trans hmb.symm
          have hdiff : (i.val + b) - (i.val + a) = b - a := by omega
          rw [← hdiff]
          exact (Nat.modEq_iff_dvd' (by omega)).mp hmod
        have hle : L ≤ b - a := Nat.le_of_dvd (by omega) hdvd
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcontra t₁ t₂ ht₁.1 ht₂.1 ht₁.2 ht₂.2 hlt
      · exact hcontra t₂ t₁ ht₂.1 ht₁.1 ht₂.2 ht₁.2 hgt
    have hP_bounds : n - k ≤ P (k - 1) ∧ P (k - 1) ≤ n - 1 := by
      let hits := (Finset.range (k - 1)).filter (fun t => (i.val + t) % L = L - 1)
      let misses := (Finset.range (k - 1)).filter (fun t => ¬ ((i.val + t) % L = L - 1))
      have hcard_sum : hits.card + misses.card = k - 1 := by
        simpa [hits, misses] using
          Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.range (k - 1))
            (p := fun t => (i.val + t) % L = L - 1)
      have hsum_split : P (k - 1) = (∑ t ∈ hits, Δ (i.val + t)) + (∑ t ∈ misses, Δ (i.val + t)) := by
        dsimp [P, hits, misses]
        exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hmisses : ∑ t ∈ misses, Δ (i.val + t) = misses.card * d := by
        have : ∑ t ∈ misses, Δ (i.val + t) = ∑ _t ∈ misses, d := by
          refine Finset.sum_congr rfl (fun t ht => ?_)
          have hneg : ¬ ((i.val + t) % L = L - 1) := (Finset.mem_filter.mp ht).2
          simp [Δ, hneg]
        rw [this, Finset.sum_const, smul_eq_mul]
      have hhits_le : hits.card ≤ 1 := hAtMostOne
      by_cases hdk : d < k
      · have hhits : ∑ t ∈ hits, Δ (i.val + t) = hits.card * (d + 1) := by
          have : ∑ t ∈ hits, Δ (i.val + t) = ∑ _t ∈ hits, (d + 1) := by
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have hpos : (i.val + t) % L = L - 1 := (Finset.mem_filter.mp ht).2
            simp [Δ, hpos, hdk]
          rw [this, Finset.sum_const, smul_eq_mul]
        have hP_eq : P (k - 1) = (k - 1) * d + hits.card := by
          rw [hsum_split, hhits, hmisses]
          have : hits.card * (d + 1) + misses.card * d = (hits.card + misses.card) * d + hits.card := by ring
          rw [this, hcard_sum]
        omega
      · have hdk_eq : d = k := by omega
        have hhits : ∑ t ∈ hits, Δ (i.val + t) = hits.card * (d - 1) := by
          have : ∑ t ∈ hits, Δ (i.val + t) = ∑ _t ∈ hits, (d - 1) := by
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have hpos : (i.val + t) % L = L - 1 := (Finset.mem_filter.mp ht).2
            simp [Δ, hpos, hdk]
          rw [this, Finset.sum_const, smul_eq_mul]
        have hP_eq : P (k - 1) + hits.card = (k - 1) * d := by
          rw [hsum_split, hhits, hmisses]
          have h1 : hits.card * (d - 1) + hits.card = hits.card * d := by
            zify [hd_pos]
            ring
          calc hits.card * (d - 1) + misses.card * d + hits.card
              = (hits.card * (d - 1) + hits.card) + misses.card * d := by ring
            _ = hits.card * d + misses.card * d := by rw [h1]
            _ = (hits.card + misses.card) * d := by ring
            _ = (k - 1) * d := by rw [hcard_sum]
        have hkd_lb : n - k + 1 ≤ (k - 1) * d := by
          rw [hdk_eq]
          have hk_ge1 : 1 ≤ k := by omega
          have hk_sq_ge : k ≤ k * k := by nlinarith
          have : (k - 1) * k = k * k - k := by
            zify [hk_ge1, hk_sq_ge]
            ring
          omega
        omega
    let target : ℕ := (j.val + n - (π i).val) % n
    have htarget_lt : target < n := Nat.mod_lt _ (by omega)
    have htarget_add : ((π i).val + target) % n = j.val := by
      dsimp [target]
      rw [Nat.add_mod_mod]
      have hrew : (π i).val + (j.val + n - (π i).val) = j.val + n := by
        have := (π i).isLt
        omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    by_cases hgt : P (k - 1) < target
    · let m : Fin n := ⟨0, by omega⟩
      let l : Fin n := ⟨n - target, by omega⟩
      have hl_lt : l.val < k := by dsimp [l]; omega
      have hfalse := hfree m l ⟨by dsimp [m]; omega, hl_lt⟩
      have him : i + m = i := by
        apply Fin.ext
        rw [fin_add_val_of_lt i m (by dsimp [m]; exact i.isLt)]
        simp [m]
      have hjl : j + l = π i := by
        apply Fin.ext
        change (j.val + (n - target)) % n = (π i).val
        rw [← htarget_add, Nat.mod_add_mod]
        have hrew : (π i).val + target + (n - target) = (π i).val + n := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (π i).isLt]
      rw [him, hjl] at hfalse
      simp [mkPeacefulRooks] at hfalse
    · have hle : target ≤ P (k - 1) := by omega
      have hex : ∃ u, target ≤ P u := ⟨k - 1, hle⟩
      classical
      let m_nat : ℕ := Nat.find hex
      have hm_spec : target ≤ P m_nat := Nat.find_spec hex
      have hm_le : m_nat ≤ k - 1 := Nat.find_min' hex hle
      have hm_lt : m_nat < k := by omega
      have hdiff_lt : P m_nat - target < k := by
        by_cases hm0 : m_nat = 0
        · simp [hm0, P]
          omega
        · have hprev_lt : P (m_nat - 1) < target := by
            have hnot := Nat.find_min hex (by omega : m_nat - 1 < m_nat)
            omega
          have hP_step : P m_nat = P (m_nat - 1) + Δ (i.val + (m_nat - 1)) := by
            have heq : m_nat = (m_nat - 1) + 1 := by omega
            conv_lhs => rw [heq]
            exact Finset.sum_range_succ _ (m_nat - 1)
          have hΔb := hΔ_le (i.val + (m_nat - 1))
          omega
      let m : Fin n := ⟨m_nat, by omega⟩
      let l : Fin n := ⟨P m_nat - target, by omega⟩
      have hfalse := hfree m l ⟨hm_lt, hdiff_lt⟩
      have him : i + m = ⟨i.val + m_nat, by omega⟩ := by
        apply Fin.ext
        exact fin_add_val_of_lt i m (by dsimp [m]; omega)
      have hjl : j + l = π (i + m) := by
        apply Fin.ext
        rw [him, hP_mod m_nat hm_lt]
        change (j.val + (P m_nat - target)) % n = ((π i).val + P m_nat) % n
        rw [← htarget_add, Nat.mod_add_mod]
        congr 1
        omega
      rw [hjl] at hfalse
      simp [mkPeacefulRooks] at hfalse

/--
Let $n\ge2$ be an integer. Consider an $n\times n$ chessboard consisting of $n^2$ unit squares. A configuration of $n$ rooks on this board is $\textit{peaceful}$ if every row and every column contains exactly one rook. Find the greatest positive integer $k$ such that, for each peaceful configuration of $n$ rooks, there is a $k\times k$ square which does not contain a rook on any of its $k^2$ squares.
-/
theorem imo_2014_p2 (n : ℕ) (hn : n ≥ 2) :
    IsGreatest {(k : ℕ) | (k > 0) ∧ ∀ r : peaceful_rooks n, ∃ i j : Fin n,
    i.val + k - 1 < n ∧ i.val + k - 1 < n ∧
    ∀ m n, m.val < k ∧ n.val < k → r.carrier (i + m) (j + n) = false}
    (imo_2014_p2_solution n) := by
  refine ⟨sqrt_mem_set n hn, ?_⟩
  intro k hk
  by_contra hgt
  push_neg at hgt
  have hsq : n < k * k := by
    have h1 : Nat.sqrt n + 1 ≤ k := hgt
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    nlinarith
  obtain ⟨r, hr⟩ := counterexample_of_lt_sq n k hn hsq
  exact hr (hk.2 r)
