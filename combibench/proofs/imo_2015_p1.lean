import Mathlib

def balanced (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (∃ C ∈ S, dist A C = dist B C)

def centre_free (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, A ≠ B → B ≠ C → A ≠ C →
    ¬ (∃ P ∈ S, dist A P = dist B P ∧ dist B P = dist C P)

abbrev imo_2015_p1_solution : Set ℕ := {n | n ≥ 3 ∧ Odd n}

private noncomputable def unitPt (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ]

private lemma unitPt_apply_zero (θ : ℝ) : unitPt θ 0 = Real.cos θ := rfl

private lemma unitPt_apply_one (θ : ℝ) : unitPt θ 1 = Real.sin θ := rfl

private lemma dist_unitPt_zero (θ : ℝ) : dist (unitPt θ) 0 = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [unitPt_apply_zero, unitPt_apply_one, PiLp.zero_apply, Real.dist_eq, sub_zero, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma dist_zero_unitPt (θ : ℝ) : dist 0 (unitPt θ) = 1 := by
  rw [dist_comm, dist_unitPt_zero]

private lemma unitPt_ne_zero (θ : ℝ) : unitPt θ ≠ 0 := by
  intro h
  have h1 := dist_unitPt_zero θ
  rw [h, dist_self] at h1
  norm_num at h1

private lemma dist_unitPt (α β : ℝ) :
    dist (unitPt α) (unitPt β) = Real.sqrt (2 - 2 * Real.cos (α - β)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [unitPt_apply_zero, unitPt_apply_one, Real.dist_eq, sq_abs]
  congr 1
  have h1 := Real.cos_sq_add_sin_sq α
  have h2 := Real.cos_sq_add_sin_sq β
  rw [Real.cos_sub]
  linarith

private lemma dist_unitPt_eq_iff (α β γ δ : ℝ) :
    dist (unitPt α) (unitPt β) = dist (unitPt γ) (unitPt δ) ↔
      Real.cos (α - β) = Real.cos (γ - δ) := by
  rw [dist_unitPt, dist_unitPt]
  have h1 : 0 ≤ 2 - 2 * Real.cos (α - β) := by
    have := Real.cos_le_one (α - β); linarith
  have h2 : 0 ≤ 2 - 2 * Real.cos (γ - δ) := by
    have := Real.cos_le_one (γ - δ); linarith
  rw [Real.sqrt_inj h1 h2]
  constructor <;> intro h <;> linarith

private lemma part_a : ∀ n ≥ 3, ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))), balanced S ∧ S.card = n := by
  intro n hn
  let m : ℕ := n - 1
  let k : ℕ := m / 2
  have hm : 2 ≤ m := by omega
  have hk_pos : 0 < k := by omega
  have hk_le : 2 * k ≤ m := by omega
  have hm_le : m ≤ 2 * k + 1 := by omega
  let θ : Fin m → ℝ := fun t => (t.val : ℝ) * Real.pi / (3 * (k : ℝ))
  let f : Fin m → EuclideanSpace ℝ (Fin 2) := fun t => unitPt (θ t)
  have hθ_mem : ∀ t : Fin m, θ t ∈ Set.Icc (0 : ℝ) Real.pi := by
    intro t
    have htv : (t.val : ℝ) ≤ 2 * (k : ℝ) := by
      have : t.val ≤ 2 * k := by omega
      exact_mod_cast this
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    constructor
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hpi)) (by positivity)
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
  have hf_inj : Function.Injective f := by
    intro s t hst
    have hcos : Real.cos (θ s) = Real.cos (θ t) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hst
      simpa [f, unitPt_apply_zero] using this
    have hθ_eq : θ s = θ t := Real.strictAntiOn_cos.injOn (hθ_mem s) (hθ_mem t) hcos
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk_pos)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcast : (s.val : ℝ) = (t.val : ℝ) := by
      dsimp only [θ] at hθ_eq
      field_simp at hθ_eq
      nlinarith
    exact Fin.ext (Nat.cast_injective hcast)
  let U : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image f
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := insert 0 U
  have hzero_not_U : (0 : EuclideanSpace ℝ (Fin 2)) ∉ U := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
    exact unitPt_ne_zero (θ t) ht
  refine ⟨S, ?_, ?_⟩
  · intro A hA B hB hAB
    simp only [Finset.mem_coe, S, Finset.mem_insert, U, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    have hpair : ∀ t : Fin m, ∃ t' : Fin m, dist (f t) (f t') = 1 := by
      intro t
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk_pos)
      by_cases htk : t.val < k
      · refine ⟨⟨t.val + k, by omega⟩, ?_⟩
        dsimp only [f]
        rw [dist_unitPt]
        have hdiff : θ t - θ ⟨t.val + k, by omega⟩ = -(Real.pi / 3) := by
          dsimp only [θ]
          push_cast
          field_simp
          ring
        rw [hdiff, Real.cos_neg, Real.cos_pi_div_three]
        norm_num
      · refine ⟨⟨t.val - k, by omega⟩, ?_⟩
        dsimp only [f]
        rw [dist_unitPt]
        have hdiff : θ t - θ ⟨t.val - k, by omega⟩ = Real.pi / 3 := by
          dsimp only [θ]
          have hsub : ((t.val - k : ℕ) : ℝ) = (t.val : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          rw [hsub]
          field_simp
          ring
        rw [hdiff, Real.cos_pi_div_three]
        norm_num
    rcases hA with rfl | ⟨s, rfl⟩ <;> rcases hB with rfl | ⟨t, rfl⟩
    · exact absurd rfl hAB
    · obtain ⟨t', ht'⟩ := hpair t
      refine ⟨f t', Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t', Finset.mem_univ _, rfl⟩)), ?_⟩
      rw [ht']
      exact dist_zero_unitPt (θ t')
    · obtain ⟨s', hs'⟩ := hpair s
      refine ⟨f s', Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s', Finset.mem_univ _, rfl⟩)), ?_⟩
      rw [hs']
      exact (dist_zero_unitPt (θ s')).symm
    · refine ⟨0, Finset.mem_coe.mpr (Finset.mem_insert_self 0 U), ?_⟩
      dsimp only [f]
      rw [dist_unitPt_zero, dist_unitPt_zero]
  · rw [Finset.card_insert_of_notMem hzero_not_U, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    omega

private lemma even_card_of_involution {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (M : Finset α) (f : α → α),
      M.card = k →
      (∀ x ∈ M, f x ∈ M ∧ f x ≠ x ∧ f (f x) = x) →
      Even M.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M f hcard hf
    by_cases hM : M = ∅
    · subst hM; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hM
      obtain ⟨hfa_mem, hfa_ne, hffa⟩ := hf a ha
      let M' := (M.erase a).erase (f a)
      have hfa_mem' : f a ∈ M.erase a := Finset.mem_erase.mpr ⟨hfa_ne, hfa_mem⟩
      have hcard' : M'.card + 2 = M.card := by
        have h1 : (M.erase a).card + 1 = M.card := Finset.card_erase_add_one ha
        have h2 : M'.card + 1 = (M.erase a).card := Finset.card_erase_add_one hfa_mem'
        omega
      have hf' : ∀ x ∈ M', f x ∈ M' ∧ f x ≠ x ∧ f (f x) = x := by
        intro x hx
        have hx1 : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hx2 : x ∈ M.erase a := (Finset.mem_erase.mp hx).2
        have hx3 : x ≠ a := (Finset.mem_erase.mp hx2).1
        have hxM : x ∈ M := (Finset.mem_erase.mp hx2).2
        obtain ⟨hfxM, hfx_ne, hffx⟩ := hf x hxM
        refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hfxM⟩⟩, hfx_ne, hffx⟩
        · intro heq
          have : x = a := by rw [← hffx, heq, hffa]
          exact hx3 this
        · intro heq
          have : x = f a := by rw [← hffx, heq]
          exact hx1 this
      have heven' : Even M'.card := ih M'.card (by omega) M' f rfl hf'
      rcases heven' with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

private lemma odd_of_balanced_centre_free {n : ℕ} (hn : n ≥ 3)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hbal : balanced S) (hcf : centre_free S)
    (hcard : S.card = n) : Odd n := by
  by_contra hnotodd
  rw [Nat.not_odd_iff_even] at hnotodd
  classical
  let T := (S ×ˢ S.offDiag).filter (fun x => dist x.2.1 x.1 = dist x.2.2 x.1)
  have hlower : S.offDiag.card ≤ T.card := by
    have hex : ∀ q ∈ S.offDiag, ∃ P ∈ S, dist q.1 P = dist q.2 P := by
      intro q hq
      rcases Finset.mem_offDiag.mp hq with ⟨hq1, hq2, hqne⟩
      obtain ⟨C, hC, hdist⟩ := hbal q.1 (Finset.mem_coe.mpr hq1) q.2 (Finset.mem_coe.mpr hq2) hqne
      exact ⟨C, Finset.mem_coe.mp hC, hdist⟩
    let g : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      fun q => if h : q ∈ S.offDiag then ((hex q h).choose, q) else (0, q)
    have hg_inj : Set.InjOn g S.offDiag := by
      intro q₁ h₁ q₂ h₂ heq
      have h₁' : q₁ ∈ S.offDiag := Finset.mem_coe.mp h₁
      have h₂' : q₂ ∈ S.offDiag := Finset.mem_coe.mp h₂
      have h' := congrArg Prod.snd heq
      simp only [g, dif_pos h₁', dif_pos h₂'] at h'
      exact h'
    have hg_sub : S.offDiag.image g ⊆ T := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      simp only [g, dif_pos hq, T, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(hex q hq).choose_spec.1, hq⟩, (hex q hq).choose_spec.2⟩
    calc S.offDiag.card = (S.offDiag.image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ T.card := Finset.card_le_card hg_sub
  have hperP : ∀ P ∈ S, (S.offDiag.filter (fun q => dist q.1 P = dist q.2 P)).card ≤ n - 2 := by
    intro P hP
    let TP := S.offDiag.filter (fun q => dist q.1 P = dist q.2 P)
    let M := (S.erase P).filter (fun A => ∃ B ∈ S.erase P, B ≠ A ∧ dist A P = dist B P)
    have huniq : ∀ A ∈ S, ∀ B₁ ∈ S, ∀ B₂ ∈ S, B₁ ≠ A → B₂ ≠ A →
        dist A P = dist B₁ P → dist A P = dist B₂ P → B₁ = B₂ := by
      intro A hA B₁ hB₁ B₂ hB₂ h1 h2 hd1 hd2
      by_contra hne
      exact hcf A (Finset.mem_coe.mpr hA) B₁ (Finset.mem_coe.mpr hB₁) B₂ (Finset.mem_coe.mpr hB₂)
        h1.symm hne h2.symm ⟨P, Finset.mem_coe.mpr hP, hd1, hd1.symm.trans hd2⟩
    have hTP_le_M : TP.card ≤ M.card := by
      have hinj : Set.InjOn (Prod.fst : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _)
          (TP : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) := by
        intro q₁ h₁ q₂ h₂ hfst
        simp only [Finset.mem_coe, TP, Finset.mem_filter, Finset.mem_offDiag] at h₁ h₂
        have hq : q₁.1 = q₂.1 := hfst
        have h2eq : q₁.2 = q₂.2 := by
          rw [← hq] at h₂
          exact huniq q₁.1 h₁.1.1 q₁.2 h₁.1.2.1 q₂.2 h₂.1.2.1
            h₁.1.2.2.symm h₂.1.2.2.symm h₁.2 h₂.2
        exact Prod.ext hq h2eq
      have hsub : TP.image Prod.fst ⊆ M := by
        intro A hA
        rcases Finset.mem_image.mp hA with ⟨q, hq, rfl⟩
        simp only [TP, Finset.mem_filter, Finset.mem_offDiag] at hq
        have h1neP : q.1 ≠ P := by
          intro h
          rw [h, dist_self] at hq
          have : q.2 = P := dist_eq_zero.mp hq.2.symm
          exact hq.1.2.2 this.symm
        have h2neP : q.2 ≠ P := by
          intro h
          rw [h, dist_self] at hq
          have : q.1 = P := dist_eq_zero.mp hq.2
          exact hq.1.2.2 this
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1neP, hq.1.1⟩,
          ⟨q.2, Finset.mem_erase.mpr ⟨h2neP, hq.1.2.1⟩, hq.1.2.2.symm, hq.2⟩⟩
      calc TP.card = (TP.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ M.card := Finset.card_le_card hsub
    let inv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun A =>
      if h : A ∈ M then (Finset.mem_filter.mp h).2.choose else A
    have hinv : ∀ A ∈ M, inv A ∈ M ∧ inv A ≠ A ∧ inv (inv A) = A := by
      intro A hA
      have hspec := (Finset.mem_filter.mp hA).2.choose_spec
      have hinvA_eq : inv A = (Finset.mem_filter.mp hA).2.choose := dif_pos hA
      have hB_mem : inv A ∈ S.erase P := by rw [hinvA_eq]; exact hspec.1
      have hB_ne : inv A ≠ A := by rw [hinvA_eq]; exact hspec.2.1
      have hB_dist : dist A P = dist (inv A) P := by rw [hinvA_eq]; exact hspec.2.2
      have hA_erase : A ∈ S.erase P := (Finset.mem_filter.mp hA).1
      have hB_M : inv A ∈ M :=
        Finset.mem_filter.mpr ⟨hB_mem, ⟨A, hA_erase, hB_ne.symm, hB_dist.symm⟩⟩
      have hspec2 := (Finset.mem_filter.mp hB_M).2.choose_spec
      have hinv2_eq : inv (inv A) = (Finset.mem_filter.mp hB_M).2.choose := dif_pos hB_M
      have hinv2_S : inv (inv A) ∈ S := Finset.mem_of_mem_erase (by rw [hinv2_eq]; exact hspec2.1)
      have hinv2_ne : inv (inv A) ≠ inv A := by rw [hinv2_eq]; exact hspec2.2.1
      have hinv2_dist : dist (inv A) P = dist (inv (inv A)) P := by rw [hinv2_eq]; exact hspec2.2.2
      have hinv2_eq_A : inv (inv A) = A :=
        huniq (inv A) (Finset.mem_of_mem_erase hB_mem) (inv (inv A)) hinv2_S A (Finset.mem_of_mem_erase hA_erase)
          hinv2_ne hB_ne.symm hinv2_dist hB_dist.symm
      exact ⟨hB_M, hB_ne, hinv2_eq_A⟩
    have hMeven : Even M.card := even_card_of_involution M.card M inv rfl hinv
    have hMle : M.card ≤ (S.erase P).card := Finset.card_le_card (Finset.filter_subset _ _)
    have herase : (S.erase P).card = n - 1 := by
      rw [Finset.card_erase_of_mem hP, hcard]
    rcases hnotodd with ⟨r, hr⟩
    rcases hMeven with ⟨s, hs⟩
    change TP.card ≤ n - 2
    omega
  have hupper : T.card ≤ n * (n - 2) := by
    have hsub : T ⊆ S.biUnion (fun P => (S.offDiag.filter (fun q => dist q.1 P = dist q.2 P)).image (fun q => (P, q))) := by
      intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_product] at hx
      refine Finset.mem_biUnion.mpr ⟨x.1, hx.1.1, Finset.mem_image.mpr ⟨x.2, Finset.mem_filter.mpr ⟨hx.1.2, hx.2⟩, rfl⟩⟩
    calc T.card ≤ (S.biUnion (fun P => (S.offDiag.filter (fun q => dist q.1 P = dist q.2 P)).image (fun q => (P, q)))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ P ∈ S, ((S.offDiag.filter (fun q => dist q.1 P = dist q.2 P)).image (fun q => (P, q))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ P ∈ S, (S.offDiag.filter (fun q => dist q.1 P = dist q.2 P)).card :=
            Finset.sum_le_sum (fun P _ => Finset.card_image_le)
      _ ≤ ∑ _P ∈ S, (n - 2) := Finset.sum_le_sum (fun P hP => hperP P hP)
      _ = n * (n - 2) := by simp [hcard]
  have hoff : S.offDiag.card = n * (n - 1) := by
    rw [Finset.offDiag_card, hcard]
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
  have hcontra : n * (n - 1) ≤ n * (n - 2) := by omega
  have hstrict : n * (n - 2) < n * (n - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

private lemma exists_regular_odd {n : ℕ} (hn : n ≥ 3) (hodd : Odd n) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))), balanced S ∧ centre_free S ∧ S.card = n := by
  let θ : Fin n → ℝ := fun j => 2 * Real.pi * (j.val : ℝ) / (n : ℝ)
  let f : Fin n → EuclideanSpace ℝ (Fin 2) := fun j => unitPt (θ j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hcos_eq_iff : ∀ u v : ℕ, u < n → v < n →
      Real.cos (2 * Real.pi * (u : ℝ) / (n : ℝ)) = Real.cos (2 * Real.pi * (v : ℝ) / (n : ℝ)) →
      u = v ∨ u + v = n := by
    intro u v hu hv hcos
    let mu : ℕ := min u (n - u)
    let mv : ℕ := min v (n - v)
    have hcos_min : ∀ w : ℕ, w < n →
        Real.cos (2 * Real.pi * (w : ℝ) / (n : ℝ)) = Real.cos (2 * Real.pi * ((min w (n - w) : ℕ) : ℝ) / (n : ℝ)) := by
      intro w hw
      by_cases hle : w ≤ n - w
      · rw [min_eq_left hle]
      · rw [min_eq_right (le_of_not_ge hle)]
        have hcast : ((n - w : ℕ) : ℝ) = (n : ℝ) - (w : ℝ) := Nat.cast_sub (le_of_lt hw)
        rw [hcast]
        have heq : 2 * Real.pi * ((n : ℝ) - (w : ℝ)) / (n : ℝ) = 2 * Real.pi - 2 * Real.pi * (w : ℝ) / (n : ℝ) := by
          field_simp
        rw [heq, Real.cos_two_pi_sub]
    have hmem : ∀ w : ℕ, w < n → 2 * Real.pi * ((min w (n - w) : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      intro w hw
      have hmin_le : 2 * min w (n - w) ≤ n := by omega
      have hminR : 2 * ((min w (n - w) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmin_le
      constructor
      · positivity
      · rw [div_le_iff₀ hn_pos]
        nlinarith [Real.pi_pos]
    rw [hcos_min u hu, hcos_min v hv] at hcos
    have heq := Real.strictAntiOn_cos.injOn (hmem u hu) (hmem v hv) hcos
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmeqR : ((min u (n - u) : ℕ) : ℝ) = ((min v (n - v) : ℕ) : ℝ) := by
      field_simp at heq
      nlinarith [Real.pi_pos]
    have hmeq : min u (n - u) = min v (n - v) := Nat.cast_injective hmeqR
    omega
  have hcos_shift : ∀ a p : Fin n,
      Real.cos (θ a - θ p) = Real.cos (2 * Real.pi * (((a.val + n - p.val) % n : ℕ) : ℝ) / (n : ℝ)) := by
    intro a p
    by_cases hpa : p.val ≤ a.val
    · have hmod : (a.val + n - p.val) % n = a.val - p.val := by
        have : a.val + n - p.val = (a.val - p.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Nat.cast_sub hpa]
      congr 1
      dsimp only [θ]
      ring
    · have hmod : (a.val + n - p.val) % n = a.val + n - p.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hcast : ((a.val + n - p.val : ℕ) : ℝ) = (a.val : ℝ) + (n : ℝ) - (p.val : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      rw [hcast]
      have heq : 2 * Real.pi * ((a.val : ℝ) + (n : ℝ) - (p.val : ℝ)) / (n : ℝ) = (θ a - θ p) + 2 * Real.pi := by
        dsimp only [θ]
        field_simp
        ring
      rw [heq, Real.cos_add_two_pi]
  have hshift_inj : ∀ x y p : ℕ, x < n → y < n → p < n →
      (x + n - p) % n = (y + n - p) % n → x = y := by
    intro x y p hx hy hp heq
    have hval : ∀ z : ℕ, z < n → (z + n - p) % n = if p ≤ z then z - p else z + n - p := by
      intro z hz
      split_ifs with h
      · have h1 : z + n - p = (z - p) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hval x hx, hval y hy] at heq
    split_ifs at heq <;> omega
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hd : dist (unitPt (θ a)) (unitPt (θ b)) = 0 := by
      change dist (f a) (f b) = 0
      rw [hab, dist_self]
    rw [dist_unitPt] at hd
    have h1 : 0 ≤ 2 - 2 * Real.cos (θ a - θ b) := by
      have := Real.cos_le_one (θ a - θ b); linarith
    have hcos1 : Real.cos (θ a - θ b) = 1 := by
      have hsq := (Real.sqrt_eq_zero h1).mp hd
      linarith
    rw [hcos_shift a b] at hcos1
    have h0 : Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / (n : ℝ)) = 1 := by simp
    rw [← h0] at hcos1
    have hmod_lt : (a.val + n - b.val) % n < n := Nat.mod_lt _ (by omega)
    have hor := hcos_eq_iff ((a.val + n - b.val) % n) 0 hmod_lt (by omega) hcos1
    have hzero : (a.val + n - b.val) % n = 0 := by omega
    have hzero_b : (b.val + n - b.val) % n = 0 := by
      have : b.val + n - b.val = n := by omega
      rw [this, Nat.mod_self]
    exact Fin.ext (hshift_inj a.val b.val b.val a.isLt b.isLt b.isLt (hzero.trans hzero_b.symm))
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image f
  refine ⟨S, ?_, ?_, ?_⟩
  · intro A hA B hB _
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    rcases hA with ⟨a, rfl⟩
    rcases hB with ⟨b, rfl⟩
    rcases hodd with ⟨k, hk⟩
    have hex_c : ∃ c : Fin n, (2 * c.val = a.val + b.val) ∨ (2 * c.val = a.val + b.val + n) ∨ (2 * c.val + n = a.val + b.val) := by
      by_cases hev : (a.val + b.val) % 2 = 0
      · refine ⟨⟨(a.val + b.val) / 2, by omega⟩, Or.inl (by dsimp only; omega)⟩
      · by_cases hlt : a.val + b.val < n
        · refine ⟨⟨(a.val + b.val + n) / 2, by omega⟩, Or.inr (Or.inl (by dsimp only; omega))⟩
        · refine ⟨⟨(a.val + b.val - n) / 2, by omega⟩, Or.inr (Or.inr (by dsimp only; omega))⟩
    obtain ⟨c, hc⟩ := hex_c
    refine ⟨f c, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩), ?_⟩
    dsimp only [f]
    rw [dist_unitPt_eq_iff]
    rcases hc with h | h | h
    · have hR : 2 * (c.val : ℝ) = (a.val : ℝ) + (b.val : ℝ) := by exact_mod_cast h
      have heq : θ a - θ c = -(θ b - θ c) := by
        dsimp only [θ]; field_simp; linarith
      rw [heq, Real.cos_neg]
    · have hR : 2 * (c.val : ℝ) = (a.val : ℝ) + (b.val : ℝ) + (n : ℝ) := by exact_mod_cast h
      have heq : θ a - θ c = -(θ b - θ c) - 2 * Real.pi := by
        dsimp only [θ]; field_simp; linarith
      rw [heq, Real.cos_sub_two_pi, Real.cos_neg]
    · have hR : 2 * (c.val : ℝ) + (n : ℝ) = (a.val : ℝ) + (b.val : ℝ) := by exact_mod_cast h
      have heq : θ a - θ c = -(θ b - θ c) + 2 * Real.pi := by
        dsimp only [θ]; field_simp; linarith
      rw [heq, Real.cos_add_two_pi, Real.cos_neg]
  · intro A hA B hB C hC hAB hBC hAC
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and] at hA hB hC
    rcases hA with ⟨a, rfl⟩
    rcases hB with ⟨b, rfl⟩
    rcases hC with ⟨c, rfl⟩
    rintro ⟨P, hP, hd1, hd2⟩
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and] at hP
    rcases hP with ⟨p, rfl⟩
    dsimp only [f] at hd1 hd2
    rw [dist_unitPt_eq_iff, hcos_shift a p, hcos_shift b p] at hd1
    rw [dist_unitPt_eq_iff, hcos_shift b p, hcos_shift c p] at hd2
    let ua := (a.val + n - p.val) % n
    let ub := (b.val + n - p.val) % n
    let uc := (c.val + n - p.val) % n
    have hua : ua < n := Nat.mod_lt _ (by omega)
    have hub : ub < n := Nat.mod_lt _ (by omega)
    have huc : uc < n := Nat.mod_lt _ (by omega)
    have h1 := hcos_eq_iff ua ub hua hub hd1
    have h2 := hcos_eq_iff ub uc hub huc hd2
    have hne_ab : ua ≠ ub := by
      intro heq
      apply hAB; congr 1
      exact Fin.ext (hshift_inj a.val b.val p.val a.isLt b.isLt p.isLt heq)
    have hne_bc : ub ≠ uc := by
      intro heq
      apply hBC; congr 1
      exact Fin.ext (hshift_inj b.val c.val p.val b.isLt c.isLt p.isLt heq)
    have hne_ac : ua ≠ uc := by
      intro heq
      apply hAC; congr 1
      exact Fin.ext (hshift_inj a.val c.val p.val a.isLt c.isLt p.isLt heq)
    omega
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/--
We say that a finite set $\mathcal{S}$ in the plane is balanced if, for any two different points $A$, $B$ in $\mathcal{S}$, there is a point $C$ in $\mathcal{S}$ such that $AC=BC$. We say that $\mathcal{S}$ is centre-free if for any three points $A$, $B$, $C$ in $\mathcal{S}$, there is no point $P$ in $\mathcal{S}$ such that $PA=PB=PC$. (1) Show that for all integers $n\geq 3$, there exists a balanced set consisting of $n$ points. (1) Determine all integers $n\geq 3$ for which there exists a balanced centre-free set consisting of $n$ points.
-/
theorem imo_2015_p1 : (∀ n ≥ 3, ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))), balanced S ∧ S.card = n) ∧
    {n | n ≥ 3 ∧ (∃ (S : Finset (EuclideanSpace ℝ (Fin 2))), balanced S ∧ centre_free S ∧ S.card = n)} =
    imo_2015_p1_solution := by
  refine ⟨part_a, ?_⟩
  ext n
  simp only [Set.mem_setOf_eq, imo_2015_p1_solution]
  constructor
  · rintro ⟨hn, S, hbal, hcf, hcard⟩
    exact ⟨hn, odd_of_balanced_centre_free hn S hbal hcf hcard⟩
  · rintro ⟨hn, hodd⟩
    exact ⟨hn, exists_regular_odd hn hodd⟩
