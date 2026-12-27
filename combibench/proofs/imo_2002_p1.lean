import Mathlib

open Finset

def S (n : ℕ) : Finset (Fin n × Fin n) :=
  { (h, k) | h + k < n }

structure Coloring (n : ℕ) where
  is_red: S n → Bool
  coloring_condition: ∀ hk hk' : S n,
    match hk.val, hk'.val with
    | (h, k), (h', k') => is_red hk ∧ h' ≤ h ∧ k' ≤ k → is_red hk'

def is_type_1 {n : ℕ} (c : Coloring n) (subset: Finset (S n)) : Bool :=
  let blueElements := subset.filter (λ x => ¬ c.is_red x)
  let firstMembersOfBlueElements : Finset (Fin n) := blueElements.image (λ x : S n => x.val.1)
  firstMembersOfBlueElements.card = n

def is_type_2 {n : ℕ} (c : Coloring n) (subset: Finset (S n)) : Bool :=
  let blueElements := subset.filter (λ x => ¬ c.is_red x)
  let secondMembersOfBlueElements : Finset (Fin n) := blueElements.image (λ x : S n => x.val.2)
  secondMembersOfBlueElements.card = n

private def redFinset {n : ℕ} (c : Coloring n) : Finset (S n) :=
  Finset.univ.filter (fun x : S n => c.is_red x = true)

private def blueFiber {n : ℕ} (c : Coloring n) (proj : S n → Fin n) (i : Fin n) : Finset (S n) :=
  Finset.univ.filter (fun x : S n => c.is_red x = false ∧ proj x = i)

private def blueCol {n : ℕ} (c : Coloring n) (h : Fin n) : ℕ :=
  (blueFiber c (fun x => x.val.1) h).card

private def blueRow {n : ℕ} (c : Coloring n) (k : Fin n) : ℕ :=
  (blueFiber c (fun x => x.val.2) k).card

private lemma mem_redFinset {n : ℕ} (c : Coloring n) (x : S n) :
    x ∈ redFinset c ↔ c.is_red x = true := by
  simp [redFinset]

private lemma mem_blueFiber {n : ℕ} (c : Coloring n) (proj : S n → Fin n) (i : Fin n) (x : S n) :
    x ∈ blueFiber c proj i ↔ c.is_red x = false ∧ proj x = i := by
  simp [blueFiber]

private lemma mem_S_iff {n : ℕ} (p : Fin n × Fin n) : p ∈ S n ↔ p.1.val + p.2.val < n := by
  simp [S]

private lemma coloring_cond {n : ℕ} (c : Coloring n) (hk hk' : S n)
    (hred : c.is_red hk = true) (hh : hk'.val.1 ≤ hk.val.1) (hk_le : hk'.val.2 ≤ hk.val.2) :
    c.is_red hk' = true := by
  have h := c.coloring_condition hk hk'
  rcases hk with ⟨⟨a, b⟩, hab⟩
  rcases hk' with ⟨⟨a', b'⟩, hab'⟩
  exact h ⟨hred, hh, hk_le⟩

private lemma card_subsets_hitting_all {n : ℕ} (c : Coloring n) (proj : S n → Fin n) :
    (Finset.univ.filter (fun s : Finset (S n) =>
      ((s.filter (fun x => ¬ c.is_red x)).image proj).card = n)).card =
    2 ^ (redFinset c).card * ∏ i : Fin n, (2 ^ (blueFiber c proj i).card - 1) := by
  classical
  let R := redFinset c
  let B := blueFiber c proj
  have hcond : ∀ s : Finset (S n),
      ((s.filter (fun x => ¬ c.is_red x)).image proj).card = n ↔
      ∀ i : Fin n, (s ∩ B i).Nonempty := by
    intro s
    have hcard : ((s.filter (fun x => ¬ c.is_red x)).image proj).card = n ↔
        (s.filter (fun x => ¬ c.is_red x)).image proj = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
    rw [hcard]
    constructor
    · intro heq i
      have hi : i ∈ (s.filter (fun x => ¬ c.is_red x)).image proj := by rw [heq]; exact Finset.mem_univ i
      rcases Finset.mem_image.mp hi with ⟨x, hx, hproj⟩
      rw [Finset.mem_filter] at hx
      refine ⟨x, Finset.mem_inter.mpr ⟨hx.1, (mem_blueFiber c proj i x).mpr ⟨?_, hproj⟩⟩⟩
      cases hr : c.is_red x
      · rfl
      · exact absurd hr hx.2
    · intro hall
      ext i
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨x, hx⟩ := hall i
      rw [Finset.mem_inter] at hx
      have hxb := (mem_blueFiber c proj i x).mp hx.2
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx.1, ?_⟩, hxb.2⟩
      simp [hxb.1]
  have hfilter_eq : Finset.univ.filter (fun s : Finset (S n) =>
        ((s.filter (fun x => ¬ c.is_red x)).image proj).card = n) =
      Finset.univ.filter (fun s : Finset (S n) => ∀ i : Fin n, (s ∩ B i).Nonempty) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcond s
  rw [hfilter_eq]
  have hcard_lhs : (Finset.univ.filter (fun s : Finset (S n) => ∀ i : Fin n, (s ∩ B i).Nonempty)).card =
      Fintype.card {s : Finset (S n) // ∀ i : Fin n, (s ∩ B i).Nonempty} := by
    rw [Fintype.card_subtype]
  rw [hcard_lhs]
  let e : {s : Finset (S n) // ∀ i : Fin n, (s ∩ B i).Nonempty} ≃
      {r : Finset (S n) // r ⊆ R} × (∀ i : Fin n, {t : Finset (S n) // t ⊆ B i ∧ t.Nonempty}) :=
    { toFun := fun s =>
        (⟨s.val ∩ R, Finset.inter_subset_right⟩,
         fun i => ⟨s.val ∩ B i, Finset.inter_subset_right, s.property i⟩)
      invFun := fun p =>
        ⟨p.1.val ∪ Finset.univ.biUnion (fun i => (p.2 i).val), by
          intro i
          obtain ⟨x, hx⟩ := (p.2 i).property.2
          refine ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩), (p.2 i).property.1 hx⟩⟩⟩
      left_inv := by
        intro s
        apply Subtype.ext
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hx, _⟩ | ⟨i, hx, _⟩) <;> exact hx
        · intro hx
          cases hr : c.is_red x
          · exact Or.inr ⟨proj x, hx, (mem_blueFiber c proj (proj x) x).mpr ⟨hr, rfl⟩⟩
          · exact Or.inl ⟨hx, (mem_redFinset c x).mpr hr⟩
      right_inv := by
        rintro ⟨⟨r, hr⟩, f⟩
        apply Prod.ext
        · apply Subtype.ext
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hx | ⟨i, hxi⟩, hxR⟩
            · exact hx
            · have h1 := ((mem_blueFiber c proj i x).mp ((f i).property.1 hxi)).1
              have h2 := (mem_redFinset c x).mp hxR
              rw [h1] at h2; cases h2
          · intro hxr
            exact ⟨Or.inl hxr, hr hxr⟩
        · funext j
          apply Subtype.ext
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hxr | ⟨i, hxi⟩, hxBj⟩
            · have h1 := (mem_redFinset c x).mp (hr hxr)
              have h2 := ((mem_blueFiber c proj j x).mp hxBj).1
              rw [h1] at h2; cases h2
            · have hi := ((mem_blueFiber c proj i x).mp ((f i).property.1 hxi)).2
              have hj := ((mem_blueFiber c proj j x).mp hxBj).2
              have hij : i = j := hi.symm.trans hj
              subst hij
              exact hxi
          · intro hxj
            exact ⟨Or.inr ⟨j, hxj⟩, (f j).property.1 hxj⟩ }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi]
  have hRcard : Fintype.card {r : Finset (S n) // r ⊆ R} = 2 ^ R.card := by
    have : Fintype.card {r : Finset (S n) // r ⊆ R} = R.powerset.card := by
      rw [Fintype.card_subtype]
      congr 1
      ext r
      simp
    rw [this, Finset.card_powerset]
  have hBcard : ∀ i : Fin n, Fintype.card {t : Finset (S n) // t ⊆ B i ∧ t.Nonempty} = 2 ^ (B i).card - 1 := by
    intro i
    have : Fintype.card {t : Finset (S n) // t ⊆ B i ∧ t.Nonempty} = ((B i).powerset.erase ∅).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext t
      simp [Finset.nonempty_iff_ne_empty, and_comm]
    rw [this, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
  rw [hRcard]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => hBcard i)

private lemma multiset_blueCol_eq_blueRow (n : ℕ) :
    ∀ (m : ℕ) (c : Coloring n), (redFinset c).card = m →
      Multiset.map (blueCol c) Finset.univ.val = Multiset.map (blueRow c) Finset.univ.val := by
  intro m
  induction m with
  | zero =>
    intro c hm
    have hall_false : ∀ x : S n, c.is_red x = false := by
      intro x
      cases hr : c.is_red x
      · rfl
      · exfalso
        have hx : x ∈ redFinset c := (mem_redFinset c x).mpr hr
        have hpos : 0 < (redFinset c).card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
    have hpt : blueCol c = blueRow c := by
      funext i
      dsimp only [blueCol, blueRow, blueFiber]
      refine Finset.card_bij (fun x _ => ⟨(x.val.2, x.val.1), by
        rw [mem_S_iff]
        have := (mem_S_iff x.val).mp x.property
        dsimp only at this ⊢
        omega⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hall_false _, hx.2⟩
      · intro x₁ _ x₂ _ heq
        have h1 : x₁.val.2 = x₂.val.2 := congrArg (fun z : S n => z.val.1) heq
        have h2 : x₁.val.1 = x₂.val.1 := congrArg (fun z : S n => z.val.2) heq
        exact Subtype.ext (Prod.ext h2 h1)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨(y.val.2, y.val.1), by
          rw [mem_S_iff]
          have := (mem_S_iff y.val).mp y.property
          dsimp only at this ⊢
          omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hall_false _, hy.2⟩
        · exact Subtype.ext (Prod.ext rfl rfl)
    rw [hpt]
  | succ m ih =>
    intro c hm
    have hne : (redFinset c).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := Finset.exists_max_image (redFinset c)
      (fun x : S n => x.val.1.val + x.val.2.val) hne
    have hx₀_red : c.is_red x₀ = true := (mem_redFinset c x₀).mp hx₀_mem
    let h₀ : Fin n := x₀.val.1
    let k₀ : Fin n := x₀.val.2
    have hhk_lt : h₀.val + k₀.val < n := (mem_S_iff x₀.val).mp x₀.property
    let c' : Coloring n :=
      { is_red := fun x => if x = x₀ then false else c.is_red x
        coloring_condition := by
          intro hk hk'
          rcases hk with ⟨⟨h, k⟩, hhk⟩
          rcases hk' with ⟨⟨h', k'⟩, hhk'⟩
          dsimp only
          rintro ⟨hred, hh, hk_le⟩
          by_cases h1 : (⟨(h, k), hhk⟩ : S n) = x₀
          · simp [h1] at hred
          · simp only [h1, ↓reduceIte] at hred
            have hred' : c.is_red ⟨(h', k'), hhk'⟩ = true :=
              c.coloring_condition ⟨(h, k), hhk⟩ ⟨(h', k'), hhk'⟩ ⟨hred, hh, hk_le⟩
            by_cases h2 : (⟨(h', k'), hhk'⟩ : S n) = x₀
            · exfalso
              have hmax := hx₀_max ⟨(h, k), hhk⟩ ((mem_redFinset c _).mpr hred)
              rw [← h2] at hmax
              dsimp only at hmax
              have hh' : h'.val ≤ h.val := hh
              have hk' : k'.val ≤ k.val := hk_le
              have heq1 : h = h' := Fin.ext (by omega)
              have heq2 : k = k' := Fin.ext (by omega)
              apply h1
              rw [← h2]
              exact Subtype.ext (Prod.ext heq1 heq2)
            · simp only [h2, ↓reduceIte]
              exact hred' }
    have hred_erase : redFinset c' = (redFinset c).erase x₀ := by
      ext x
      simp only [redFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, c']
      by_cases hx : x = x₀
      · simp [hx]
      · simp [hx]
    have hcard' : (redFinset c').card = m := by
      rw [hred_erase, Finset.card_erase_of_mem hx₀_mem, hm]
      omega
    have hIH := ih c' hcard'
    have hcol_val : blueCol c h₀ = n - h₀.val - k₀.val - 1 := by
      have hcard_ico : (Finset.Ico (k₀.val + 1) (n - h₀.val)).card = n - h₀.val - k₀.val - 1 := by
        rw [Nat.card_Ico]; omega
      rw [← hcard_ico]
      dsimp only [blueCol, blueFiber]
      refine Finset.card_bij (fun x _ => x.val.2.val) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxlt : x.val.1.val + x.val.2.val < n := (mem_S_iff x.val).mp x.property
        have hgt : k₀.val < x.val.2.val := by
          by_contra hle
          push_neg at hle
          have hred : c.is_red x = true :=
            coloring_cond c x₀ x hx₀_red (le_of_eq hx.2) (Fin.le_def.mpr hle)
          rw [hx.1] at hred; cases hred
        rw [Finset.mem_Ico]
        dsimp only
        have hx1 : x.val.1.val = h₀.val := congrArg Fin.val hx.2
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact Subtype.ext (Prod.ext (hx₁.2.trans hx₂.2.symm) (Fin.ext heq))
      · intro b hb
        rw [Finset.mem_Ico] at hb
        let x : S n := ⟨(h₀, ⟨b, by omega⟩), by rw [mem_S_iff]; dsimp only; omega⟩
        refine ⟨x, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, rfl⟩
        cases hr : c.is_red x
        · rfl
        · exfalso
          have hmax := hx₀_max x ((mem_redFinset c x).mpr hr)
          dsimp only [x, h₀, k₀] at hmax
          omega
    have hrow_val : blueRow c k₀ = n - h₀.val - k₀.val - 1 := by
      have hcard_ico : (Finset.Ico (h₀.val + 1) (n - k₀.val)).card = n - h₀.val - k₀.val - 1 := by
        rw [Nat.card_Ico]; omega
      rw [← hcard_ico]
      dsimp only [blueRow, blueFiber]
      refine Finset.card_bij (fun x _ => x.val.1.val) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxlt : x.val.1.val + x.val.2.val < n := (mem_S_iff x.val).mp x.property
        have hgt : h₀.val < x.val.1.val := by
          by_contra hle
          push_neg at hle
          have hred : c.is_red x = true :=
            coloring_cond c x₀ x hx₀_red (Fin.le_def.mpr hle) (le_of_eq hx.2)
          rw [hx.1] at hred; cases hred
        rw [Finset.mem_Ico]
        dsimp only
        have hx2 : x.val.2.val = k₀.val := congrArg Fin.val hx.2
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact Subtype.ext (Prod.ext (Fin.ext heq) (hx₁.2.trans hx₂.2.symm))
      · intro a ha
        rw [Finset.mem_Ico] at ha
        let x : S n := ⟨(⟨a, by omega⟩, k₀), by rw [mem_S_iff]; dsimp only; omega⟩
        refine ⟨x, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, rfl⟩
        cases hr : c.is_red x
        · rfl
        · exfalso
          have hmax := hx₀_max x ((mem_redFinset c x).mpr hr)
          dsimp only [x, h₀, k₀] at hmax
          omega
    let v : ℕ := n - h₀.val - k₀.val - 1
    have hcol_ne : ∀ h : Fin n, h ≠ h₀ → blueCol c' h = blueCol c h := by
      intro h hh
      dsimp only [blueCol, blueFiber]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c']
      by_cases hx : x = x₀
      · subst hx; simp [h₀, hh.symm]
      · simp [hx]
    have hrow_ne : ∀ k : Fin n, k ≠ k₀ → blueRow c' k = blueRow c k := by
      intro k hk
      dsimp only [blueRow, blueFiber]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c']
      by_cases hx : x = x₀
      · subst hx; simp [k₀, hk.symm]
      · simp [hx]
    have hcol_eq : blueCol c' h₀ = v + 1 := by
      have hins : blueFiber c' (fun x => x.val.1) h₀ = insert x₀ (blueFiber c (fun x => x.val.1) h₀) := by
        ext x
        simp only [blueFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, c']
        by_cases hx : x = x₀
        · subst hx; simp [h₀]
        · simp [hx]
      have hnotmem : x₀ ∉ blueFiber c (fun x => x.val.1) h₀ := by
        simp [blueFiber, hx₀_red]
      dsimp only [blueCol]
      rw [hins, Finset.card_insert_of_notMem hnotmem]
      exact congrArg (· + 1) hcol_val
    have hrow_eq : blueRow c' k₀ = v + 1 := by
      have hins : blueFiber c' (fun x => x.val.2) k₀ = insert x₀ (blueFiber c (fun x => x.val.2) k₀) := by
        ext x
        simp only [blueFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, c']
        by_cases hx : x = x₀
        · subst hx; simp [k₀]
        · simp [hx]
      have hnotmem : x₀ ∉ blueFiber c (fun x => x.val.2) k₀ := by
        simp [blueFiber, hx₀_red]
      dsimp only [blueRow]
      rw [hins, Finset.card_insert_of_notMem hnotmem]
      exact congrArg (· + 1) hrow_val
    have huniv_col : (Finset.univ : Finset (Fin n)).val = h₀ ::ₘ (Finset.univ.erase h₀).val := by
      calc (Finset.univ : Finset (Fin n)).val
          = (insert h₀ (Finset.univ.erase h₀)).val := by rw [Finset.insert_erase (Finset.mem_univ h₀)]
        _ = h₀ ::ₘ (Finset.univ.erase h₀).val := Finset.insert_val_of_notMem (Finset.notMem_erase h₀ _)
    have huniv_row : (Finset.univ : Finset (Fin n)).val = k₀ ::ₘ (Finset.univ.erase k₀).val := by
      calc (Finset.univ : Finset (Fin n)).val
          = (insert k₀ (Finset.univ.erase k₀)).val := by rw [Finset.insert_erase (Finset.mem_univ k₀)]
        _ = k₀ ::ₘ (Finset.univ.erase k₀).val := Finset.insert_val_of_notMem (Finset.notMem_erase k₀ _)
    have hmap_col_rest : Multiset.map (blueCol c') (Finset.univ.erase h₀).val =
        Multiset.map (blueCol c) (Finset.univ.erase h₀).val := by
      apply Multiset.map_congr rfl
      intro h hh
      exact hcol_ne h (Finset.mem_erase.mp hh).1
    have hmap_row_rest : Multiset.map (blueRow c') (Finset.univ.erase k₀).val =
        Multiset.map (blueRow c) (Finset.univ.erase k₀).val := by
      apply Multiset.map_congr rfl
      intro k hk
      exact hrow_ne k (Finset.mem_erase.mp hk).1
    have hcons : (v + 1) ::ₘ Multiset.map (blueCol c) (Finset.univ.erase h₀).val =
        (v + 1) ::ₘ Multiset.map (blueRow c) (Finset.univ.erase k₀).val := by
      calc (v + 1) ::ₘ Multiset.map (blueCol c) (Finset.univ.erase h₀).val
          = blueCol c' h₀ ::ₘ Multiset.map (blueCol c') (Finset.univ.erase h₀).val := by
              rw [hcol_eq, hmap_col_rest]
        _ = Multiset.map (blueCol c') Finset.univ.val := by
              rw [huniv_col, Multiset.map_cons]
        _ = Multiset.map (blueRow c') Finset.univ.val := hIH
        _ = blueRow c' k₀ ::ₘ Multiset.map (blueRow c') (Finset.univ.erase k₀).val := by
              rw [huniv_row, Multiset.map_cons]
        _ = (v + 1) ::ₘ Multiset.map (blueRow c) (Finset.univ.erase k₀).val := by
              rw [hrow_eq, hmap_row_rest]
    have hrest : Multiset.map (blueCol c) (Finset.univ.erase h₀).val =
        Multiset.map (blueRow c) (Finset.univ.erase k₀).val :=
      (Multiset.cons_inj_right (v + 1)).mp hcons
    calc Multiset.map (blueCol c) Finset.univ.val
        = blueCol c h₀ ::ₘ Multiset.map (blueCol c) (Finset.univ.erase h₀).val := by
            rw [huniv_col, Multiset.map_cons]
      _ = v ::ₘ Multiset.map (blueCol c) (Finset.univ.erase h₀).val := by rw [hcol_val]
      _ = v ::ₘ Multiset.map (blueRow c) (Finset.univ.erase k₀).val := by rw [hrest]
      _ = blueRow c k₀ ::ₘ Multiset.map (blueRow c) (Finset.univ.erase k₀).val := by rw [hrow_val]
      _ = Multiset.map (blueRow c) Finset.univ.val := by
            rw [huniv_row, Multiset.map_cons]

/--
$S$ is the set of all $(h,k)$ with $h,k$ non-negative integers such that $h + k < n$. Each element of $S$ is colored red or blue, so that if $(h,k)$ is red and $h' \le h,k' \le k$, then $(h',k')$ is also red. A type $1$ subset of $S$ has $n$ blue elements with different first member and a type $2$ subset of $S$ has $n$ blue elements with different second member. Show that there are the same number of type $1$ and type $2$ subsets.
-/
theorem imo_2002_p1 (n : ℕ) (c : Coloring n):
    #{ s | is_type_1 c s }.toFinset = #{ s | is_type_2 c s }.toFinset := by
  have h1 : { s | is_type_1 c s }.toFinset =
      Finset.univ.filter (fun s : Finset (S n) =>
        ((s.filter (fun x => ¬ c.is_red x)).image (fun x : S n => x.val.1)).card = n) := by
    ext s
    simp [is_type_1]
  have h2 : { s | is_type_2 c s }.toFinset =
      Finset.univ.filter (fun s : Finset (S n) =>
        ((s.filter (fun x => ¬ c.is_red x)).image (fun x : S n => x.val.2)).card = n) := by
    ext s
    simp [is_type_2]
  rw [h1, h2, card_subsets_hitting_all c (fun x => x.val.1), card_subsets_hitting_all c (fun x => x.val.2)]
  congr 1
  have hms := multiset_blueCol_eq_blueRow n (redFinset c).card c rfl
  have hprod : ∀ f : Fin n → ℕ,
      ∏ i : Fin n, (2 ^ f i - 1) = ((Multiset.map f Finset.univ.val).map (fun m => 2 ^ m - 1)).prod := by
    intro f
    rw [Multiset.map_map]
    rfl
  change ∏ i : Fin n, (2 ^ blueCol c i - 1) = ∏ i : Fin n, (2 ^ blueRow c i - 1)
  rw [hprod (blueCol c), hprod (blueRow c), hms]
