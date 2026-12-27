import Mathlib

structure Domino (n k : ℕ) where
  carrier : Finset (Fin n × Fin (2 * k))
  card : carrier.card = 2
  -- the two positions of the domino
  position : ∀ i ∈ carrier, ∀ j ∈ carrier, i ≠ j →
    -- i and j are on the same row and (i is left to j or j is left to i)
    (i.1.val = j.1.val ∧ (i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val)) ∨ -- or
    -- i and j are on the same column and (i is above j or j is above i)
    (i.2.val = j.2.val ∧ (i.1.val + 1 = j.1.val ∨ j.1.val + 1 = i.1.val))

noncomputable instance {n k} : Fintype (Domino n k) :=
  Fintype.ofInjective Domino.carrier <| by
    rintro ⟨carrier, _⟩ ⟨carrier', _⟩ (rfl : carrier = carrier')
    rfl

structure PerfectCover (n k : ℕ) where
  -- the collections of tiles, each tile is a domino
  d_set : Finset (Domino n k)
  d_card : d_set.card = n * k
  -- every position on the board is covered by some dominos
  covers : ∀ i : Fin n × Fin (2 * k), ∃ d ∈ d_set, i ∈ d.carrier

noncomputable instance {n k} : Fintype (PerfectCover n k) :=
  Fintype.ofInjective PerfectCover.d_set <| by
    rintro ⟨d, _⟩ ⟨d', _⟩ (rfl : d = d')
    rfl

abbrev egmo_2022_p5_solution : Set ℕ := {n : ℕ | ∃ r : ℕ, 0 < r ∧ n + 1 = 2 ^ r}

section Helpers

open Classical

private lemma domino_ext {n k : ℕ} {d₁ d₂ : Domino n k} (h : d₁.carrier = d₂.carrier) : d₁ = d₂ := by
  cases d₁; cases d₂; congr

private lemma perfectCover_ext {n k : ℕ} {P₁ P₂ : PerfectCover n k} (h : P₁.d_set = P₂.d_set) :
    P₁ = P₂ := by
  cases P₁; cases P₂; congr

private lemma even_card_of_involution_no_fix {α : Type*} [DecidableEq α]
    (f : α → α) (hf : Function.Involutive f) :
    ∀ s : Finset α, (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f x ≠ x) → Even s.card := by
  intro s
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    intro hclosed hnofix
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simpa using hcard.symm⟩
    · have hfx : f x ∈ s := hclosed x hx
      have hne : f x ≠ x := hnofix x hx
      let s' := (s.erase x).erase (f x)
      have hfx_er : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_er
        have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have hclosed' : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        simp only [s', Finset.mem_erase] at hy ⊢
        rcases hy with ⟨hy_fx, hy_x, hy_s⟩
        refine ⟨?_, ?_, hclosed y hy_s⟩
        · intro h
          exact hy_x (hf.injective h)
        · intro h
          have : y = f x := by rw [← hf y, h]
          exact hy_fx this
      have hnofix' : ∀ y ∈ s', f y ≠ y := fun y hy =>
        hnofix y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have heven' : Even s'.card := ih s'.card (by omega) s' rfl hclosed' hnofix'
      rcases heven' with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩

private lemma odd_card_iff_odd_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hf : Function.Involutive f) :
    Odd (Fintype.card α) ↔ Odd (Fintype.card {x : α // f x = x}) := by
  classical
  let s_fix := Finset.univ.filter (fun x : α => f x = x)
  let s_mov := Finset.univ.filter (fun x : α => f x ≠ x)
  have hsum : s_fix.card + s_mov.card = Fintype.card α := by
    simpa [s_fix, s_mov, Finset.card_univ] using
      Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α)) (p := fun x => f x = x)
  have heven : Even s_mov.card := by
    apply even_card_of_involution_no_fix f hf s_mov
    · intro x hx
      simp only [s_mov, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro h
      rw [hf x] at h
      exact hx h.symm
    · intro x hx
      simp only [s_mov, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx
  have hfix_card : Fintype.card {x : α // f x = x} = s_fix.card := by
    rw [Fintype.card_subtype]
  rw [hfix_card, ← hsum]
  rcases heven with ⟨t, ht⟩
  constructor <;> rintro ⟨u, hu⟩
  · exact ⟨u - t, by omega⟩
  · exact ⟨u + t, by omega⟩

private lemma even_card_of_fixedPointFree_involution {α : Type*} [Fintype α]
    (f : α → α) (hf : Function.Involutive f) (hnofix : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  have := even_card_of_involution_no_fix f hf Finset.univ (fun _ _ => Finset.mem_univ _) (fun x _ => hnofix x)
  simpa using this

private lemma perfectCover_disjoint {n k : ℕ} (P : PerfectCover n k)
    {d₁ d₂ : Domino n k} (hd₁ : d₁ ∈ P.d_set) (hd₂ : d₂ ∈ P.d_set)
    {c : Fin n × Fin (2 * k)} (hc₁ : c ∈ d₁.carrier) (hc₂ : c ∈ d₂.carrier) :
    d₁ = d₂ := by
  classical
  by_contra hne
  have huniv : (Finset.univ : Finset (Fin n × Fin (2 * k))) ⊆ P.d_set.biUnion Domino.carrier := by
    intro x _
    rcases P.covers x with ⟨d, hd, hxd⟩
    exact Finset.mem_biUnion.mpr ⟨d, hd, hxd⟩
  have hle : 2 * (n * k) ≤ (P.d_set.biUnion Domino.carrier).card := by
    have h1 := Finset.card_le_card huniv
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
    have hmul : n * (2 * k) = 2 * (n * k) := by ring
    omega
  let rest := (P.d_set.erase d₁).biUnion Domino.carrier
  have hbi : P.d_set.biUnion Domino.carrier = d₁.carrier ∪ rest := by
    ext x
    simp only [rest, Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨d, hd, hxd⟩
      by_cases h : d = d₁
      · left; exact h ▸ hxd
      · right; exact ⟨d, ⟨h, hd⟩, hxd⟩
    · rintro (hx | ⟨d, ⟨_, hd⟩, hxd⟩)
      · exact ⟨d₁, hd₁, hx⟩
      · exact ⟨d, hd, hxd⟩
  have hc_rest : c ∈ rest :=
    Finset.mem_biUnion.mpr ⟨d₂, Finset.mem_erase.mpr ⟨Ne.symm hne, hd₂⟩, hc₂⟩
  have hinter : 1 ≤ (d₁.carrier ∩ rest).card :=
    Finset.one_le_card.mpr ⟨c, Finset.mem_inter.mpr ⟨hc₁, hc_rest⟩⟩
  have hunion := Finset.card_union_add_card_inter d₁.carrier rest
  have hrest_le : rest.card ≤ ∑ d ∈ P.d_set.erase d₁, d.carrier.card := Finset.card_biUnion_le
  have hsum_rest : ∑ d ∈ P.d_set.erase d₁, d.carrier.card = 2 * (P.d_set.erase d₁).card := by
    rw [Finset.sum_congr rfl (fun d _ => d.card), Finset.sum_const, smul_eq_mul, mul_comm]
  have herase_card : (P.d_set.erase d₁).card + 1 = n * k := by
    rw [Finset.card_erase_add_one hd₁, P.d_card]
  have hd1_card : d₁.carrier.card = 2 := d₁.card
  rw [hbi] at hle
  omega

-- Diagonal reflection for 2a × 2a boards (a ≥ 1)
private def swapDomino {a : ℕ} (d : Domino (2 * a) a) : Domino (2 * a) a where
  carrier := d.carrier.image Prod.swap
  card := by
    rw [Finset.card_image_of_injective _ Prod.swap_injective, d.card]
  position := by
    intro i hi j hj hij
    rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
    rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
    have hij' : i' ≠ j' := fun h => hij (by rw [h])
    rcases d.position i' hi' j' hj' hij' with h | h
    · right; simpa using h
    · left; simpa using h

private lemma swapDomino_involutive {a : ℕ} : Function.Involutive (@swapDomino a) := by
  intro d
  apply domino_ext
  ext x
  simp only [swapDomino, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨x.swap, ⟨x, hx, rfl⟩, Prod.swap_swap x⟩

private noncomputable def swapCover {a : ℕ} (P : PerfectCover (2 * a) a) : PerfectCover (2 * a) a where
  d_set := P.d_set.image swapDomino
  d_card := by
    rw [Finset.card_image_of_injective _ swapDomino_involutive.injective, P.d_card]
  covers := by
    intro i
    rcases P.covers i.swap with ⟨d, hd, hi⟩
    exact ⟨swapDomino d, Finset.mem_image_of_mem _ hd,
      Finset.mem_image.mpr ⟨i.swap, hi, Prod.swap_swap i⟩⟩

private lemma swapCover_involutive {a : ℕ} : Function.Involutive (@swapCover a) := by
  intro P
  apply perfectCover_ext
  ext d
  simp only [swapCover, Finset.mem_image]
  constructor
  · rintro ⟨d', ⟨d'', hd'', rfl⟩, rfl⟩
    rwa [swapDomino_involutive]
  · intro hd
    exact ⟨swapDomino d, ⟨d, hd, rfl⟩, swapDomino_involutive d⟩

private lemma even_perfectCover_square (a : ℕ) (ha : 0 < a) :
    Even (Fintype.card (PerfectCover (2 * a) a)) := by
  apply even_card_of_fixedPointFree_involution swapCover swapCover_involutive
  intro P hfix
  let z : Fin (2 * a) × Fin (2 * a) := (⟨0, by omega⟩, ⟨0, by omega⟩)
  rcases P.covers z with ⟨d, hd, hz⟩
  have hne_empty : (d.carrier.erase z).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_erase_add_one hz
    have := d.card
    omega
  rcases hne_empty with ⟨w, hw⟩
  rcases Finset.mem_erase.mp hw with ⟨hwz, hwd⟩
  have hw_diag : w.1.val ≠ w.2.val := by
    rcases d.position z hz w hwd hwz.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [z] at h1 h2; omega
    · simp only [z] at h1 h2; omega
  have hsd_mem : swapDomino d ∈ P.d_set := by
    rw [← hfix]
    exact Finset.mem_image_of_mem _ hd
  have hz_sd : z ∈ (swapDomino d).carrier := by
    exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  have hsd_eq : swapDomino d = d := perfectCover_disjoint P hsd_mem hd hz_sd hz
  have hws_in_d : w.swap ∈ d.carrier := by
    rw [← hsd_eq]
    exact Finset.mem_image_of_mem _ hwd
  have hws_ne_w : w.swap ≠ w := by
    intro h
    have := congr_arg Prod.fst h
    simp only [Prod.fst_swap] at this
    exact hw_diag (congr_arg Fin.val this).symm
  have hws_ne_z : w.swap ≠ z := by
    intro h
    apply hwz
    have := congr_arg Prod.swap h
    simpa [z] using this
  have h3 : ({z, w, w.swap} : Finset _).card ≤ d.carrier.card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({z, w, w.swap} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hws_ne_w.symm]
    · simp [hwz.symm, hws_ne_z.symm]
  have := d.card
  omega

-- Horizontal midline reflection for (2 * m + 1) × (2 * k) boards
private def flipRow {m : ℕ} (r : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  ⟨2 * m - r.val, by omega⟩

private lemma flipRow_involutive {m : ℕ} : Function.Involutive (@flipRow m) := by
  intro r
  ext
  simp only [flipRow]
  omega

private def flipCell {m k : ℕ} (x : Fin (2 * m + 1) × Fin (2 * k)) :
    Fin (2 * m + 1) × Fin (2 * k) :=
  (flipRow x.1, x.2)

private lemma flipCell_involutive {m k : ℕ} : Function.Involutive (@flipCell m k) := by
  intro ⟨r, c⟩
  simp [flipCell, flipRow_involutive r]

private def flipDomino {m k : ℕ} (d : Domino (2 * m + 1) k) : Domino (2 * m + 1) k where
  carrier := d.carrier.image flipCell
  card := by
    rw [Finset.card_image_of_injective _ flipCell_involutive.injective, d.card]
  position := by
    intro i hi j hj hij
    rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
    rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
    have hij' : i' ≠ j' := fun h => hij (by rw [h])
    rcases d.position i' hi' j' hj' hij' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, h2⟩
      simp only [flipCell, flipRow]
      omega
    · right
      refine ⟨h1, ?_⟩
      simp only [flipCell, flipRow]
      have hi1 := i'.1.isLt
      have hj1 := j'.1.isLt
      omega

private lemma flipDomino_involutive {m k : ℕ} : Function.Involutive (@flipDomino m k) := by
  intro d
  apply domino_ext
  ext x
  simp only [flipDomino, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    rwa [flipCell_involutive]
  · intro hx
    exact ⟨flipCell x, ⟨x, hx, rfl⟩, flipCell_involutive x⟩

private noncomputable def flipCover {m k : ℕ} (P : PerfectCover (2 * m + 1) k) : PerfectCover (2 * m + 1) k where
  d_set := P.d_set.image flipDomino
  d_card := by
    rw [Finset.card_image_of_injective _ flipDomino_involutive.injective, P.d_card]
  covers := by
    intro i
    rcases P.covers (flipCell i) with ⟨d, hd, hi⟩
    exact ⟨flipDomino d, Finset.mem_image_of_mem _ hd,
      Finset.mem_image.mpr ⟨flipCell i, hi, flipCell_involutive i⟩⟩

private lemma flipCover_involutive {m k : ℕ} : Function.Involutive (@flipCover m k) := by
  intro P
  apply perfectCover_ext
  ext d
  simp only [flipCover, Finset.mem_image]
  constructor
  · rintro ⟨d', ⟨d'', hd'', rfl⟩, rfl⟩
    rwa [flipDomino_involutive]
  · intro hd
    exact ⟨flipDomino d, ⟨d, hd, rfl⟩, flipDomino_involutive d⟩

private def midDomino (m k : ℕ) (j : Fin k) : Domino (2 * m + 1) k where
  carrier := {(⟨m, by omega⟩, ⟨2 * j.val, by omega⟩),
              (⟨m, by omega⟩, ⟨2 * j.val + 1, by omega⟩)}
  card := by
    rw [Finset.card_pair]
    intro h
    have := congr_arg (fun p : Fin (2 * m + 1) × Fin (2 * k) => p.2.val) h
    simp at this
  position := by
    intro i hi j' hj' hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj'
    rcases hi with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact absurd rfl hij
    · left; simp
    · left; simp
    · exact absurd rfl hij

private lemma midDomino_injective (m k : ℕ) : Function.Injective (midDomino m k) := by
  intro j₁ j₂ h
  have hmem : ((⟨m, by omega⟩ : Fin (2 * m + 1)), (⟨2 * j₁.val, by omega⟩ : Fin (2 * k))) ∈
      (midDomino m k j₂).carrier := by
    rw [← h]
    simp [midDomino]
  simp only [midDomino, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq] at hmem
  ext
  omega

private lemma flipDomino_midDomino (m k : ℕ) (j : Fin k) :
    flipDomino (midDomino m k j) = midDomino m k j := by
  apply domino_ext
  ext x
  simp only [flipDomino, midDomino, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩
    · left; ext <;> simp [flipCell, flipRow]; omega
    · right; ext <;> simp [flipCell, flipRow]; omega
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, by ext <;> simp [flipCell, flipRow]; omega⟩
    · exact ⟨_, Or.inr rfl, by ext <;> simp [flipCell, flipRow]; omega⟩

private def embedTopCell {m k : ℕ} (x : Fin m × Fin (2 * k)) : Fin (2 * m + 1) × Fin (2 * k) :=
  (⟨x.1.val, by omega⟩, x.2)

private lemma embedTopCell_injective {m k : ℕ} : Function.Injective (@embedTopCell m k) := by
  intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
  simp only [embedTopCell, Prod.mk.injEq, Fin.mk.injEq] at h
  ext <;> simp [h]

private def embedTopDomino {m k : ℕ} (d : Domino m k) : Domino (2 * m + 1) k where
  carrier := d.carrier.image embedTopCell
  card := by
    rw [Finset.card_image_of_injective _ embedTopCell_injective, d.card]
  position := by
    intro i hi j hj hij
    rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
    rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
    have hij' : i' ≠ j' := fun h => hij (by rw [h])
    simpa [embedTopCell] using d.position i' hi' j' hj' hij'

private lemma embedTopDomino_injective {m k : ℕ} : Function.Injective (@embedTopDomino m k) := by
  intro d₁ d₂ h
  apply domino_ext
  have hc : d₁.carrier.image embedTopCell = d₂.carrier.image embedTopCell :=
    congr_arg Domino.carrier h
  exact Finset.image_injective embedTopCell_injective hc

private lemma fixed_mid_horizontal {m k : ℕ} {P : PerfectCover (2 * m + 1) k}
    (hfix : flipCover P = P) {d : Domino (2 * m + 1) k} (hd : d ∈ P.d_set)
    {x y : Fin (2 * m + 1) × Fin (2 * k)} (hx : x ∈ d.carrier) (hy : y ∈ d.carrier)
    (hxm : x.1.val = m) : y.1.val = m := by
  by_contra hym
  have hfx : flipCell x = x := by
    ext
    · simp only [flipCell, flipRow]; omega
    · rfl
  have hfy_ne_y : flipCell y ≠ y := by
    intro h
    have := congr_arg (fun p : Fin (2 * m + 1) × Fin (2 * k) => p.1.val) h
    simp only [flipCell, flipRow] at this
    omega
  have hfy_ne_x : flipCell y ≠ x := by
    intro h
    have := congr_arg (fun p : Fin (2 * m + 1) × Fin (2 * k) => p.1.val) h
    simp only [flipCell, flipRow] at this
    omega
  have hxy : x ≠ y := fun h => hym (h ▸ hxm)
  have hfd_mem : flipDomino d ∈ P.d_set := by
    rw [← hfix]
    exact Finset.mem_image_of_mem _ hd
  have hx_fd : x ∈ (flipDomino d).carrier :=
    Finset.mem_image.mpr ⟨x, hx, hfx⟩
  have hfd_eq : flipDomino d = d := perfectCover_disjoint P hfd_mem hd hx_fd hx
  have hfy_in_d : flipCell y ∈ d.carrier := by
    rw [← hfd_eq]
    exact Finset.mem_image_of_mem _ hy
  have h3 : ({x, y, flipCell y} : Finset _).card ≤ d.carrier.card := by
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : ({x, y, flipCell y} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hfy_ne_y.symm]
    · simp [hxy, hfy_ne_x.symm]
  have := d.card
  omega

private lemma fixed_mid_dominoes {m k : ℕ} {P : PerfectCover (2 * m + 1) k}
    (hfix : flipCover P = P) :
    ∀ j : Fin k, midDomino m k j ∈ P.d_set := by
  intro ⟨j, hj⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    let c0 : Fin (2 * m + 1) × Fin (2 * k) := (⟨m, by omega⟩, ⟨2 * j, by omega⟩)
    rcases P.covers c0 with ⟨d, hd, hc0⟩
    have hne_empty : (d.carrier.erase c0).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_erase_add_one hc0
      have := d.card
      omega
    rcases hne_empty with ⟨w, hw⟩
    rcases Finset.mem_erase.mp hw with ⟨hwc0, hwd⟩
    have hwm : w.1.val = m := fixed_mid_horizontal hfix hd hc0 hwd rfl
    have hw_col : w.2.val + 1 = 2 * j ∨ 2 * j + 1 = w.2.val := by
      rcases d.position c0 hc0 w hwd hwc0.symm with ⟨_, h⟩ | ⟨_, h⟩
      · simpa [c0] using h.symm
      · simp [c0] at h; omega
    have hw_right : w.2.val = 2 * j + 1 := by
      rcases hw_col with hleft | hright
      · exfalso
        have hjpos : 0 < j := by omega
        have hprev : midDomino m k ⟨j - 1, by omega⟩ ∈ P.d_set := ih (j - 1) (by omega) (by omega)
        have hw_in_prev : w ∈ (midDomino m k ⟨j - 1, by omega⟩).carrier := by
          simp only [midDomino, Finset.mem_insert, Finset.mem_singleton]
          right
          ext
          · exact hwm
          · simp; omega
        have hdeq : d = midDomino m k ⟨j - 1, by omega⟩ :=
          perfectCover_disjoint P hd hprev hwd hw_in_prev
        rw [hdeq] at hc0
        simp only [midDomino, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq,
          c0] at hc0
        omega
      · omega
    have hd_eq : d = midDomino m k ⟨j, hj⟩ := by
      apply domino_ext
      have hsub : (midDomino m k ⟨j, hj⟩).carrier ⊆ d.carrier := by
        intro z hz
        simp only [midDomino, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hc0
        · convert hwd using 1
          ext
          · exact hwm.symm
          · exact hw_right.symm
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [d.card, (midDomino m k ⟨j, hj⟩).card])).symm
    rwa [← hd_eq]

private lemma fixed_domino_trichotomy {m k : ℕ} {P : PerfectCover (2 * m + 1) k}
    (hfix : flipCover P = P) {d : Domino (2 * m + 1) k} (hd : d ∈ P.d_set) :
    (∀ x ∈ d.carrier, x.1.val < m) ∨
    (∃ j : Fin k, d = midDomino m k j) ∨
    (∀ x ∈ d.carrier, m < x.1.val) := by
  have hne : d.carrier.Nonempty := Finset.card_pos.mp (by rw [d.card]; omega)
  rcases hne with ⟨x₀, hx₀⟩
  rcases lt_trichotomy x₀.1.val m with hlt | heq | hgt
  · left
    intro y hy
    by_cases hyx : y = x₀
    · rwa [hyx]
    · by_contra hge
      push_neg at hge
      rcases d.position x₀ hx₀ y hy (Ne.symm hyx) with ⟨h1, _⟩ | ⟨_, h2⟩
      · omega
      · have hym : y.1.val = m := by omega
        have := fixed_mid_horizontal hfix hd hy hx₀ hym
        omega
  · right; left
    let j : Fin k := ⟨x₀.2.val / 2, by omega⟩
    refine ⟨j, ?_⟩
    have hj_mem : midDomino m k j ∈ P.d_set := fixed_mid_dominoes hfix j
    have hx₀_in : x₀ ∈ (midDomino m k j).carrier := by
      simp only [midDomino, Finset.mem_insert, Finset.mem_singleton]
      by_cases hmod : x₀.2.val % 2 = 0
      · left; ext; exact heq; simp [j]; omega
      · right; ext; exact heq; simp [j]; omega
    exact perfectCover_disjoint P hd hj_mem hx₀ hx₀_in
  · right; right
    intro y hy
    by_cases hyx : y = x₀
    · rwa [hyx]
    · by_contra hle
      push_neg at hle
      rcases d.position x₀ hx₀ y hy (Ne.symm hyx) with ⟨h1, _⟩ | ⟨_, h2⟩
      · omega
      · have hym : y.1.val = m := by omega
        have := fixed_mid_horizontal hfix hd hy hx₀ hym
        omega

private def projTopDomino {m k : ℕ} (d : Domino (2 * m + 1) k)
    (h : ∀ x ∈ d.carrier, x.1.val < m) : Domino m k where
  carrier := d.carrier.attach.image (fun x => (⟨x.1.1.val, h x.1 x.2⟩, x.1.2))
  card := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, d.card]
    · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
      ext
      · exact hab.1
      · exact congr_arg Fin.val hab.2
  position := by
    intro i hi j hj hij
    rcases Finset.mem_image.mp hi with ⟨⟨i', hi'⟩, _, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨⟨j', hj'⟩, _, rfl⟩
    have hij' : i' ≠ j' := fun heq => hij (by subst heq; rfl)
    simpa using d.position i' hi' j' hj' hij'

private lemma embed_projTopDomino {m k : ℕ} (d : Domino (2 * m + 1) k)
    (h : ∀ x ∈ d.carrier, x.1.val < m) :
    embedTopDomino (projTopDomino d h) = d := by
  apply domino_ext
  ext x
  simp only [embedTopDomino, projTopDomino, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    convert hy using 1
  · intro hx
    exact ⟨(⟨x.1.val, h x hx⟩, x.2), ⟨x, hx, rfl⟩, by ext <;> rfl⟩

private lemma proj_embedTopDomino {m k : ℕ} (d : Domino m k)
    (h : ∀ x ∈ (embedTopDomino d).carrier, x.1.val < m) :
    projTopDomino (embedTopDomino d) h = d := by
  apply embedTopDomino_injective
  exact embed_projTopDomino (embedTopDomino d) h

private noncomputable def fixed_equiv_top (m k : ℕ) :
    {P : PerfectCover (2 * m + 1) k // flipCover P = P} ≃ PerfectCover m k := by
  classical
  let toFun : {P : PerfectCover (2 * m + 1) k // flipCover P = P} → PerfectCover m k := fun ⟨P, hfix⟩ =>
    let topSet := P.d_set.filter (fun d => ∀ x ∈ d.carrier, x.1.val < m)
    let midSet := Finset.univ.image (midDomino m k)
    let botSet := P.d_set.filter (fun d => ∀ x ∈ d.carrier, m < x.1.val)
    have hbot_eq : botSet = topSet.image flipDomino := by
      ext d
      simp only [botSet, topSet, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hd, hgt⟩
        refine ⟨flipDomino d, ⟨?_, ?_⟩, flipDomino_involutive d⟩
        · rw [← hfix]; exact Finset.mem_image_of_mem _ hd
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          have := hgt y hy
          simp only [flipCell, flipRow]
          omega
      · rintro ⟨d', ⟨hd', hlt⟩, rfl⟩
        refine ⟨by rw [← hfix]; exact Finset.mem_image_of_mem _ hd', ?_⟩
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have := hlt y hy
        simp only [flipCell, flipRow]
        omega
    have hpart : P.d_set = topSet ∪ (midSet ∪ botSet) := by
      ext d
      simp only [topSet, midSet, botSet, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hd
        rcases fixed_domino_trichotomy hfix hd with h1 | ⟨j, rfl⟩ | h3
        · exact Or.inl ⟨hd, h1⟩
        · exact Or.inr (Or.inl ⟨j, rfl⟩)
        · exact Or.inr (Or.inr ⟨hd, h3⟩)
      · rintro (⟨hd, _⟩ | ⟨j, rfl⟩ | ⟨hd, _⟩)
        · exact hd
        · exact fixed_mid_dominoes hfix j
        · exact hd
    have hdisj_mb : Disjoint midSet botSet := by
      rw [Finset.disjoint_left]
      intro d hdm hdb
      rcases Finset.mem_image.mp hdm with ⟨j, _, rfl⟩
      have hgt := (Finset.mem_filter.mp hdb).2
      have h0 : ((⟨m, by omega⟩ : Fin (2 * m + 1)), (⟨2 * j.val, by omega⟩ : Fin (2 * k))) ∈
          (midDomino m k j).carrier := by simp [midDomino]
      have := hgt _ h0
      simp at this
    have hdisj_tmb : Disjoint topSet (midSet ∪ botSet) := by
      rw [Finset.disjoint_left]
      intro d hdt hdmb
      have hlt := (Finset.mem_filter.mp hdt).2
      have hne : d.carrier.Nonempty := Finset.card_pos.mp (by rw [d.card]; omega)
      rcases hne with ⟨x, hx⟩
      have hxlt := hlt x hx
      rcases Finset.mem_union.mp hdmb with hdm | hdb
      · rcases Finset.mem_image.mp hdm with ⟨j, _, rfl⟩
        simp only [midDomino, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp at hxlt
      · have hxgt := (Finset.mem_filter.mp hdb).2 x hx
        omega
    have htop_card : topSet.card = m * k := by
      have hc1 : P.d_set.card = topSet.card + (midSet.card + botSet.card) := by
        rw [hpart, Finset.card_union_of_disjoint hdisj_tmb,
            Finset.card_union_of_disjoint hdisj_mb]
      have hmid_card : midSet.card = k := by
        rw [Finset.card_image_of_injective _ (midDomino_injective m k), Finset.card_univ,
            Fintype.card_fin]
      have hbot_card : botSet.card = topSet.card := by
        rw [hbot_eq, Finset.card_image_of_injective _ flipDomino_involutive.injective]
      have hp := P.d_card
      have hmul : (2 * m + 1) * k = 2 * (m * k) + k := by ring
      omega
    { d_set := topSet.attach.image (fun d => projTopDomino d.1 (Finset.mem_filter.mp d.2).2)
      d_card := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, htop_card]
        · intro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ heq
          ext
          have := congr_arg embedTopDomino heq
          rwa [embed_projTopDomino, embed_projTopDomino] at this
      covers := by
        intro i
        rcases P.covers (embedTopCell i) with ⟨d, hd, hi⟩
        have hlt : ∀ x ∈ d.carrier, x.1.val < m := by
          rcases fixed_domino_trichotomy hfix hd with h1 | ⟨j, rfl⟩ | h3
          · exact h1
          · simp only [midDomino, embedTopCell, Finset.mem_insert, Finset.mem_singleton,
              Prod.mk.injEq, Fin.mk.injEq] at hi
            omega
          · have := h3 _ hi
            simp only [embedTopCell] at this
            omega
        have hdt : d ∈ topSet := Finset.mem_filter.mpr ⟨hd, hlt⟩
        refine ⟨projTopDomino d hlt, Finset.mem_image.mpr ⟨⟨d, hdt⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        simp only [projTopDomino, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨embedTopCell i, hi, by ext <;> rfl⟩ }
  let invFun : PerfectCover m k → {P : PerfectCover (2 * m + 1) k // flipCover P = P} := fun Q =>
    let topSet := Q.d_set.image embedTopDomino
    let midSet := Finset.univ.image (midDomino m k)
    let botSet := topSet.image flipDomino
    have htop_lt : ∀ d ∈ topSet, ∀ x ∈ d.carrier, x.1.val < m := by
      intro d hd x hx
      rcases Finset.mem_image.mp hd with ⟨d', _, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      exact y.1.isLt
    have hbot_gt : ∀ d ∈ botSet, ∀ x ∈ d.carrier, m < x.1.val := by
      intro d hd x hx
      rcases Finset.mem_image.mp hd with ⟨d', hd', rfl⟩
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have := htop_lt d' hd' y hy
      simp only [flipCell, flipRow]
      omega
    have hdisj_mb : Disjoint midSet botSet := by
      rw [Finset.disjoint_left]
      intro d hdm hdb
      rcases Finset.mem_image.mp hdm with ⟨j, _, rfl⟩
      have h0 : ((⟨m, by omega⟩ : Fin (2 * m + 1)), (⟨2 * j.val, by omega⟩ : Fin (2 * k))) ∈
          (midDomino m k j).carrier := by simp [midDomino]
      have := hbot_gt _ hdb _ h0
      simp at this
    have hdisj_tmb : Disjoint topSet (midSet ∪ botSet) := by
      rw [Finset.disjoint_left]
      intro d hdt hdmb
      have hne : d.carrier.Nonempty := Finset.card_pos.mp (by rw [d.card]; omega)
      rcases hne with ⟨x, hx⟩
      have hxlt := htop_lt d hdt x hx
      rcases Finset.mem_union.mp hdmb with hdm | hdb
      · rcases Finset.mem_image.mp hdm with ⟨j, _, rfl⟩
        simp only [midDomino, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp at hxlt
      · have hxgt := hbot_gt d hdb x hx
        omega
    ⟨{ d_set := topSet ∪ (midSet ∪ botSet)
       d_card := by
         rw [Finset.card_union_of_disjoint hdisj_tmb, Finset.card_union_of_disjoint hdisj_mb]
         have ht : topSet.card = m * k := by
           rw [Finset.card_image_of_injective _ embedTopDomino_injective, Q.d_card]
         have hm : midSet.card = k := by
           rw [Finset.card_image_of_injective _ (midDomino_injective m k), Finset.card_univ,
               Fintype.card_fin]
         have hb : botSet.card = topSet.card := by
           rw [Finset.card_image_of_injective _ flipDomino_involutive.injective]
         have hmul : (2 * m + 1) * k = 2 * (m * k) + k := by ring
         omega
       covers := by
         intro x
         rcases lt_trichotomy x.1.val m with hlt | heq | hgt
         · rcases Q.covers (⟨x.1.val, hlt⟩, x.2) with ⟨d, hd, hxd⟩
           refine ⟨embedTopDomino d, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd), ?_⟩
           exact Finset.mem_image.mpr ⟨(⟨x.1.val, hlt⟩, x.2), hxd, by ext <;> rfl⟩
         · let j : Fin k := ⟨x.2.val / 2, by omega⟩
           refine ⟨midDomino m k j, Finset.mem_union_right _
             (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))), ?_⟩
           simp only [midDomino, Finset.mem_insert, Finset.mem_singleton]
           by_cases hmod : x.2.val % 2 = 0
           · left; ext; exact heq; simp [j]; omega
           · right; ext; exact heq; simp [j]; omega
         · have hfl : (flipCell x).1.val < m := by
             simp only [flipCell, flipRow]; omega
           rcases Q.covers (⟨(flipCell x).1.val, hfl⟩, x.2) with ⟨d, hd, hxd⟩
           refine ⟨flipDomino (embedTopDomino d), Finset.mem_union_right _
             (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hd))), ?_⟩
           refine Finset.mem_image.mpr ⟨flipCell x, ?_, flipCell_involutive x⟩
           exact Finset.mem_image.mpr ⟨(⟨(flipCell x).1.val, hfl⟩, x.2), hxd, by ext <;> rfl⟩ }, by
      apply perfectCover_ext
      ext d
      simp only [flipCover, topSet, midSet, botSet, Finset.mem_image, Finset.mem_union,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨d', (⟨q, hq, rfl⟩ | ⟨j, rfl⟩ | ⟨d'', ⟨q, hq, rfl⟩, rfl⟩), rfl⟩
        · exact Or.inr (Or.inr ⟨embedTopDomino q, ⟨q, hq, rfl⟩, rfl⟩)
        · rw [flipDomino_midDomino]; exact Or.inr (Or.inl ⟨j, rfl⟩)
        · rw [flipDomino_involutive]; exact Or.inl ⟨q, hq, rfl⟩
      · rintro (⟨q, hq, rfl⟩ | ⟨j, rfl⟩ | ⟨d'', ⟨q, hq, rfl⟩, rfl⟩)
        · exact ⟨flipDomino (embedTopDomino q),
            Or.inr (Or.inr ⟨embedTopDomino q, ⟨q, hq, rfl⟩, rfl⟩), flipDomino_involutive _⟩
        · exact ⟨midDomino m k j, Or.inr (Or.inl ⟨j, rfl⟩), flipDomino_midDomino m k j⟩
        · exact ⟨embedTopDomino q, Or.inl ⟨q, hq, rfl⟩, rfl⟩⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨P, hfix⟩
    ext1
    apply perfectCover_ext
    ext d
    simp only [toFun, invFun, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro (⟨q, ⟨d', ⟨hd', hlt'⟩, rfl⟩, rfl⟩ | ⟨j, rfl⟩ | ⟨d'', ⟨q, ⟨d', ⟨hd', hlt'⟩, rfl⟩, rfl⟩, rfl⟩)
      · rwa [embed_projTopDomino]
      · exact fixed_mid_dominoes hfix j
      · rw [embed_projTopDomino, ← hfix]
        exact Finset.mem_image_of_mem _ hd'
    · intro hd
      rcases fixed_domino_trichotomy hfix hd with hlt | ⟨j, rfl⟩ | hgt
      · left
        exact ⟨projTopDomino d hlt, ⟨d, ⟨hd, hlt⟩, rfl⟩, embed_projTopDomino d hlt⟩
      · right; left; exact ⟨j, rfl⟩
      · right; right
        have hfd_mem : flipDomino d ∈ P.d_set := by
          rw [← hfix]; exact Finset.mem_image_of_mem _ hd
        have hfd_lt : ∀ x ∈ (flipDomino d).carrier, x.1.val < m := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          have := hgt y hy
          simp only [flipCell, flipRow]
          omega
        exact ⟨flipDomino d, ⟨projTopDomino (flipDomino d) hfd_lt,
          ⟨flipDomino d, ⟨hfd_mem, hfd_lt⟩, rfl⟩, embed_projTopDomino _ _⟩,
          flipDomino_involutive d⟩
  · intro Q
    apply perfectCover_ext
    ext d
    simp only [toFun, invFun, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_union, Finset.mem_univ]
    constructor
    · rintro ⟨d', ⟨(⟨q, hq, rfl⟩ | ⟨j, rfl⟩ | ⟨d'', ⟨q, hq, rfl⟩, rfl⟩), hlt'⟩, rfl⟩
      · rwa [proj_embedTopDomino]
      · have h0 : ((⟨m, by omega⟩ : Fin (2 * m + 1)), (⟨2 * j.val, by omega⟩ : Fin (2 * k))) ∈
            (midDomino m k j).carrier := by simp [midDomino]
        have := hlt' _ h0
        simp at this
      · have hne : (embedTopDomino q).carrier.Nonempty :=
          Finset.card_pos.mp (by rw [(embedTopDomino q).card]; omega)
        rcases hne with ⟨y, hy⟩
        rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
        have hfy : flipCell (embedTopCell z) ∈ (flipDomino (embedTopDomino q)).carrier :=
          Finset.mem_image_of_mem _ hy
        have := hlt' _ hfy
        simp only [flipCell, flipRow, embedTopCell] at this
        have := z.1.isLt
        omega
    · intro hd
      have hlt : ∀ x ∈ (embedTopDomino d).carrier, x.1.val < m := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        exact y.1.isLt
      exact ⟨embedTopDomino d, ⟨Or.inl ⟨d, hd, rfl⟩, hlt⟩, proj_embedTopDomino d hlt⟩

private lemma odd_perfectCover_step (m k : ℕ) :
    Odd (Fintype.card (PerfectCover (2 * m + 1) k)) ↔ Odd (Fintype.card (PerfectCover m k)) := by
  classical
  rw [odd_card_iff_odd_fixed flipCover flipCover_involutive,
      Fintype.card_congr (fixed_equiv_top m k)]

private lemma odd_perfectCover_zero (k : ℕ) : Odd (Fintype.card (PerfectCover 0 k)) := by
  haveI : Unique (PerfectCover 0 k) :=
    { default := ⟨∅, by simp, fun i => Fin.elim0 i.1⟩
      uniq := fun P => by
        apply perfectCover_ext
        have h : P.d_set.card = 0 := by simpa using P.d_card
        exact Finset.card_eq_zero.mp h }
  rw [Fintype.card_unique]
  exact odd_one

private lemma odd_of_pow_two_sub_one (r : ℕ) (hr : 0 < r) (k : ℕ) :
    Odd (Fintype.card (PerfectCover (2 ^ r - 1) k)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      simpa using (odd_perfectCover_step 0 k).mpr (odd_perfectCover_zero k)
    · have hpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have heq : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by
        rw [pow_succ]; omega
      rw [heq]
      exact (odd_perfectCover_step (2 ^ r - 1) k).mpr (ih hpos)

private lemma pow_two_of_all_odd :
    ∀ n : ℕ, 0 < n → (∀ k > 0, Odd (Fintype.card (PerfectCover n k))) →
      ∃ r : ℕ, 0 < r ∧ n + 1 = 2 ^ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hall
    rcases Nat.even_or_odd n with ⟨a, rfl⟩ | ⟨m, rfl⟩
    · exfalso
      have ha : 0 < a := by omega
      have h2a : a + a = 2 * a := by omega
      rw [h2a] at hall
      have hodd := hall a ha
      have heven := even_perfectCover_square a ha
      exact (Nat.not_even_iff_odd.mpr hodd) heven
    · by_cases hm : m = 0
      · subst hm
        exact ⟨1, by omega, by norm_num⟩
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        have hall_m : ∀ k > 0, Odd (Fintype.card (PerfectCover m k)) := fun k hk =>
          (odd_perfectCover_step m k).mp (hall k hk)
        rcases ih m (by omega) hmpos hall_m with ⟨r, hr, hmr⟩
        exact ⟨r + 1, by omega, by rw [pow_succ]; omega⟩

end Helpers

/--
For all positive integers $n, k$, let $f(n, 2k)$ be the number of ways an $n \times 2k$ board can be fully covered by $nk$ dominoes of size $2 \times 1$. (For example, $f(2,2)=2$ and $f(3,2)=3$.)\nFind all positive integers $n$ such that for every positive integer $k$, the number $f(n, 2k)$ is odd.
-/
theorem egmo_2022_p5 : {n | n > 0 ∧ ∀ k > 0, Odd (Fintype.card (PerfectCover n k))} =
    egmo_2022_p5_solution := by
  ext n
  constructor
  · rintro ⟨hn, hall⟩
    exact pow_two_of_all_odd n hn hall
  · rintro ⟨r, hr, hnr⟩
    have hpow : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have hn_eq : n = 2 ^ r - 1 := by omega
    refine ⟨by omega, fun k _ => ?_⟩
    rw [hn_eq]
    exact odd_of_pow_two_sub_one r hr k
