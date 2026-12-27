import Mathlib

open scoped Classical Finset

instance {N : ℕ} : CircularOrder (Fin N) := LinearOrder.toCircularOrder _

variable {α : Type*} [CircularOrder α] {a b c d : α}

-- In a circular order, the property that `a, b, c, d` are in that order.
def SBtw₄ (a b c d : α) : Prop := sbtw a b c ∧ sbtw c d a

lemma sbtw₄_swap : SBtw₄ a b c d ↔ SBtw₄ c d a b := and_comm

variable {N : ℕ}

-- The diagonals of the `N`-gon.
abbrev Diagonal (N : ℕ) := {e : Sym2 (Fin N) // ¬ e.IsDiag}

namespace Diagonal

def Intersect (d₁ d₂ : Diagonal N) : Prop :=
  Sym2.lift₂ {
    val a b c d := SBtw₄ a c b d ∨ SBtw₄ a d b c
    property a b c d := by
      simp only [eq_iff_iff]; constructor <;> rw [sbtw₄_swap, or_comm, sbtw₄_swap]
  } d₁.1 d₂.1

def Good (d : Diagonal N) : Prop :=
  Sym2.lift {
    val a b := Odd (a.val + b.val : ℕ)
    property a b := by simp [add_comm]
  } d.1

end Diagonal

-- if a collection of `2N - 3` distinct diagonal are pairwise non-intersecting, they dissect the
-- N-gon
structure TriangleDissection (N : ℕ) where
  diagonals : Fin (2 * N - 3) ↪ Diagonal N
  pairwise_not_intersect_diagonals : Pairwise fun i j ↦ ¬ (diagonals i).Intersect (diagonals j)

noncomputable def TriangleDissection.numOfIsoscelesTriangle (C : TriangleDissection N) : ℕ := by
  classical exact
  #{(a, b, c) : Fin N × Fin N × Fin N |
    ∃ (hab : a < b) (hbc : b < c),
      -- The edges of the triangle belong to the diagonals
      (∃ i, C.diagonals i = s(a, b)) ∧
      (∃ i, C.diagonals i = s(b, c)) ∧
      (∃ i, C.diagonals i = s(c, a)) ∧
      -- The triangle has two good diagonals
      ( Diagonal.Good ⟨s(a, b), by simpa using hab.ne⟩ ∧
        Diagonal.Good ⟨s(b, c), by simpa using hbc.ne⟩ ∨
        Diagonal.Good ⟨s(b, c), by simpa using hbc.ne⟩ ∧
        Diagonal.Good ⟨s(c, a), by simpa using (hab.trans hbc).ne'⟩ ∨
        Diagonal.Good ⟨s(c, a), by simpa using (hab.trans hbc).ne'⟩ ∧
        Diagonal.Good ⟨s(a, b), by simpa using hab.ne⟩) ∧
      -- The triangle has two sides of equal length
      ((b.val - a.val : ℤ) = c.val - b.val ∨
       (c.val - b.val : ℤ) = N + a.val - c.val ∨
       (N + a.val - c.val : ℤ) = b.val - a.val)}

abbrev imo_2006_p2_solution : ℕ := 1003

-- Helper constructors and basic properties for diagonals

private def mkD {N : ℕ} (a b : Fin N) (h : a ≠ b) : Diagonal N :=
  ⟨s(a, b), by simpa using h⟩

private lemma diag_eq_mkD_lt {N : ℕ} (d : Diagonal N) :
    ∃ a b : Fin N, ∃ h : a < b, d = mkD a b h.ne := by
  rcases d with ⟨e, he⟩
  refine Sym2.ind (fun x y => ?_) e he
  intro hxy
  have hne : x ≠ y := by simpa using hxy
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨x, y, hlt, rfl⟩
  · refine ⟨y, x, hgt, Subtype.ext ?_⟩
    exact Sym2.eq_swap

private lemma intersect_mkD_iff {N : ℕ} {a b c d : Fin N} (hab : a < b) (hcd : c < d) :
    (mkD a b hab.ne).Intersect (mkD c d hcd.ne) ↔
      (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  change SBtw₄ a c b d ∨ SBtw₄ a d b c ↔ _
  simp only [SBtw₄, Fin.sbtw_iff, Fin.lt_iff_val_lt_val] at *
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
    · right; rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · left; exact ⟨Or.inl ⟨h1, h2⟩, Or.inr (Or.inr ⟨by omega, h3⟩)⟩
    · right; exact ⟨Or.inl ⟨h2, h3⟩, Or.inr (Or.inl ⟨h1, by omega⟩)⟩

private lemma not_intersect_self {N : ℕ} (d : Diagonal N) : ¬ d.Intersect d := by
  rcases diag_eq_mkD_lt d with ⟨a, b, hab, rfl⟩
  rw [intersect_mkD_iff hab hab]
  simp only [Fin.lt_iff_val_lt_val]
  omega

private def mapDiag {M N : ℕ} (f : Fin M ↪ Fin N) : Diagonal M ↪ Diagonal N where
  toFun d := ⟨Sym2.map f d.1, by
    rcases d with ⟨e, he⟩
    refine Sym2.ind (fun x y => ?_) e he
    intro hxy
    simp only [Sym2.map_pair_eq, Sym2.isDiag_iff_proj_eq] at hxy ⊢
    exact fun h => hxy (f.injective h)⟩
  inj' d₁ d₂ h := by
    apply Subtype.ext
    have hval : Sym2.map f d₁.1 = Sym2.map f d₂.1 := congrArg Subtype.val h
    exact Sym2.map.injective f.injective hval

private lemma mapDiag_intersect_iff_mono {M N : ℕ} (f : Fin M ↪o Fin N) (d₁ d₂ : Diagonal M) :
    (mapDiag f.toEmbedding d₁).Intersect (mapDiag f.toEmbedding d₂) ↔ d₁.Intersect d₂ := by
  rcases diag_eq_mkD_lt d₁ with ⟨a, b, hab, rfl⟩
  rcases diag_eq_mkD_lt d₂ with ⟨c, d, hcd, rfl⟩
  have h1 : f a < f b := f.lt_iff_lt.mpr hab
  have h2 : f c < f d := f.lt_iff_lt.mpr hcd
  have heq1 : mapDiag f.toEmbedding (mkD a b hab.ne) = mkD (f a) (f b) h1.ne := rfl
  have heq2 : mapDiag f.toEmbedding (mkD c d hcd.ne) = mkD (f c) (f d) h2.ne := rfl
  rw [heq1, heq2, intersect_mkD_iff h1 h2, intersect_mkD_iff hab hcd]
  simp only [f.lt_iff_lt]

-- Part 1: Non-crossing diagonals on Fin M have card ≤ 2*M - 3, and equality gives triangles

private lemma card_boundary_diagonals (M : ℕ) (hM : 3 ≤ M) (E : Finset (Diagonal M))
    (hno : ∀ a b : Fin M, ∀ hab : a < b, mkD a b hab.ne ∈ E →
      b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = M - 1)) :
    E.card ≤ M := by
  let g : Fin M → Diagonal M := fun i =>
    if hi : i.val + 1 < M then
      mkD i ⟨i.val + 1, hi⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    else
      mkD ⟨0, by omega⟩ ⟨M - 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hsub : E ⊆ Finset.univ.image g := by
    intro d hd
    rcases diag_eq_mkD_lt d with ⟨a, b, hab, rfl⟩
    have hcase := hno a b hab hd
    rw [Finset.mem_image]
    rcases hcase with hsucc | ⟨ha0, hbM⟩
    · refine ⟨a, Finset.mem_univ _, ?_⟩
      have hi : a.val + 1 < M := by omega
      dsimp [g]
      rw [dif_pos hi]
      apply Subtype.ext
      change s(a, (⟨a.val + 1, hi⟩ : Fin M)) = s(a, b)
      have hb : (⟨a.val + 1, hi⟩ : Fin M) = b := Fin.ext (by dsimp; omega)
      rw [hb]
    · refine ⟨⟨M - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hi : ¬ (M - 1 + 1 < M) := by omega
      dsimp [g]
      rw [dif_neg hi]
      apply Subtype.ext
      change s((⟨0, by omega⟩ : Fin M), (⟨M - 1, by omega⟩ : Fin M)) = s(a, b)
      have ha : (⟨0, by omega⟩ : Fin M) = a := Fin.ext (by dsimp; omega)
      have hb : (⟨M - 1, by omega⟩ : Fin M) = b := Fin.ext (by dsimp; omega)
      rw [ha, hb]
  calc E.card ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
    _ = M := by simp

private def splitF1 {M : ℕ} (u v : Fin M) (huv : u.val + 1 < v.val) :
    Fin (v.val - u.val + 1) ↪o Fin M :=
  OrderEmbedding.ofStrictMono
    (fun k => ⟨u.val + k.val, by have := v.isLt; have := k.isLt; omega⟩)
    (fun i j hij => by simp only [Fin.lt_iff_val_lt_val] at hij ⊢; omega)

private def splitF2 {M : ℕ} (u v : Fin M) (huv : u.val + 1 < v.val) :
    Fin (M - (v.val - u.val) + 1) ↪o Fin M :=
  OrderEmbedding.ofStrictMono
    (fun k => if hk : k.val ≤ u.val
      then ⟨k.val, by have := u.isLt; omega⟩
      else ⟨k.val + (v.val - u.val - 1), by have := v.isLt; have := k.isLt; omega⟩)
    (fun i j hij => by
      simp only [Fin.lt_iff_val_lt_val] at hij ⊢
      by_cases hi : i.val ≤ u.val <;> by_cases hj : j.val ≤ u.val
      · rw [dif_pos hi, dif_pos hj]; dsimp; omega
      · rw [dif_pos hi, dif_neg hj]; dsimp; omega
      · omega
      · rw [dif_neg hi, dif_neg hj]; dsimp; omega)

private lemma splitF1_val {M : ℕ} (u v : Fin M) (huv : u.val + 1 < v.val)
    (k : Fin (v.val - u.val + 1)) :
    (splitF1 u v huv k).val = u.val + k.val := rfl

private lemma splitF2_val {M : ℕ} (u v : Fin M) (huv : u.val + 1 < v.val)
    (k : Fin (M - (v.val - u.val) + 1)) :
    (splitF2 u v huv k).val = if k.val ≤ u.val then k.val else k.val + (v.val - u.val - 1) := by
  unfold splitF2
  dsimp [OrderEmbedding.ofStrictMono]
  split_ifs <;> rfl

private lemma split_noncrossing {M : ℕ} (hM : 4 ≤ M) (E : Finset (Diagonal M))
    (hnc : ∀ d₁ ∈ E, ∀ d₂ ∈ E, ¬ d₁.Intersect d₂)
    (u v : Fin M) (huv : u.val + 1 < v.val) (hnotb : ¬ (u.val = 0 ∧ v.val = M - 1))
    (huv_mem : mkD u v (by intro h; rw [h] at huv; omega) ∈ E) :
    let M₁ := v.val - u.val + 1
    let M₂ := M - (v.val - u.val) + 1
    let E₁ := Finset.univ.filter (fun d : Diagonal M₁ => mapDiag (splitF1 u v huv).toEmbedding d ∈ E)
    let E₂ := Finset.univ.filter (fun d : Diagonal M₂ => mapDiag (splitF2 u v huv).toEmbedding d ∈ E)
    3 ≤ M₁ ∧ M₁ < M ∧ 3 ≤ M₂ ∧ M₂ < M ∧ M₁ + M₂ = M + 2 ∧
    (∀ d₁ ∈ E₁, ∀ d₂ ∈ E₁, ¬ d₁.Intersect d₂) ∧
    (∀ d₁ ∈ E₂, ∀ d₂ ∈ E₂, ¬ d₁.Intersect d₂) ∧
    E.card + 1 = E₁.card + E₂.card := by
  classical
  intro M₁ M₂ E₁ E₂
  let f₁ := splitF1 u v huv
  let f₂ := splitF2 u v huv
  have hM1_ge : 3 ≤ M₁ := by omega
  have hM1_lt : M₁ < M := by have := v.isLt; omega
  have hM2_ge : 3 ≤ M₂ := by have := v.isLt; omega
  have hM2_lt : M₂ < M := by omega
  have hsum : M₁ + M₂ = M + 2 := by have := v.isLt; omega
  have hnc1 : ∀ d₁ ∈ E₁, ∀ d₂ ∈ E₁, ¬ d₁.Intersect d₂ := by
    intro d₁ h1 d₂ h2 hint
    rw [← mapDiag_intersect_iff_mono f₁] at hint
    exact hnc _ (Finset.mem_filter.mp h1).2 _ (Finset.mem_filter.mp h2).2 hint
  have hnc2 : ∀ d₁ ∈ E₂, ∀ d₂ ∈ E₂, ¬ d₁.Intersect d₂ := by
    intro d₁ h1 d₂ h2 hint
    rw [← mapDiag_intersect_iff_mono f₂] at hint
    exact hnc _ (Finset.mem_filter.mp h1).2 _ (Finset.mem_filter.mp h2).2 hint
  let A₁ := E₁.image (mapDiag f₁.toEmbedding)
  let A₂ := E₂.image (mapDiag f₂.toEmbedding)
  have hA1_card : A₁.card = E₁.card := Finset.card_image_of_injective E₁ (mapDiag f₁.toEmbedding).injective
  have hA2_card : A₂.card = E₂.card := Finset.card_image_of_injective E₂ (mapDiag f₂.toEmbedding).injective
  have hunion : A₁ ∪ A₂ = E := by
    ext d
    simp only [Finset.mem_union, A₁, A₂, Finset.mem_image, E₁, E₂, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨d', hd', rfl⟩ | ⟨d', hd', rfl⟩) <;> exact hd'
    · intro hd
      rcases diag_eq_mkD_lt d with ⟨x, y, hxy, rfl⟩
      have hxy_ne : x ≠ y := hxy.ne
      have huv_lt : u < v := by simp only [Fin.lt_iff_val_lt_val]; omega
      have hni := hnc _ hd _ huv_mem
      have hne_uv : mkD u v (by intro h; rw [h] at huv; omega) = mkD u v huv_lt.ne := rfl
      rw [hne_uv, intersect_mkD_iff hxy huv_lt] at hni
      simp only [Fin.lt_iff_val_lt_val] at hxy hni
      by_cases h1 : u.val ≤ x.val ∧ y.val ≤ v.val
      · left
        let x' : Fin M₁ := ⟨x.val - u.val, by omega⟩
        let y' : Fin M₁ := ⟨y.val - u.val, by omega⟩
        have hxy' : x' ≠ y' := by intro h; have := congrArg Fin.val h; dsimp [x', y'] at this; omega
        have hmap : mapDiag f₁.toEmbedding (mkD x' y' hxy') = mkD x y hxy_ne := by
          apply Subtype.ext
          change s(f₁ x', f₁ y') = s(x, y)
          have hx : f₁ x' = x := Fin.ext (by rw [show f₁ = splitF1 u v huv from rfl, splitF1_val]; dsimp [x']; omega)
          have hy : f₁ y' = y := Fin.ext (by rw [show f₁ = splitF1 u v huv from rfl, splitF1_val]; dsimp [y']; omega)
          rw [hx, hy]
        exact ⟨mkD x' y' hxy', by rw [hmap]; exact hd, hmap⟩
      · right
        have h2x : x.val ≤ u.val ∨ v.val ≤ x.val := by
          by_contra h
          push_neg at h
          exact hni (Or.inr ⟨h.1, h.2, by omega⟩)
        have h2y : y.val ≤ u.val ∨ v.val ≤ y.val := by
          by_contra h
          push_neg at h
          exact hni (Or.inl ⟨by omega, h.1, h.2⟩)
        let x' : Fin M₂ := if hx : x.val ≤ u.val then ⟨x.val, by have := x.isLt; omega⟩ else ⟨x.val - (v.val - u.val - 1), by have := x.isLt; omega⟩
        let y' : Fin M₂ := if hy : y.val ≤ u.val then ⟨y.val, by have := y.isLt; omega⟩ else ⟨y.val - (v.val - u.val - 1), by have := y.isLt; omega⟩
        have hx : f₂ x' = x := by
          apply Fin.ext
          rw [show f₂ = splitF2 u v huv from rfl, splitF2_val]
          by_cases hxu : x.val ≤ u.val
          · have hxval : x'.val = x.val := by dsimp [x']; rw [dif_pos hxu]
            rw [hxval, if_pos hxu]
          · have hxval : x'.val = x.val - (v.val - u.val - 1) := by dsimp [x']; rw [dif_neg hxu]
            rw [hxval, if_neg (by omega)]; omega
        have hy : f₂ y' = y := by
          apply Fin.ext
          rw [show f₂ = splitF2 u v huv from rfl, splitF2_val]
          by_cases hyu : y.val ≤ u.val
          · have hyval : y'.val = y.val := by dsimp [y']; rw [dif_pos hyu]
            rw [hyval, if_pos hyu]
          · have hyval : y'.val = y.val - (v.val - u.val - 1) := by dsimp [y']; rw [dif_neg hyu]
            rw [hyval, if_neg (by omega)]; omega
        have hxy' : x' ≠ y' := by
          intro h
          have : x = y := by rw [← hx, ← hy, h]
          exact hxy_ne this
        have hmap : mapDiag f₂.toEmbedding (mkD x' y' hxy') = mkD x y hxy_ne := by
          apply Subtype.ext
          change s(f₂ x', f₂ y') = s(x, y)
          rw [hx, hy]
        exact ⟨mkD x' y' hxy', by rw [hmap]; exact hd, hmap⟩
  have hinter : A₁ ∩ A₂ = {mkD u v (by intro h; rw [h] at huv; omega)} := by
    ext d
    simp only [Finset.mem_inter, Finset.mem_singleton, A₁, A₂, Finset.mem_image, E₁, E₂,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨d₁, _, rfl⟩, ⟨d₂, _, heq⟩⟩
      rcases diag_eq_mkD_lt d₁ with ⟨a₁, b₁, hab₁, rfl⟩
      rcases diag_eq_mkD_lt d₂ with ⟨a₂, b₂, hab₂, rfl⟩
      have hsym : s(f₂ a₂, f₂ b₂) = s(f₁ a₁, f₁ b₁) := congrArg Subtype.val heq
      have h1lt : f₁ a₁ < f₁ b₁ := f₁.lt_iff_lt.mpr hab₁
      have h2lt : f₂ a₂ < f₂ b₂ := f₂.lt_iff_lt.mpr hab₂
      have hpairs : (f₂ a₂ = f₁ a₁ ∧ f₂ b₂ = f₁ b₁) ∨ (f₂ a₂ = f₁ b₁ ∧ f₂ b₂ = f₁ a₁) := by
        simpa [Sym2.eq_iff] using hsym
      have heqab : f₂ a₂ = f₁ a₁ ∧ f₂ b₂ = f₁ b₁ := by
        rcases hpairs with h | ⟨h1, h2⟩
        · exact h
        · exfalso
          rw [h1, h2] at h2lt
          exact lt_asymm h1lt h2lt
      have hrange : ∀ (p : Fin M₁) (q : Fin M₂), f₂ q = f₁ p → (f₁ p).val = u.val ∨ (f₁ p).val = v.val := by
        intro p q hpq
        have hval := congrArg Fin.val hpq
        have hp_lt := p.isLt; have hq_lt := q.isLt
        rw [show f₂ = splitF2 u v huv from rfl, splitF2_val,
            show f₁ = splitF1 u v huv from rfl, splitF1_val] at hval
        rw [show f₁ = splitF1 u v huv from rfl, splitF1_val]
        split_ifs at hval <;> omega
      have ha_uv := hrange a₁ a₂ heqab.1
      have hb_uv := hrange b₁ b₂ heqab.2
      have h1lt' : (f₁ a₁).val < (f₁ b₁).val := h1lt
      have hau : f₁ a₁ = u := Fin.ext (by omega)
      have hbv : f₁ b₁ = v := Fin.ext (by omega)
      apply Subtype.ext
      change s(f₁ a₁, f₁ b₁) = s(u, v)
      rw [hau, hbv]
    · rintro rfl
      constructor
      · let a₁ : Fin M₁ := ⟨0, by omega⟩
        let b₁ : Fin M₁ := ⟨M₁ - 1, by omega⟩
        have hne1 : a₁ ≠ b₁ := by intro h; have := congrArg Fin.val h; dsimp [a₁, b₁] at this; omega
        have hmap1 : mapDiag f₁.toEmbedding (mkD a₁ b₁ hne1) = mkD u v (by intro h; rw [h] at huv; omega) := by
          apply Subtype.ext
          change s(f₁ a₁, f₁ b₁) = s(u, v)
          have ha : f₁ a₁ = u := Fin.ext (by rw [show f₁ = splitF1 u v huv from rfl, splitF1_val]; dsimp [a₁])
          have hb : f₁ b₁ = v := Fin.ext (by rw [show f₁ = splitF1 u v huv from rfl, splitF1_val]; dsimp [b₁]; omega)
          rw [ha, hb]
        exact ⟨mkD a₁ b₁ hne1, by rw [hmap1]; exact huv_mem, hmap1⟩
      · let a₂ : Fin M₂ := ⟨u.val, by have := v.isLt; omega⟩
        let b₂ : Fin M₂ := ⟨u.val + 1, by have := v.isLt; omega⟩
        have hne2 : a₂ ≠ b₂ := by intro h; have := congrArg Fin.val h; dsimp [a₂, b₂] at this; omega
        have hmap2 : mapDiag f₂.toEmbedding (mkD a₂ b₂ hne2) = mkD u v (by intro h; rw [h] at huv; omega) := by
          apply Subtype.ext
          change s(f₂ a₂, f₂ b₂) = s(u, v)
          have ha : f₂ a₂ = u := Fin.ext (by
            rw [show f₂ = splitF2 u v huv from rfl, splitF2_val]; dsimp [a₂]; rw [if_pos (le_refl _)])
          have hb : f₂ b₂ = v := Fin.ext (by
            rw [show f₂ = splitF2 u v huv from rfl, splitF2_val]; dsimp [b₂]; rw [if_neg (by omega)]; omega)
          rw [ha, hb]
        exact ⟨mkD a₂ b₂ hne2, by rw [hmap2]; exact huv_mem, hmap2⟩
  have hcard_eq : E.card + 1 = E₁.card + E₂.card := by
    have h := Finset.card_union_add_card_inter A₁ A₂
    rw [hunion, hinter, Finset.card_singleton, hA1_card, hA2_card] at h
    exact h
  exact ⟨hM1_ge, hM1_lt, hM2_ge, hM2_lt, hsum, hnc1, hnc2, hcard_eq⟩

private lemma noncrossing_main :
    ∀ M : ℕ, 3 ≤ M → ∀ E : Finset (Diagonal M),
      (∀ d₁ ∈ E, ∀ d₂ ∈ E, ¬ d₁.Intersect d₂) →
      E.card ≤ 2 * M - 3 ∧
      (E.card = 2 * M - 3 →
        ∀ a b : Fin M, ∀ (hab : a.val + 1 < b.val),
          mkD a b (by intro h; rw [h] at hab; omega) ∈ E →
          ∃ c : Fin M, ∃ (hac : a < c) (hcb : c < b),
            mkD a c hac.ne ∈ E ∧
            mkD c b hcb.ne ∈ E) := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM E hnc
    by_cases hM3 : M = 3
    · subst hM3
      let d01 : Diagonal 3 := mkD ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
      let d02 : Diagonal 3 := mkD ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
      let d12 : Diagonal 3 := mkD ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)
      have huniv : (Finset.univ : Finset (Diagonal 3)) = {d01, d02, d12} := by
        ext d
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases diag_eq_mkD_lt d with ⟨a, b, hab, rfl⟩
        have ha_lt := a.isLt; have hb_lt := b.isLt
        have hab' : a.val < b.val := hab
        by_cases ha0 : a.val = 0
        · by_cases hb1 : b.val = 1
          · left
            apply Subtype.ext; change s(a, b) = s(⟨0, _⟩, ⟨1, _⟩)
            rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, show b = ⟨1, by omega⟩ from Fin.ext hb1]
          · right; left
            apply Subtype.ext; change s(a, b) = s(⟨0, _⟩, ⟨2, _⟩)
            have hb2 : b = ⟨2, by omega⟩ := Fin.ext (by change b.val = 2; omega)
            rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, hb2]
        · right; right
          apply Subtype.ext; change s(a, b) = s(⟨1, _⟩, ⟨2, _⟩)
          have ha1 : a = ⟨1, by omega⟩ := Fin.ext (by change a.val = 1; omega)
          have hb2 : b = ⟨2, by omega⟩ := Fin.ext (by change b.val = 2; omega)
          rw [ha1, hb2]
      have hcard_univ : (Finset.univ : Finset (Diagonal 3)).card = 3 := by
        rw [huniv]
        have h1 : d01 ≠ d02 := by intro h; have := congrArg Subtype.val h; simp [d01, d02, mkD] at this
        have h2 : d01 ≠ d12 := by intro h; have := congrArg Subtype.val h; simp [d01, d12, mkD] at this
        have h3 : d02 ≠ d12 := by intro h; have := congrArg Subtype.val h; simp [d02, d12, mkD] at this
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
            Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
      have hle : E.card ≤ 3 := by
        calc E.card ≤ (Finset.univ : Finset (Diagonal 3)).card := Finset.card_le_univ E
          _ = 3 := hcard_univ
      refine ⟨hle, ?_⟩
      intro heq a b hab _
      have hE_univ : E = Finset.univ := Finset.eq_univ_of_card E (by rw [Fintype.card, hcard_univ]; omega)
      have ha0 : a.val = 0 := by have := b.isLt; omega
      have hb2 : b.val = 2 := by have := b.isLt; omega
      refine ⟨⟨1, by omega⟩, by simp only [Fin.lt_iff_val_lt_val]; omega,
        by simp only [Fin.lt_iff_val_lt_val]; omega, ?_, ?_⟩ <;> rw [hE_univ] <;> exact Finset.mem_univ _
    · have hM4 : 4 ≤ M := by omega
      by_cases hex : ∃ u v : Fin M, ∃ huv : u.val + 1 < v.val, ¬ (u.val = 0 ∧ v.val = M - 1) ∧
          mkD u v (by intro h; rw [h] at huv; omega) ∈ E
      · have hle : E.card ≤ 2 * M - 3 := by
          rcases hex with ⟨u, v, huv, hnotb, huv_mem⟩
          have hs := split_noncrossing hM4 E hnc u v huv hnotb huv_mem
          rcases hs with ⟨hM1_ge, hM1_lt, hM2_ge, hM2_lt, hsum, hnc1, hnc2, hcard⟩
          have h1 := (ih _ hM1_lt hM1_ge _ hnc1).1
          have h2 := (ih _ hM2_lt hM2_ge _ hnc2).1
          omega
        refine ⟨hle, ?_⟩
        intro heq a b hab hab_mem
        by_cases hab_b : a.val = 0 ∧ b.val = M - 1
        · rcases hex with ⟨u, v, huv, hnotb, huv_mem⟩
          have hs := split_noncrossing hM4 E hnc u v huv hnotb huv_mem
          rcases hs with ⟨hM1_ge, hM1_lt, hM2_ge, hM2_lt, hsum, hnc1, hnc2, hcard⟩
          have h1 := (ih _ hM1_lt hM1_ge _ hnc1).1
          have h2 := ih _ hM2_lt hM2_ge _ hnc2
          have hE2_eq : (Finset.univ.filter (fun d : Diagonal (M - (v.val - u.val) + 1) =>
              mapDiag (splitF2 u v huv).toEmbedding d ∈ E)).card =
              2 * (M - (v.val - u.val) + 1) - 3 := by omega
          let a' : Fin (M - (v.val - u.val) + 1) := ⟨0, by omega⟩
          let b' : Fin (M - (v.val - u.val) + 1) := ⟨M - (v.val - u.val), by omega⟩
          have ha' : splitF2 u v huv a' = a := Fin.ext (by
            rw [splitF2_val]; dsimp [a']; rw [if_pos (Nat.zero_le _)]; exact hab_b.1.symm)
          have hb' : splitF2 u v huv b' = b := Fin.ext (by
            rw [splitF2_val]; dsimp [b']; rw [if_neg (by have := v.isLt; omega)]; have := v.isLt; omega)
          have hab'_lt : a'.val + 1 < b'.val := by dsimp [a', b']; omega
          have hab'_mem : mkD a' b' (by intro h; rw [h] at hab'_lt; omega) ∈
              Finset.univ.filter (fun d : Diagonal (M - (v.val - u.val) + 1) =>
                mapDiag (splitF2 u v huv).toEmbedding d ∈ E) := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hmap : mapDiag (splitF2 u v huv).toEmbedding (mkD a' b' (by intro h; rw [h] at hab'_lt; omega)) =
                mkD a b (by intro h; rw [h] at hab; omega) := by
              apply Subtype.ext; change s(splitF2 u v huv a', splitF2 u v huv b') = s(a, b); rw [ha', hb']
            rw [hmap]; exact hab_mem
          obtain ⟨c', hac', hc'b, hac'_mem, hc'b_mem⟩ := h2.2 hE2_eq a' b' hab'_lt hab'_mem
          have hac_out : a < splitF2 u v huv c' := by
            have h := (splitF2 u v huv).lt_iff_lt.mpr hac'; rwa [ha'] at h
          have hcb_out : splitF2 u v huv c' < b := by
            have h := (splitF2 u v huv).lt_iff_lt.mpr hc'b; rwa [hb'] at h
          refine ⟨splitF2 u v huv c', hac_out, hcb_out, ?_, ?_⟩
          · have hm := (Finset.mem_filter.mp hac'_mem).2
            have hmap : mapDiag (splitF2 u v huv).toEmbedding (mkD a' c' hac'.ne) =
                mkD a (splitF2 u v huv c') hac_out.ne := by
              apply Subtype.ext; change s(splitF2 u v huv a', splitF2 u v huv c') = s(a, splitF2 u v huv c'); rw [ha']
            rw [← hmap]; exact hm
          · have hm := (Finset.mem_filter.mp hc'b_mem).2
            have hmap : mapDiag (splitF2 u v huv).toEmbedding (mkD c' b' hc'b.ne) =
                mkD (splitF2 u v huv c') b hcb_out.ne := by
              apply Subtype.ext; change s(splitF2 u v huv c', splitF2 u v huv b') = s(splitF2 u v huv c', b); rw [hb']
            rw [← hmap]; exact hm
        · have hs := split_noncrossing hM4 E hnc a b hab hab_b hab_mem
          rcases hs with ⟨hM1_ge, hM1_lt, hM2_ge, hM2_lt, hsum, hnc1, hnc2, hcard⟩
          have h1 := ih _ hM1_lt hM1_ge _ hnc1
          have h2 := (ih _ hM2_lt hM2_ge _ hnc2).1
          have hE1_eq : (Finset.univ.filter (fun d : Diagonal (b.val - a.val + 1) =>
              mapDiag (splitF1 a b hab).toEmbedding d ∈ E)).card =
              2 * (b.val - a.val + 1) - 3 := by omega
          let a' : Fin (b.val - a.val + 1) := ⟨0, by omega⟩
          let b' : Fin (b.val - a.val + 1) := ⟨b.val - a.val, by omega⟩
          have ha' : splitF1 a b hab a' = a := Fin.ext (by rw [splitF1_val]; dsimp [a'])
          have hb' : splitF1 a b hab b' = b := Fin.ext (by rw [splitF1_val]; dsimp [b']; omega)
          have hab'_lt : a'.val + 1 < b'.val := by dsimp [a', b']; omega
          have hab'_mem : mkD a' b' (by intro h; rw [h] at hab'_lt; omega) ∈
              Finset.univ.filter (fun d : Diagonal (b.val - a.val + 1) =>
                mapDiag (splitF1 a b hab).toEmbedding d ∈ E) := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hmap : mapDiag (splitF1 a b hab).toEmbedding (mkD a' b' (by intro h; rw [h] at hab'_lt; omega)) =
                mkD a b (by intro h; rw [h] at hab; omega) := by
              apply Subtype.ext; change s(splitF1 a b hab a', splitF1 a b hab b') = s(a, b); rw [ha', hb']
            rw [hmap]; exact hab_mem
          obtain ⟨c', hac', hc'b, hac'_mem, hc'b_mem⟩ := h1.2 hE1_eq a' b' hab'_lt hab'_mem
          have hac_out : a < splitF1 a b hab c' := by
            have h := (splitF1 a b hab).lt_iff_lt.mpr hac'; rwa [ha'] at h
          have hcb_out : splitF1 a b hab c' < b := by
            have h := (splitF1 a b hab).lt_iff_lt.mpr hc'b; rwa [hb'] at h
          refine ⟨splitF1 a b hab c', hac_out, hcb_out, ?_, ?_⟩
          · have hm := (Finset.mem_filter.mp hac'_mem).2
            have hmap : mapDiag (splitF1 a b hab).toEmbedding (mkD a' c' hac'.ne) =
                mkD a (splitF1 a b hab c') hac_out.ne := by
              apply Subtype.ext; change s(splitF1 a b hab a', splitF1 a b hab c') = s(a, splitF1 a b hab c'); rw [ha']
            rw [← hmap]; exact hm
          · have hm := (Finset.mem_filter.mp hc'b_mem).2
            have hmap : mapDiag (splitF1 a b hab).toEmbedding (mkD c' b' hc'b.ne) =
                mkD (splitF1 a b hab c') b hcb_out.ne := by
              apply Subtype.ext; change s(splitF1 a b hab c', splitF1 a b hab b') = s(splitF1 a b hab c', b); rw [hb']
            rw [← hmap]; exact hm
      · have hleM : E.card ≤ M := by
          apply card_boundary_diagonals M hM E
          intro a b hab hmem
          by_contra hnot
          push_neg at hnot
          apply hex
          have hab2 : a.val + 1 < b.val := by simp only [Fin.lt_iff_val_lt_val] at hab; omega
          exact ⟨a, b, hab2, fun ⟨h1, h2⟩ => hnot.2 h1 h2, hmem⟩
        refine ⟨by omega, fun heq => by omega⟩

-- Part 2: Cyclic rotation on symbolic Fin (2 * H)

private def rotFin (H : ℕ) (hH : 1 ≤ H) (r : ℕ) : Fin (2 * H) ≃ Fin (2 * H) where
  toFun x := ⟨(x.val + r) % (2 * H), Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(x.val + (2 * H - r % (2 * H))) % (2 * H), Nat.mod_lt _ (by omega)⟩
  left_inv x := by
    apply Fin.ext
    change ((x.val + r) % (2 * H) + (2 * H - r % (2 * H))) % (2 * H) = x.val
    have hx := x.isLt
    have hr := Nat.mod_lt r (show 0 < 2 * H by omega)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : x.val + r + (2 * H - r % (2 * H)) = x.val + (r / (2 * H) + 1) * (2 * H) := by
      have hdm := Nat.div_add_mod r (2 * H)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (r / (2 * H)) (2 * H)]
      omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  right_inv x := by
    apply Fin.ext
    change ((x.val + (2 * H - r % (2 * H))) % (2 * H) + r) % (2 * H) = x.val
    have hx := x.isLt
    have hr := Nat.mod_lt r (show 0 < 2 * H by omega)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : x.val + (2 * H - r % (2 * H)) + r = x.val + (r / (2 * H) + 1) * (2 * H) := by
      have hdm := Nat.div_add_mod r (2 * H)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (r / (2 * H)) (2 * H)]
      omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

private lemma rotFin_zero (H : ℕ) (hH : 1 ≤ H) (x : Fin (2 * H)) : rotFin H hH 0 x = x := by
  apply Fin.ext; change (x.val + 0) % (2 * H) = x.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private lemma rotFin_succ (H : ℕ) (hH : 1 ≤ H) (r : ℕ) (x : Fin (2 * H)) :
    rotFin H hH (r + 1) x = rotFin H hH 1 (rotFin H hH r x) := by
  apply Fin.ext
  change (x.val + (r + 1)) % (2 * H) = ((x.val + r) % (2 * H) + 1) % (2 * H)
  rw [← Nat.add_assoc, Nat.add_mod (x.val + r) 1, Nat.add_mod ((x.val + r) % (2 * H)) 1, Nat.mod_mod]

private lemma rotFin_one_val (H : ℕ) (hH : 1 ≤ H) (x : Fin (2 * H)) :
    (rotFin H hH 1 x).val = if x.val = 2 * H - 1 then 0 else x.val + 1 := by
  change (x.val + 1) % (2 * H) = _
  have hx := x.isLt
  split_ifs with h
  · have : x.val + 1 = 2 * H := by omega
    rw [this, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma sbtw_rotFin_one (H : ℕ) (hH : 1 ≤ H) (x y z : Fin (2 * H)) :
    sbtw (rotFin H hH 1 x) (rotFin H hH 1 y) (rotFin H hH 1 z) ↔ sbtw x y z := by
  simp only [Fin.sbtw_iff, Fin.lt_iff_val_lt_val]
  rw [rotFin_one_val H hH x, rotFin_one_val H hH y, rotFin_one_val H hH z]
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
  by_cases hx1 : x.val = 2 * H - 1 <;> by_cases hy1 : y.val = 2 * H - 1 <;> by_cases hz1 : z.val = 2 * H - 1
  · rw [if_pos hx1, if_pos hy1, if_pos hz1]; constructor <;> rintro (h | h | h) <;> omega
  · rw [if_pos hx1, if_pos hy1, if_neg hz1]; constructor <;> rintro (h | h | h) <;> omega
  · rw [if_pos hx1, if_neg hy1, if_pos hz1]; constructor <;> rintro (h | h | h) <;> omega
  · rw [if_pos hx1, if_neg hy1, if_neg hz1]
    constructor <;> rintro (h | h | h)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · omega
    · omega
    · omega
    · exact Or.inl ⟨by omega, by omega⟩
    · omega
  · rw [if_neg hx1, if_pos hy1, if_pos hz1]; constructor <;> rintro (h | h | h) <;> omega
  · rw [if_neg hx1, if_pos hy1, if_neg hz1]
    constructor <;> rintro (h | h | h)
    · omega
    · omega
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · omega
    · omega
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · rw [if_neg hx1, if_neg hy1, if_pos hz1]
    constructor <;> rintro (h | h | h)
    · omega
    · exact Or.inl ⟨by omega, by omega⟩
    · omega
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · omega
    · omega
  · rw [if_neg hx1, if_neg hy1, if_neg hz1]
    constructor <;> rintro (h | h | h)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

private lemma sbtw_rotFin (H : ℕ) (hH : 1 ≤ H) (r : ℕ) (x y z : Fin (2 * H)) :
    sbtw (rotFin H hH r x) (rotFin H hH r y) (rotFin H hH r z) ↔ sbtw x y z := by
  induction r with
  | zero => rw [rotFin_zero H hH x, rotFin_zero H hH y, rotFin_zero H hH z]
  | succ r ih => rw [rotFin_succ H hH r x, rotFin_succ H hH r y, rotFin_succ H hH r z, sbtw_rotFin_one, ih]

private lemma rotFin_arc (H : ℕ) (hH : 1 ≤ H) (r : ℕ) (u v : Fin (2 * H)) :
    ((rotFin H hH r v).val : ℤ) - (rotFin H hH r u).val +
      (if rotFin H hH r u < rotFin H hH r v then 0 else (2 * H : ℤ)) =
    (v.val : ℤ) - u.val + (if u < v then 0 else (2 * H : ℤ)) := by
  induction r with
  | zero => rw [rotFin_zero H hH u, rotFin_zero H hH v]
  | succ r ih =>
    rw [rotFin_succ H hH r v, rotFin_succ H hH r u, ← ih]
    generalize rotFin H hH r u = u'
    generalize rotFin H hH r v = v'
    simp only [Fin.lt_iff_val_lt_val, rotFin_one_val]
    have hu := u'.isLt; have hv := v'.isLt
    by_cases hu1 : u'.val = 2 * H - 1 <;> by_cases hv1 : v'.val = 2 * H - 1
    · rw [if_pos hu1, if_pos hv1]; split_ifs <;> omega
    · rw [if_pos hu1, if_neg hv1]; split_ifs <;> omega
    · rw [if_neg hu1, if_pos hv1]; split_ifs <;> omega
    · rw [if_neg hu1, if_neg hv1]; split_ifs <;> omega

private lemma rotFin_diff_mod (H : ℕ) (hH : 1 ≤ H) (r : ℕ) (u v : Fin (2 * H)) :
    ((rotFin H hH r v).val + 2 * H - (rotFin H hH r u).val) % (2 * H) =
    (v.val + 2 * H - u.val) % (2 * H) := by
  induction r with
  | zero => rw [rotFin_zero H hH u, rotFin_zero H hH v]
  | succ r ih =>
    rw [rotFin_succ H hH r v, rotFin_succ H hH r u, ← ih]
    generalize rotFin H hH r u = u'
    generalize rotFin H hH r v = v'
    rw [rotFin_one_val H hH u', rotFin_one_val H hH v']
    have hu := u'.isLt; have hv := v'.isLt
    by_cases hu1 : u'.val = 2 * H - 1 <;> by_cases hv1 : v'.val = 2 * H - 1
    · rw [if_pos hu1, if_pos hv1]
      have h1 : 0 + 2 * H - 0 = 2 * H := by omega
      have h2 : u'.val + 2 * H - u'.val = 2 * H := by omega
      rw [h1, hu1, hv1]; simp
    · rw [if_pos hu1, if_neg hv1]
      have h1 : v'.val + 1 + 2 * H - 0 = (v'.val + 1) + 1 * (2 * H) := by omega
      have h2 : v'.val + 2 * H - u'.val = v'.val + 1 := by omega
      rw [h1, h2, Nat.add_mul_mod_self_right]
    · rw [if_neg hu1, if_pos hv1]
      have h1 : 0 + 2 * H - (u'.val + 1) = 2 * H - 1 - u'.val := by omega
      have h2 : v'.val + 2 * H - u'.val = (2 * H - 1 - u'.val) + 1 * (2 * H) := by omega
      rw [h1, h2, Nat.add_mul_mod_self_right]
    · rw [if_neg hu1, if_neg hv1]
      have h1 : v'.val + 1 + 2 * H - (u'.val + 1) = v'.val + 2 * H - u'.val := by omega
      rw [h1]

private lemma rotFin_odd (H : ℕ) (hH : 1 ≤ H) (r : ℕ) (u v : Fin (2 * H)) :
    Odd ((rotFin H hH r u).val + (rotFin H hH r v).val) ↔ Odd (u.val + v.val) := by
  change Odd ((u.val + r) % (2 * H) + (v.val + r) % (2 * H)) ↔ Odd (u.val + v.val)
  have hmod : ∀ n : ℕ, (n % (2 * H)) % 2 = n % 2 := fun n => Nat.mod_mod_of_dvd n ⟨H, rfl⟩
  simp only [Nat.odd_iff]
  rw [Nat.add_mod ((u.val + r) % (2 * H)), hmod, hmod]
  constructor <;> intro h <;> omega

private lemma rotDiag_intersect (H : ℕ) (hH : 1 ≤ H) (r : ℕ) (d₁ d₂ : Diagonal (2 * H)) :
    (mapDiag (rotFin H hH r).toEmbedding d₁).Intersect (mapDiag (rotFin H hH r).toEmbedding d₂) ↔
      d₁.Intersect d₂ := by
  rcases d₁ with ⟨e₁, he₁⟩
  rcases d₂ with ⟨e₂, he₂⟩
  refine Sym2.ind (fun a b => Sym2.ind (fun c d => ?_) e₂) e₁ he₁ he₂
  intro _ _
  change (SBtw₄ (rotFin H hH r a) (rotFin H hH r c) (rotFin H hH r b) (rotFin H hH r d) ∨
          SBtw₄ (rotFin H hH r a) (rotFin H hH r d) (rotFin H hH r b) (rotFin H hH r c)) ↔
         (SBtw₄ a c b d ∨ SBtw₄ a d b c)
  simp only [SBtw₄, sbtw_rotFin]

private def rotDissection (H : ℕ) (hH : 1 ≤ H) (C : TriangleDissection (2 * H)) (r : ℕ) :
    TriangleDissection (2 * H) where
  diagonals := C.diagonals.trans (mapDiag (rotFin H hH r).toEmbedding)
  pairwise_not_intersect_diagonals i j hij := by
    change ¬ (mapDiag (rotFin H hH r).toEmbedding (C.diagonals i)).Intersect
             (mapDiag (rotFin H hH r).toEmbedding (C.diagonals j))
    rw [rotDiag_intersect]
    exact C.pairwise_not_intersect_diagonals hij

-- Special triangle sets for symbolic N = 2 * H

private def IsSpecialTri {H : ℕ} (C : TriangleDissection (2 * H))
    (t : Fin (2 * H) × Fin (2 * H) × Fin (2 * H)) : Prop :=
  let (a, b, c) := t
  ∃ (hab : a < b) (hbc : b < c),
    (∃ i, (C.diagonals i : Sym2 (Fin (2 * H))) = s(a, b)) ∧
    (∃ i, (C.diagonals i : Sym2 (Fin (2 * H))) = s(b, c)) ∧
    (∃ i, (C.diagonals i : Sym2 (Fin (2 * H))) = s(c, a)) ∧
    ( Diagonal.Good ⟨s(a, b), by simpa using hab.ne⟩ ∧
      Diagonal.Good ⟨s(b, c), by simpa using hbc.ne⟩ ∨
      Diagonal.Good ⟨s(b, c), by simpa using hbc.ne⟩ ∧
      Diagonal.Good ⟨s(c, a), by simpa using (hab.trans hbc).ne'⟩ ∨
      Diagonal.Good ⟨s(c, a), by simpa using (hab.trans hbc).ne'⟩ ∧
      Diagonal.Good ⟨s(a, b), by simpa using hab.ne⟩) ∧
    ((b.val - a.val : ℤ) = c.val - b.val ∨
     (c.val - b.val : ℤ) = (2 * H : ℕ) + a.val - c.val ∨
     ((2 * H : ℕ) + a.val - c.val : ℤ) = b.val - a.val)

private noncomputable def specialSet {H : ℕ} (C : TriangleDissection (2 * H)) :
    Finset (Fin (2 * H) × Fin (2 * H) × Fin (2 * H)) := by
  classical exact Finset.univ.filter (IsSpecialTri C)

private lemma mem_specialSet {H : ℕ} {C : TriangleDissection (2 * H)}
    {t : Fin (2 * H) × Fin (2 * H) × Fin (2 * H)} :
    t ∈ specialSet C ↔ IsSpecialTri C t := by
  classical simp [specialSet]

private lemma numOfIsoscelesTriangle_eq_card {H : ℕ} (C : TriangleDissection (2 * H)) :
    C.numOfIsoscelesTriangle = (specialSet C).card := by
  classical
  unfold TriangleDissection.numOfIsoscelesTriangle
  congr 1
  ext ⟨a, b, c⟩
  simp [specialSet, IsSpecialTri]

private noncomputable def intervalSpecial {H : ℕ} (C : TriangleDissection (2 * H))
    (a b : Fin (2 * H)) : Finset (Fin (2 * H) × Fin (2 * H) × Fin (2 * H)) := by
  classical exact (specialSet C).filter (fun t => a ≤ t.1 ∧ t.2.2 ≤ b)

private lemma mem_intervalSpecial {H : ℕ} {C : TriangleDissection (2 * H)}
    {a b : Fin (2 * H)} {t : Fin (2 * H) × Fin (2 * H) × Fin (2 * H)} :
    t ∈ intervalSpecial C a b ↔ IsSpecialTri C t ∧ a ≤ t.1 ∧ t.2.2 ≤ b := by
  classical simp [intervalSpecial, mem_specialSet]

private noncomputable def outerSpecial {H : ℕ} (hH : 1 ≤ H) (C : TriangleDissection (2 * H))
    (c : Fin (2 * H)) : Finset (Fin (2 * H) × Fin (2 * H) × Fin (2 * H)) := by
  classical exact (specialSet C).filter (fun t => c ≤ t.1 ∨ (t.1 = ⟨0, by omega⟩ ∧ c ≤ t.2.1))

private lemma mem_outerSpecial {H : ℕ} (hH : 1 ≤ H) {C : TriangleDissection (2 * H)}
    {c : Fin (2 * H)} {t : Fin (2 * H) × Fin (2 * H) × Fin (2 * H)} :
    t ∈ outerSpecial hH C c ↔ IsSpecialTri C t ∧ (c ≤ t.1 ∨ (t.1 = ⟨0, by omega⟩ ∧ c ≤ t.2.1)) := by
  classical simp [outerSpecial, mem_specialSet]

private def sortTri {N : ℕ} (u v w : Fin N) : Fin N × Fin N × Fin N :=
  if u < v ∧ v < w then (u, v, w)
  else if v < w ∧ w < u then (v, w, u)
  else (w, u, v)

private lemma hasEdge_rotDissection (H : ℕ) (hH : 1 ≤ H) (C : TriangleDissection (2 * H))
    (r : ℕ) (x y : Fin (2 * H)) :
    (∃ i, ((rotDissection H hH C r).diagonals i : Sym2 (Fin (2 * H))) =
      s(rotFin H hH r x, rotFin H hH r y)) ↔
    ∃ i, (C.diagonals i : Sym2 (Fin (2 * H))) = s(x, y) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change Sym2.map (rotFin H hH r) (C.diagonals i).1 = Sym2.map (rotFin H hH r) s(x, y) at hi
    exact Sym2.map.injective (rotFin H hH r).injective hi
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change Sym2.map (rotFin H hH r) (C.diagonals i).1 = s(rotFin H hH r x, rotFin H hH r y)
    rw [hi]; rfl

private lemma rot_isSpecialTri (H : ℕ) (hH : 1 ≤ H) (C : TriangleDissection (2 * H)) (r : ℕ)
    {a b c : Fin (2 * H)} (h : IsSpecialTri C (a, b, c)) :
    IsSpecialTri (rotDissection H hH C r)
      (sortTri (rotFin H hH r a) (rotFin H hH r b) (rotFin H hH r c)) := by
  rcases h with ⟨hab, hbc, he1, he2, he3, hgood, hiso⟩
  have hsbtw : sbtw (rotFin H hH r a) (rotFin H hH r b) (rotFin H hH r c) := by
    rw [sbtw_rotFin]
    simp only [Fin.sbtw_iff]
    exact Or.inl ⟨hab, hbc⟩
  have h1' := (hasEdge_rotDissection H hH C r a b).mpr he1
  have h2' := (hasEdge_rotDissection H hH C r b c).mpr he2
  have h3' := (hasEdge_rotDissection H hH C r c a).mpr he3
  have hg : (Odd ((rotFin H hH r a).val + (rotFin H hH r b).val) ∧
             Odd ((rotFin H hH r b).val + (rotFin H hH r c).val)) ∨
            (Odd ((rotFin H hH r b).val + (rotFin H hH r c).val) ∧
             Odd ((rotFin H hH r c).val + (rotFin H hH r a).val)) ∨
            (Odd ((rotFin H hH r c).val + (rotFin H hH r a).val) ∧
             Odd ((rotFin H hH r a).val + (rotFin H hH r b).val)) := by
    simp only [rotFin_odd]
    exact hgood
  have hda := rotFin_arc H hH r a b
  have hdb := rotFin_arc H hH r b c
  have hdc := rotFin_arc H hH r c a
  rw [if_pos hab] at hda
  rw [if_pos hbc] at hdb
  rw [if_neg (not_lt.mpr (le_of_lt (hab.trans hbc)))] at hdc
  set u := rotFin H hH r a
  set v := rotFin H hH r b
  set w := rotFin H hH r c
  simp only [Fin.sbtw_iff] at hsbtw
  unfold sortTri
  split_ifs with h1 h2
  · rcases h1 with ⟨huv, hvw⟩
    refine ⟨huv, hvw, h1', h2', h3', hg, ?_⟩
    rw [if_pos huv] at hda
    rw [if_pos hvw] at hdb
    rw [if_neg (not_lt.mpr (le_of_lt (huv.trans hvw)))] at hdc
    push_cast at hiso ⊢
    omega
  · rcases h2 with ⟨hvw, hwu⟩
    refine ⟨hvw, hwu, h2', h3', h1', ?_, ?_⟩
    · rcases hg with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [if_neg (not_lt.mpr (le_of_lt (hvw.trans hwu)))] at hda
      rw [if_pos hvw] at hdb
      rw [if_pos hwu] at hdc
      push_cast at hiso ⊢
      omega
  · have h3 : w < u ∧ u < v := by
      rcases hsbtw with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    rcases h3 with ⟨hwu, huv⟩
    refine ⟨hwu, huv, h3', h1', h2', ?_, ?_⟩
    · rcases hg with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · rw [if_pos huv] at hda
      rw [if_neg (not_lt.mpr (le_of_lt (hwu.trans huv)))] at hdb
      rw [if_pos hwu] at hdc
      push_cast at hiso ⊢
      omega

private lemma sortTri_rot_inj (H : ℕ) (hH : 1 ≤ H) (r : ℕ) :
    Set.InjOn
      (fun t : Fin (2 * H) × Fin (2 * H) × Fin (2 * H) =>
        sortTri (rotFin H hH r t.1) (rotFin H hH r t.2.1) (rotFin H hH r t.2.2))
      {t | t.1 < t.2.1 ∧ t.2.1 < t.2.2} := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨h1a, h1b⟩ ⟨a₂, b₂, c₂⟩ ⟨h2a, h2b⟩ heq
  dsimp only at heq
  have hset : ({rotFin H hH r a₁, rotFin H hH r b₁, rotFin H hH r c₁} : Finset (Fin (2 * H))) =
      {rotFin H hH r a₂, rotFin H hH r b₂, rotFin H hH r c₂} := by
    have hs : ∀ x y z : Fin (2 * H),
        ({(sortTri x y z).1, (sortTri x y z).2.1, (sortTri x y z).2.2} : Finset (Fin (2 * H))) =
        {x, y, z} := by
      intro x y z
      unfold sortTri
      split_ifs <;> ext p <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
    rw [← hs (rotFin H hH r a₁) (rotFin H hH r b₁) (rotFin H hH r c₁),
        ← hs (rotFin H hH r a₂) (rotFin H hH r b₂) (rotFin H hH r c₂), heq]
  have hset0 : ({a₁, b₁, c₁} : Finset (Fin (2 * H))) = {a₂, b₂, c₂} := by
    ext p
    have hm := congrArg (fun S : Finset (Fin (2 * H)) => rotFin H hH r p ∈ S) hset
    simp only [Finset.mem_insert, Finset.mem_singleton, (rotFin H hH r).injective.eq_iff, eq_iff_iff] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have ha : a₁ ∈ ({a₂, b₂, c₂} : Finset (Fin (2 * H))) := by rw [← hset0]; simp
  have hb : b₁ ∈ ({a₂, b₂, c₂} : Finset (Fin (2 * H))) := by rw [← hset0]; simp
  have hc : c₁ ∈ ({a₂, b₂, c₂} : Finset (Fin (2 * H))) := by rw [← hset0]; simp
  have ha' : a₂ ∈ ({a₁, b₁, c₁} : Finset (Fin (2 * H))) := by rw [hset0]; simp
  have hc' : c₂ ∈ ({a₁, b₁, c₁} : Finset (Fin (2 * H))) := by rw [hset0]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha hb hc ha' hc'
  simp only [Fin.lt_iff_val_lt_val] at h1a h1b h2a h2b
  have ha12 : a₁.val = a₂.val := by
    have hle1 : a₂.val ≤ a₁.val := by rcases ha with h | h | h <;> omega
    have hle2 : a₁.val ≤ a₂.val := by rcases ha' with h | h | h <;> omega
    omega
  have hc12 : c₁.val = c₂.val := by
    have hle1 : c₁.val ≤ c₂.val := by rcases hc with h | h | h <;> omega
    have hle2 : c₂.val ≤ c₁.val := by rcases hc' with h | h | h <;> omega
    omega
  have hb12 : b₁.val = b₂.val := by
    rcases hb with h | h | h <;> omega
  exact Prod.ext (Fin.ext ha12) (Prod.ext (Fin.ext hb12) (Fin.ext hc12))

private lemma rotDissection_num_eq (H : ℕ) (hH : 1 ≤ H) (C : TriangleDissection (2 * H)) (r : ℕ) :
    (rotDissection H hH C r).numOfIsoscelesTriangle = C.numOfIsoscelesTriangle := by
  have hle : ∀ (D : TriangleDissection (2 * H)) (s : ℕ),
      D.numOfIsoscelesTriangle ≤ (rotDissection H hH D s).numOfIsoscelesTriangle := by
    intro D s
    rw [numOfIsoscelesTriangle_eq_card, numOfIsoscelesTriangle_eq_card]
    let f : Fin (2 * H) × Fin (2 * H) × Fin (2 * H) → Fin (2 * H) × Fin (2 * H) × Fin (2 * H) :=
      fun t => sortTri (rotFin H hH s t.1) (rotFin H hH s t.2.1) (rotFin H hH s t.2.2)
    have hsub : (specialSet D).image f ⊆ specialSet (rotDissection H hH D s) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      exact mem_specialSet.mpr (rot_isSpecialTri H hH D s (mem_specialSet.mp ht))
    have hinj : Set.InjOn f (specialSet D) := by
      intro x hx y hy hxy
      apply sortTri_rot_inj H hH s
      · rcases mem_specialSet.mp hx with ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rcases mem_specialSet.mp hy with ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · exact hxy
    calc (specialSet D).card
        = ((specialSet D).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (specialSet (rotDissection H hH D s)).card := Finset.card_le_card hsub
  have h1 := hle C r
  have h2 := hle (rotDissection H hH C r) (2 * H - r % (2 * H))
  have hback : rotDissection H hH (rotDissection H hH C r) (2 * H - r % (2 * H)) = C := by
    cases C with | mk diags hpw =>
    simp only [rotDissection, TriangleDissection.mk.injEq]
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    change Sym2.map (rotFin H hH (2 * H - r % (2 * H))) (Sym2.map (rotFin H hH r) (diags i).1) = (diags i).1
    rw [Sym2.map_map]
    have hid : ((rotFin H hH (2 * H - r % (2 * H)) : Fin (2 * H) → Fin (2 * H)) ∘
                (rotFin H hH r : Fin (2 * H) → Fin (2 * H))) = id := by
      funext x
      exact (rotFin H hH r).left_inv x
    rw [hid, Sym2.map_id]; rfl
  rw [hback] at h2
  omega

-- Part 3: Upper bound on linear intervals [a, b] with b - a ≤ H

private lemma dissection_edge_noncross {H : ℕ} (C : TriangleDissection (2 * H))
    {a b c d : Fin (2 * H)} (hab : a < b) (hcd : c < d)
    (h1 : ∃ i, (C.diagonals i : Sym2 (Fin (2 * H))) = s(a, b))
    (h2 : ∃ j, (C.diagonals j : Sym2 (Fin (2 * H))) = s(c, d)) :
    ¬ ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)) := by
  rcases h1 with ⟨i, hi⟩
  rcases h2 with ⟨j, hj⟩
  by_cases hij : i = j
  · subst hij
    rw [hi] at hj
    simp only [Sym2.eq_iff, Fin.ext_iff, Fin.lt_iff_val_lt_val] at hj hab hcd ⊢
    omega
  · have hni : ¬ (C.diagonals i).Intersect (C.diagonals j) := C.pairwise_not_intersect_diagonals hij
    have hdi : C.diagonals i = mkD a b hab.ne := Subtype.ext hi
    have hdj : C.diagonals j = mkD c d hcd.ne := Subtype.ext hj
    rw [hdi, hdj, intersect_mkD_iff hab hcd] at hni
    exact hni

private lemma dissection_exists_apex {H : ℕ} (hH : 2 ≤ H) (C : TriangleDissection (2 * H))
    {a b : Fin (2 * H)} (hab : a.val + 1 < b.val)
    (he : ∃ i, (C.diagonals i : Sym2 (Fin (2 * H))) = s(a, b)) :
    ∃ c : Fin (2 * H), a < c ∧ c < b ∧
      (∃ i, (C.diagonals i : Sym2 (Fin (2 * H))) = s(a, c)) ∧
      (∃ i, (C.diagonals i : Sym2 (Fin (2 * H))) = s(c, b)) := by
  let E : Finset (Diagonal (2 * H)) := Finset.univ.image C.diagonals
  have hnc : ∀ d₁ ∈ E, ∀ d₂ ∈ E, ¬ d₁.Intersect d₂ := by
    intro d₁ h1 d₂ h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
    by_cases hij : i = j
    · subst hij; exact not_intersect_self _
    · exact C.pairwise_not_intersect_diagonals hij
  have hcard : E.card = 2 * (2 * H) - 3 := by
    rw [Finset.card_image_of_injective _ C.diagonals.injective]
    simp
  have hmem : mkD a b (by intro h; rw [h] at hab; omega) ∈ E := by
    rcases he with ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Subtype.ext hi⟩
  obtain ⟨c, hac, hcb, h1, h2⟩ := (noncrossing_main (2 * H) (by omega) E hnc).2 hcard a b hab hmem
  rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
  rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
  exact ⟨c, hac, hcb, ⟨i, congrArg Subtype.val hi⟩, ⟨j, congrArg Subtype.val hj⟩⟩

private lemma tri_in_split_nat {a b c x y z : ℕ}
    (hax : a ≤ x) (hxy : x < y) (hyz : y < z) (hzb : z ≤ b)
    (hn2 : ¬ ((x < c ∧ c < y ∧ y < b) ∨ (c < x ∧ x < b ∧ b < y)))
    (hn3 : ¬ ((y < a ∧ a < z ∧ z < c) ∨ (a < y ∧ y < c ∧ c < z)))
    (hn5 : ¬ ((x < a ∧ a < z ∧ z < c) ∨ (a < x ∧ x < c ∧ c < z)))
    (hn6 : ¬ ((x < c ∧ c < z ∧ z < b) ∨ (c < x ∧ x < b ∧ b < z))) :
    z ≤ c ∨ c ≤ x ∨ (x = a ∧ y = c ∧ z = b) := by
  by_cases hzc : z ≤ c
  · exact Or.inl hzc
  · by_cases hcx : c ≤ x
    · exact Or.inr (Or.inl hcx)
    · right; right
      have hcz : c < z := by omega
      have hxc : x < c := by omega
      rcases lt_trichotomy y c with hyc | rfl | hcy
      · exfalso
        exact hn3 (Or.inr ⟨by omega, hyc, hcz⟩)
      · have hxa : x = a := by
          by_contra h
          exact hn5 (Or.inr ⟨by omega, hxc, hcz⟩)
        have hzb' : z = b := by
          by_contra h
          exact hn6 (Or.inl ⟨hxc, hcz, by omega⟩)
        exact ⟨hxa, rfl, hzb'⟩
      · exfalso
        exact hn2 (Or.inl ⟨hxc, hcy, by omega⟩)

private lemma tri_in_central_nat {L c x y z : ℕ}
    (h0L : 0 < L) (hxy : x < y)
    (h1b : ¬ ((y < 0 ∧ 0 < z ∧ z < L) ∨ (0 < y ∧ y < L ∧ L < z)))
    (h1c : ¬ ((x < 0 ∧ 0 < z ∧ z < L) ∨ (0 < x ∧ x < L ∧ L < z)))
    (h2a : ¬ ((x < L ∧ L < y ∧ y < c) ∨ (L < x ∧ x < c ∧ c < y)))
    (h2c : ¬ ((x < L ∧ L < z ∧ z < c) ∨ (L < x ∧ x < c ∧ c < z)))
    (h3b : ¬ ((y < 0 ∧ 0 < z ∧ z < c) ∨ (0 < y ∧ y < c ∧ c < z)))
    (h3c : ¬ ((x < 0 ∧ 0 < z ∧ z < c) ∨ (0 < x ∧ x < c ∧ c < z))) :
    z ≤ L ∨ (L ≤ x ∧ z ≤ c) ∨ (c ≤ x ∨ (x = 0 ∧ c ≤ y)) ∨ (x = 0 ∧ y = L ∧ z = c) := by
  by_cases hzL : z ≤ L
  · exact Or.inl hzL
  · have hLz : L < z := by omega
    by_cases hLx : L ≤ x
    · by_cases hzc : z ≤ c
      · exact Or.inr (Or.inl ⟨hLx, hzc⟩)
      · have hcz : c < z := by omega
        by_cases hcx : c ≤ x
        · exact Or.inr (Or.inr (Or.inl (Or.inl hcx)))
        · exfalso
          have hxc : x < c := by omega
          by_cases hLx' : L < x
          · exact h2c (Or.inr ⟨hLx', hxc, hcz⟩)
          · exact h3c (Or.inr ⟨by omega, hxc, hcz⟩)
    · have hxL : x < L := by omega
      have hx0 : x = 0 := by
        by_contra h
        exact h1c (Or.inr ⟨by omega, hxL, hLz⟩)
      by_cases hcy : c ≤ y
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hx0, hcy⟩)))
      · have hyc : y < c := by omega
        rcases lt_trichotomy y L with hyL | hyL | hLy
        · exfalso
          exact h1b (Or.inr ⟨by omega, hyL, hLz⟩)
        · have hzc : z = c := by
            rcases lt_trichotomy z c with hzc | hzc | hcz
            · exact absurd (Or.inl ⟨hxL, hLz, hzc⟩) h2c
            · exact hzc
            · exact absurd (Or.inr ⟨by omega, hyc, hcz⟩) h3b
          exact Or.inr (Or.inr (Or.inr ⟨hx0, hyL, hzc⟩))
        · exfalso
          exact h2a (Or.inl ⟨hxL, hLy, hyc⟩)

private lemma intervalSpecial_le {H : ℕ} (hH : 2 ≤ H) (C : TriangleDissection (2 * H)) :
    ∀ len : ℕ, len ≤ H → ∀ a b : Fin (2 * H), b.val - a.val = len → a < b →
      (∃ i, (C.diagonals i : Sym2 (Fin (2 * H))) = s(a, b)) →
      (intervalSpecial C a b).card ≤ len / 2 := by
  classical
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro hlen a b hdiff hab hab_e
    by_cases hlen1 : len ≤ 1
    · have hempty : intervalSpecial C a b = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨x, y, z⟩ ht
        rcases mem_intervalSpecial.mp ht with ⟨⟨hxy, hyz, _⟩, hax, hzb⟩
        simp only [Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val] at hxy hyz hax hzb
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hab2 : a.val + 1 < b.val := by
        simp only [Fin.lt_iff_val_lt_val] at hab; omega
      obtain ⟨c, hac, hcb, hac_e, hcb_e⟩ := dissection_exists_apex hH C hab2 hab_e
      let single : Finset (Fin (2 * H) × Fin (2 * H) × Fin (2 * H)) :=
        if IsSpecialTri C (a, c, b) then {(a, c, b)} else ∅
      have hsub : intervalSpecial C a b ⊆ (intervalSpecial C a c ∪ intervalSpecial C c b) ∪ single := by
        rintro ⟨x, y, z⟩ ht
        rcases mem_intervalSpecial.mp ht with ⟨hsp, hax, hzb⟩
        rcases hsp with ⟨hxy, hyz, hxy_e, hyz_e, hzx_e, hgood, hiso⟩
        have hxz_e : ∃ i, (C.diagonals i : Sym2 (Fin (2 * H))) = s(x, z) := by
          rcases hzx_e with ⟨i, hi⟩; exact ⟨i, by rw [hi, Sym2.eq_swap]⟩
        have hxz : x < z := hxy.trans hyz
        have hn2 := dissection_edge_noncross C hxy hcb hxy_e hcb_e
        have hn3 := dissection_edge_noncross C hyz hac hyz_e hac_e
        have hn5 := dissection_edge_noncross C hxz hac hxz_e hac_e
        have hn6 := dissection_edge_noncross C hxz hcb hxz_e hcb_e
        have hcases := tri_in_split_nat
          (Fin.le_iff_val_le_val.mp hax) (Fin.lt_iff_val_lt_val.mp hxy)
          (Fin.lt_iff_val_lt_val.mp hyz) (Fin.le_iff_val_le_val.mp hzb)
          (by simpa only [Fin.lt_iff_val_lt_val] using hn2)
          (by simpa only [Fin.lt_iff_val_lt_val] using hn3)
          (by simpa only [Fin.lt_iff_val_lt_val] using hn5)
          (by simpa only [Fin.lt_iff_val_lt_val] using hn6)
        rcases hcases with hzc | hcx | ⟨hxa, hyc, hzb'⟩
        · apply Finset.mem_union_left; apply Finset.mem_union_left
          exact mem_intervalSpecial.mpr ⟨⟨hxy, hyz, hxy_e, hyz_e, hzx_e, hgood, hiso⟩,
            hax, Fin.le_iff_val_le_val.mpr hzc⟩
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          exact mem_intervalSpecial.mpr ⟨⟨hxy, hyz, hxy_e, hyz_e, hzx_e, hgood, hiso⟩,
            Fin.le_iff_val_le_val.mpr hcx, hzb⟩
        · have hx' : x = a := Fin.ext hxa
          have hy' : y = c := Fin.ext hyc
          have hz' : z = b := Fin.ext hzb'
          subst hx'; subst hy'; subst hz'
          apply Finset.mem_union_right
          dsimp [single]
          rw [if_pos ⟨hxy, hyz, hxy_e, hyz_e, hzx_e, hgood, hiso⟩]
          exact Finset.mem_singleton_self _
      have hcard_le : (intervalSpecial C a b).card ≤
          (intervalSpecial C a c).card + (intervalSpecial C c b).card +
          (if IsSpecialTri C (a, c, b) then 1 else 0) := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (intervalSpecial C a c ∪ intervalSpecial C c b) single
        have h3 := Finset.card_union_le (intervalSpecial C a c) (intervalSpecial C c b)
        have h4 : single.card = if IsSpecialTri C (a, c, b) then 1 else 0 := by
          dsimp [single]; split_ifs <;> simp
        omega
      have hc1 : (intervalSpecial C a c).card ≤ (c.val - a.val) / 2 :=
        ih (c.val - a.val) (by simp only [Fin.lt_iff_val_lt_val] at hac hcb; omega)
          (by simp only [Fin.lt_iff_val_lt_val] at hac hcb; omega) a c rfl hac hac_e
      have hc2 : (intervalSpecial C c b).card ≤ (b.val - c.val) / 2 :=
        ih (b.val - c.val) (by simp only [Fin.lt_iff_val_lt_val] at hac hcb; omega)
          (by simp only [Fin.lt_iff_val_lt_val] at hac hcb; omega) c b rfl hcb hcb_e
      split_ifs at hcard_le with hsp
      · rcases hsp with ⟨_, _, _, _, _, hgood, hiso⟩
        push_cast at hiso
        have h1 : (c.val - a.val) < H := by simp only [Fin.lt_iff_val_lt_val] at hac hcb; omega
        have h2 : (b.val - c.val) < H := by simp only [Fin.lt_iff_val_lt_val] at hac hcb; omega
        have heq_len : c.val - a.val = b.val - c.val := by
          simp only [Fin.lt_iff_val_lt_val] at hac hcb; omega
        have hodd_ac : Odd (a.val + c.val) ↔ (c.val - a.val) % 2 = 1 := by
          rw [Nat.odd_iff]; simp only [Fin.lt_iff_val_lt_val] at hac; omega
        have hodd_cb : Odd (c.val + b.val) ↔ (b.val - c.val) % 2 = 1 := by
          rw [Nat.odd_iff]; simp only [Fin.lt_iff_val_lt_val] at hcb; omega
        have hodd_ba : Odd (b.val + a.val) ↔ (2 * H + a.val - b.val) % 2 = 1 := by
          rw [Nat.odd_iff]; simp only [Fin.lt_iff_val_lt_val] at hab; omega
        have hg' : ((c.val - a.val) % 2 = 1 ∧ (b.val - c.val) % 2 = 1) ∨
                   ((b.val - c.val) % 2 = 1 ∧ (2 * H + a.val - b.val) % 2 = 1) ∨
                   ((2 * H + a.val - b.val) % 2 = 1 ∧ (c.val - a.val) % 2 = 1) := by
          simp only [← hodd_ac, ← hodd_cb, ← hodd_ba]
          exact hgood
        simp only [Fin.lt_iff_val_lt_val] at hac hcb
        omega
      · simp only [Fin.lt_iff_val_lt_val] at hac hcb
        omega

-- Part 4: Global upper bound ≤ H for any H ≥ 2

private def minorArc {H : ℕ} (d : Diagonal (2 * H)) : ℕ :=
  Sym2.lift {
    val a b := min ((b.val + 2 * H - a.val) % (2 * H)) ((a.val + 2 * H - b.val) % (2 * H))
    property a b := by simp [min_comm]
  } d.1

private lemma minorArc_mkD {H : ℕ} {a b : Fin (2 * H)} (hab : a < b) :
    minorArc (mkD a b hab.ne) = min (b.val - a.val) (2 * H - (b.val - a.val)) := by
  change min ((b.val + 2 * H - a.val) % (2 * H)) ((a.val + 2 * H - b.val) % (2 * H)) = _
  have ha := a.isLt; have hb := b.isLt
  simp only [Fin.lt_iff_val_lt_val] at hab
  have h1 : (b.val + 2 * H - a.val) % (2 * H) = b.val - a.val := by
    have heq : b.val + 2 * H - a.val = (b.val - a.val) + 1 * (2 * H) := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (a.val + 2 * H - b.val) % (2 * H) = 2 * H - (b.val - a.val) := by
    have heq : a.val + 2 * H - b.val = 2 * H - (b.val - a.val) := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]

private lemma minorArc_rot (H : ℕ) (hH : 1 ≤ H) (r : ℕ) (d : Diagonal (2 * H)) :
    minorArc (mapDiag (rotFin H hH r).toEmbedding d) = minorArc d := by
  rcases d with ⟨e, he⟩
  refine Sym2.ind (fun a b => ?_) e he
  intro _
  change min (((rotFin H hH r b).val + 2 * H - (rotFin H hH r a).val) % (2 * H))
             (((rotFin H hH r a).val + 2 * H - (rotFin H hH r b).val) % (2 * H)) =
         min ((b.val + 2 * H - a.val) % (2 * H)) ((a.val + 2 * H - b.val) % (2 * H))
  rw [rotFin_diff_mod H hH r a b, rotFin_diff_mod H hH r b a]

private lemma outerSpecial_card_le {H : ℕ} (hH : 2 ≤ H) (C : TriangleDissection (2 * H))
    (c : Fin (2 * H)) (_hc : 0 < c.val) (hlen : 2 * H - c.val ≤ H)
    (he : ∃ i, (C.diagonals i : Sym2 (Fin (2 * H))) = s(⟨0, by omega⟩, c)) :
    (outerSpecial (by omega) C c).card ≤ (2 * H - c.val) / 2 := by
  have hH1 : 1 ≤ H := by omega
  let r := 2 * H - c.val
  let C' := rotDissection H hH1 C r
  let f : Fin (2 * H) × Fin (2 * H) × Fin (2 * H) → Fin (2 * H) × Fin (2 * H) × Fin (2 * H) :=
    fun t => sortTri (rotFin H hH1 r t.1) (rotFin H hH1 r t.2.1) (rotFin H hH1 r t.2.2)
  have hsub : (outerSpecial hH1 C c).image f ⊆ intervalSpecial C' ⟨0, by omega⟩ ⟨r, by omega⟩ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨x, y', z⟩, ht, rfl⟩
    rcases (mem_outerSpecial hH1).mp ht with ⟨hsp, hloc⟩
    have hsp' := rot_isSpecialTri H hH1 C r hsp
    rcases hsp with ⟨hxy, hyz, _⟩
    refine mem_intervalSpecial.mpr ⟨hsp', Fin.le_iff_val_le_val.mpr (Nat.zero_le _), ?_⟩
    have hle_r : ∀ p : Fin (2 * H), (c ≤ p ∨ p = ⟨0, by omega⟩) → (rotFin H hH1 r p).val ≤ r := by
      intro p hp
      change (p.val + r) % (2 * H) ≤ r
      have hp' := p.isLt; have hc' := c.isLt
      rcases hp with hcp | rfl
      · simp only [Fin.le_iff_val_le_val] at hcp
        have heq : p.val + r = (p.val - c.val) + 1 * (2 * H) := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · dsimp
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hx_in : c ≤ x ∨ x = ⟨0, by omega⟩ := by
      rcases hloc with h | ⟨h1, _⟩; exact Or.inl h; exact Or.inr h1
    have hy_in : c ≤ y' ∨ y' = ⟨0, by omega⟩ := by
      rcases hloc with h | ⟨_, h2⟩
      · exact Or.inl (le_trans h (le_of_lt hxy))
      · exact Or.inl h2
    have hz_in : c ≤ z ∨ z = ⟨0, by omega⟩ := by
      rcases hloc with h | ⟨_, h2⟩
      · exact Or.inl (le_trans h (le_of_lt (hxy.trans hyz)))
      · exact Or.inl (le_trans h2 (le_of_lt hyz))
    have hrx := hle_r x hx_in
    have hry := hle_r y' hy_in
    have hrz := hle_r z hz_in
    dsimp [f, sortTri]
    split_ifs <;> simp only [Fin.le_iff_val_le_val] <;> omega
  have hinj : Set.InjOn f (outerSpecial hH1 C c) := by
    intro x hx y hy hxy
    apply sortTri_rot_inj H hH1 r
    · rcases ((mem_outerSpecial hH1).mp hx).1 with ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rcases ((mem_outerSpecial hH1).mp hy).1 with ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · exact hxy
  have he' : ∃ i, (C'.diagonals i : Sym2 (Fin (2 * H))) = s(⟨0, by omega⟩, ⟨r, by omega⟩) := by
    have h := (hasEdge_rotDissection H hH1 C r ⟨0, by omega⟩ c).mpr he
    rcases h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [hi, Sym2.eq_swap]
    have h0 : rotFin H hH1 r ⟨0, by omega⟩ = ⟨r, by omega⟩ := Fin.ext (by
      change (0 + r) % (2 * H) = r; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
    have hc' : rotFin H hH1 r c = ⟨0, by omega⟩ := Fin.ext (by
      change (c.val + r) % (2 * H) = 0
      have heq : c.val + r = 2 * H := by have := c.isLt; omega
      rw [heq, Nat.mod_self])
    rw [h0, hc']
  calc (outerSpecial hH1 C c).card
      = ((outerSpecial hH1 C c).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (intervalSpecial C' ⟨0, by omega⟩ ⟨r, by omega⟩).card := Finset.card_le_card hsub
    _ ≤ r / 2 := intervalSpecial_le hH C' r hlen ⟨0, by omega⟩ ⟨r, by omega⟩ (by change r - 0 = r; omega)
        (by simp only [Fin.lt_iff_val_lt_val]; have := c.isLt; omega) he'

private lemma upper_general (H : ℕ) (hH : 2 ≤ H) (C : TriangleDissection (2 * H)) :
    C.numOfIsoscelesTriangle ≤ H := by
  classical
  have hH1 : 1 ≤ H := by omega
  have hne : (Finset.univ : Finset (Fin (2 * (2 * H) - 3))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => minorArc (C.diagonals i)) hne
  rcases diag_eq_mkD_lt (C.diagonals i0) with ⟨u0, v0, huv0, hd0⟩
  let r0 : ℕ := if v0.val - u0.val ≤ H then 2 * H - u0.val else 2 * H - v0.val
  rw [← rotDissection_num_eq H hH1 C r0]
  set C1 := rotDissection H hH1 C r0
  let L : ℕ := minorArc (C.diagonals i0)
  have hL_eq : L = min (v0.val - u0.val) (2 * H - (v0.val - u0.val)) := by
    dsimp [L]; rw [hd0, minorArc_mkD huv0]
  have hL_pos : 1 ≤ L := by
    rw [hL_eq]; simp only [Fin.lt_iff_val_lt_val] at huv0; have := v0.isLt; omega
  have hL_le : L ≤ H := by
    rw [hL_eq]; omega
  have hL_edge : ∃ i, (C1.diagonals i : Sym2 (Fin (2 * H))) = s(⟨0, by omega⟩, ⟨L, by omega⟩) := by
    refine ⟨i0, ?_⟩
    change Sym2.map (rotFin H hH1 r0) (C.diagonals i0).1 = s(⟨0, by omega⟩, ⟨L, by omega⟩)
    rw [hd0]
    change s(rotFin H hH1 r0 u0, rotFin H hH1 r0 v0) = s(⟨0, by omega⟩, ⟨L, by omega⟩)
    simp only [Fin.lt_iff_val_lt_val] at huv0
    have hu := u0.isLt; have hv := v0.isLt
    by_cases hle : v0.val - u0.val ≤ H
    · have hr0 : r0 = 2 * H - u0.val := if_pos hle
      have hru : rotFin H hH1 r0 u0 = ⟨0, by omega⟩ := Fin.ext (by
        change (u0.val + r0) % (2 * H) = 0; rw [hr0]
        have : u0.val + (2 * H - u0.val) = 2 * H := by omega
        rw [this, Nat.mod_self])
      have hrv : rotFin H hH1 r0 v0 = ⟨L, by omega⟩ := Fin.ext (by
        change (v0.val + r0) % (2 * H) = L; rw [hr0]
        have heq : v0.val + (2 * H - u0.val) = L + 1 * (2 * H) := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
      rw [hru, hrv]
    · have hr0 : r0 = 2 * H - v0.val := if_neg hle
      have hrv : rotFin H hH1 r0 v0 = ⟨0, by omega⟩ := Fin.ext (by
        change (v0.val + r0) % (2 * H) = 0; rw [hr0]
        have : v0.val + (2 * H - v0.val) = 2 * H := by omega
        rw [this, Nat.mod_self])
      have hru : rotFin H hH1 r0 u0 = ⟨L, by omega⟩ := Fin.ext (by
        change (u0.val + r0) % (2 * H) = L; rw [hr0]
        have heq : u0.val + (2 * H - v0.val) = L := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)])
      rw [hru, hrv, Sym2.eq_swap]
  have hL_max : ∀ i : Fin (2 * (2 * H) - 3), minorArc (C1.diagonals i) ≤ L := by
    intro i
    change minorArc (mapDiag (rotFin H hH1 r0).toEmbedding (C.diagonals i)) ≤ L
    rw [minorArc_rot]
    exact hi0_max i (Finset.mem_univ _)
  rw [numOfIsoscelesTriangle_eq_card]
  by_cases hLH : L = H
  · -- Case 1: L = H
    let mid : Fin (2 * H) := ⟨H, by omega⟩
    have hmid_eq : (⟨L, by omega⟩ : Fin (2 * H)) = mid := Fin.ext hLH
    have hmid_edge : ∃ i, (C1.diagonals i : Sym2 (Fin (2 * H))) = s(⟨0, by omega⟩, mid) := by
      rw [← hmid_eq]; exact hL_edge
    have hsub : specialSet C1 ⊆ intervalSpecial C1 ⟨0, by omega⟩ mid ∪ outerSpecial hH1 C1 mid := by
      rintro ⟨x, y, z⟩ ht
      have hsp := mem_specialSet.mp ht
      rcases hsp with ⟨hxy, hyz, hxy_e, hyz_e, hzx_e, hgood, hiso⟩
      have hxz_e : ∃ i, (C1.diagonals i : Sym2 (Fin (2 * H))) = s(x, z) := by
        rcases hzx_e with ⟨i, hi⟩; exact ⟨i, by rw [hi, Sym2.eq_swap]⟩
      have h0mid : (⟨0, by omega⟩ : Fin (2 * H)) < mid := Fin.lt_iff_val_lt_val.mpr (by change 0 < H; omega)
      have hn2 := dissection_edge_noncross C1 hyz h0mid hyz_e hmid_edge
      have hn3 := dissection_edge_noncross C1 (hxy.trans hyz) h0mid hxz_e hmid_edge
      simp only [Fin.lt_iff_val_lt_val, mid] at *
      by_cases hzm : z.val ≤ H
      · apply Finset.mem_union_left
        exact mem_intervalSpecial.mpr ⟨⟨hxy, hyz, hxy_e, hyz_e, hzx_e, hgood, hiso⟩,
          Fin.le_iff_val_le_val.mpr (Nat.zero_le _), Fin.le_iff_val_le_val.mpr hzm⟩
      · apply Finset.mem_union_right
        refine (mem_outerSpecial hH1).mpr ⟨⟨hxy, hyz, hxy_e, hyz_e, hzx_e, hgood, hiso⟩, ?_⟩
        by_cases hxm : H ≤ x.val
        · exact Or.inl (Fin.le_iff_val_le_val.mpr hxm)
        · right
          have hx0 : x.val = 0 := by
            by_contra h
            exact hn3 (Or.inr ⟨by omega, by omega, by omega⟩)
          have hyH : H ≤ y.val := by
            by_contra h
            exact hn2 (Or.inr ⟨by omega, by omega, by omega⟩)
          exact ⟨Fin.ext hx0, Fin.le_iff_val_le_val.mpr hyH⟩
    have h1 := intervalSpecial_le hH C1 H (le_refl H) ⟨0, by omega⟩ mid (by change H - 0 = H; omega)
      (Fin.lt_iff_val_lt_val.mpr (by change 0 < H; omega)) hmid_edge
    have h2 := outerSpecial_card_le hH C1 mid (by change 0 < H; omega) (by change 2 * H - H ≤ H; omega) hmid_edge
    have hmid_val : mid.val = H := rfl
    have hcard := Finset.card_le_card hsub
    have hu := Finset.card_union_le (intervalSpecial C1 ⟨0, by omega⟩ mid) (outerSpecial hH1 C1 mid)
    rw [hmid_val] at h2
    omega
  · -- Case 2: L < H, central triangle (0, L, c)
    have hL_lt : L < H := by omega
    let C2 := rotDissection H hH1 C1 (2 * H - L)
    have h_edge2 : ∃ i, (C2.diagonals i : Sym2 (Fin (2 * H))) = s(⟨0, by omega⟩, ⟨2 * H - L, by omega⟩) := by
      have h := (hasEdge_rotDissection H hH1 C1 (2 * H - L) ⟨0, by omega⟩ ⟨L, by omega⟩).mpr hL_edge
      rcases h with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [hi, Sym2.eq_swap]
      have h0 : rotFin H hH1 (2 * H - L) ⟨0, by omega⟩ = ⟨2 * H - L, by omega⟩ := Fin.ext (by
        change (0 + (2 * H - L)) % (2 * H) = 2 * H - L; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      have hL' : rotFin H hH1 (2 * H - L) ⟨L, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by
        change (L + (2 * H - L)) % (2 * H) = 0
        have : L + (2 * H - L) = 2 * H := by omega
        rw [this, Nat.mod_self])
      rw [h0, hL']
    obtain ⟨w, h0w, hwL, h0w_e, hwL_e⟩ := dissection_exists_apex hH C2 (by change 0 + 1 < 2 * H - L; omega) h_edge2
    have h0w' : 0 < w.val := Fin.lt_iff_val_lt_val.mp h0w
    have hwL' : w.val < 2 * H - L := Fin.lt_iff_val_lt_val.mp hwL
    let c : Fin (2 * H) := ⟨L + w.val, by omega⟩
    let vL : Fin (2 * H) := ⟨L, by omega⟩
    let v0f : Fin (2 * H) := ⟨0, by omega⟩
    have hLc : vL < c := Fin.lt_iff_val_lt_val.mpr (by change L < L + w.val; omega)
    have h0L : v0f < vL := Fin.lt_iff_val_lt_val.mpr (by change 0 < L; omega)
    have h0c : v0f < c := h0L.trans hLc
    have hLc_e : ∃ i, (C1.diagonals i : Sym2 (Fin (2 * H))) = s(vL, c) := by
      rw [← hasEdge_rotDissection H hH1 C1 (2 * H - L) vL c]
      rcases h0w_e with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h1 : rotFin H hH1 (2 * H - L) vL = ⟨0, by omega⟩ := Fin.ext (by
        change (L + (2 * H - L)) % (2 * H) = 0
        have : L + (2 * H - L) = 2 * H := by omega
        rw [this, Nat.mod_self])
      have h2 : rotFin H hH1 (2 * H - L) c = w := Fin.ext (by
        change ((L + w.val) + (2 * H - L)) % (2 * H) = w.val
        have heq : (L + w.val) + (2 * H - L) = w.val + 1 * (2 * H) := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w.isLt])
      rw [h1, h2, hi]
    have h0c_e : ∃ i, (C1.diagonals i : Sym2 (Fin (2 * H))) = s(v0f, c) := by
      rw [← hasEdge_rotDissection H hH1 C1 (2 * H - L) v0f c]
      rcases hwL_e with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h1 : rotFin H hH1 (2 * H - L) v0f = ⟨2 * H - L, by omega⟩ := Fin.ext (by
        change (0 + (2 * H - L)) % (2 * H) = 2 * H - L; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      have h2 : rotFin H hH1 (2 * H - L) c = w := Fin.ext (by
        change ((L + w.val) + (2 * H - L)) % (2 * H) = w.val
        have heq : (L + w.val) + (2 * H - L) = w.val + 1 * (2 * H) := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w.isLt])
      rw [h1, h2, Sym2.eq_swap, hi]
    have hk2_le : c.val - L ≤ H := by
      rcases hLc_e with ⟨i, hi⟩
      have hmi := hL_max i
      have hdi : C1.diagonals i = mkD vL c hLc.ne := Subtype.ext hi
      rw [hdi, minorArc_mkD hLc] at hmi
      change min (c.val - L) (2 * H - (c.val - L)) ≤ L at hmi
      have hc_lt := c.isLt
      have : L < c.val := hLc
      omega
    have hk3_le : 2 * H - c.val ≤ H := by
      rcases h0c_e with ⟨i, hi⟩
      have hmi := hL_max i
      have hdi : C1.diagonals i = mkD v0f c h0c.ne := Subtype.ext hi
      rw [hdi, minorArc_mkD h0c] at hmi
      change min (c.val - 0) (2 * H - (c.val - 0)) ≤ L at hmi
      have hc_lt := c.isLt
      have : L < c.val := hLc
      omega
    let single : Finset (Fin (2 * H) × Fin (2 * H) × Fin (2 * H)) :=
      if IsSpecialTri C1 (v0f, vL, c) then {(v0f, vL, c)} else ∅
    have hsub : specialSet C1 ⊆
        ((intervalSpecial C1 v0f vL ∪ intervalSpecial C1 vL c) ∪ outerSpecial hH1 C1 c) ∪ single := by
      rintro ⟨x, y, z⟩ ht
      have hsp := mem_specialSet.mp ht
      rcases hsp with ⟨hxy, hyz, hxy_e, hyz_e, hzx_e, hgood, hiso⟩
      have hxz_e : ∃ i, (C1.diagonals i : Sym2 (Fin (2 * H))) = s(x, z) := by
        rcases hzx_e with ⟨i, hi⟩; exact ⟨i, by rw [hi, Sym2.eq_swap]⟩
      have hxz := hxy.trans hyz
      have h1b := dissection_edge_noncross C1 hyz h0L hyz_e hL_edge
      have h1c := dissection_edge_noncross C1 hxz h0L hxz_e hL_edge
      have h2a := dissection_edge_noncross C1 hxy hLc hxy_e hLc_e
      have h2c := dissection_edge_noncross C1 hxz hLc hxz_e hLc_e
      have h3b := dissection_edge_noncross C1 hyz h0c hyz_e h0c_e
      have h3c := dissection_edge_noncross C1 hxz h0c hxz_e h0c_e
      have hcases := @tri_in_central_nat L c.val x.val y.val z.val
        (by omega) (Fin.lt_iff_val_lt_val.mp hxy)
        (by simpa only [Fin.lt_iff_val_lt_val, vL, v0f] using h1b)
        (by simpa only [Fin.lt_iff_val_lt_val, vL, v0f] using h1c)
        (by simpa only [Fin.lt_iff_val_lt_val, vL] using h2a)
        (by simpa only [Fin.lt_iff_val_lt_val, vL] using h2c)
        (by simpa only [Fin.lt_iff_val_lt_val, v0f] using h3b)
        (by simpa only [Fin.lt_iff_val_lt_val, v0f] using h3c)
      rcases hcases with hzL | hmid | hout | ⟨hx0, hyL, hzc⟩
      · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        exact mem_intervalSpecial.mpr ⟨⟨hxy, hyz, hxy_e, hyz_e, hzx_e, hgood, hiso⟩,
          Fin.le_iff_val_le_val.mpr (Nat.zero_le _), Fin.le_iff_val_le_val.mpr hzL⟩
      · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        exact mem_intervalSpecial.mpr ⟨⟨hxy, hyz, hxy_e, hyz_e, hzx_e, hgood, hiso⟩,
          Fin.le_iff_val_le_val.mpr hmid.1, Fin.le_iff_val_le_val.mpr hmid.2⟩
      · apply Finset.mem_union_left; apply Finset.mem_union_right
        refine (mem_outerSpecial hH1).mpr ⟨⟨hxy, hyz, hxy_e, hyz_e, hzx_e, hgood, hiso⟩, ?_⟩
        rcases hout with h | ⟨h1, h2⟩
        · exact Or.inl (Fin.le_iff_val_le_val.mpr h)
        · exact Or.inr ⟨Fin.ext h1, Fin.le_iff_val_le_val.mpr h2⟩
      · have hx' : x = v0f := Fin.ext hx0
        have hy' : y = vL := Fin.ext hyL
        have hz' : z = c := Fin.ext hzc
        subst hx'; subst hy'; subst hz'
        apply Finset.mem_union_right
        dsimp [single]
        rw [if_pos ⟨hxy, hyz, hxy_e, hyz_e, hzx_e, hgood, hiso⟩]
        exact Finset.mem_singleton_self _
    have hcard_le : (specialSet C1).card ≤
        (intervalSpecial C1 v0f vL).card +
        (intervalSpecial C1 vL c).card +
        (outerSpecial hH1 C1 c).card +
        (if IsSpecialTri C1 (v0f, vL, c) then 1 else 0) := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le
        ((intervalSpecial C1 v0f vL ∪ intervalSpecial C1 vL c) ∪ outerSpecial hH1 C1 c) single
      have h3 := Finset.card_union_le (intervalSpecial C1 v0f vL ∪ intervalSpecial C1 vL c) (outerSpecial hH1 C1 c)
      have h4 := Finset.card_union_le (intervalSpecial C1 v0f vL) (intervalSpecial C1 vL c)
      have h5 : single.card = if IsSpecialTri C1 (v0f, vL, c) then 1 else 0 := by
        dsimp [single]; split_ifs <;> simp
      omega
    have hb1 := intervalSpecial_le hH C1 L hL_le v0f vL (by change L - 0 = L; omega) h0L hL_edge
    have hb2 := intervalSpecial_le hH C1 (c.val - L) hk2_le vL c rfl hLc hLc_e
    have hb3 := outerSpecial_card_le hH C1 c (by have : L < c.val := hLc; omega) hk3_le h0c_e
    split_ifs at hcard_le with hsp0
    · rcases hsp0 with ⟨_, _, _, _, _, hgood, _⟩
      have hodd1 : Odd (v0f.val + vL.val) ↔ L % 2 = 1 := by
        rw [Nat.odd_iff]; change (0 + L) % 2 = 1 ↔ _; omega
      have hodd2 : Odd (vL.val + c.val) ↔ (c.val - L) % 2 = 1 := by
        rw [Nat.odd_iff]; have : L < c.val := hLc; change (L + c.val) % 2 = 1 ↔ _; omega
      have hodd3 : Odd (c.val + v0f.val) ↔ (2 * H - c.val) % 2 = 1 := by
        rw [Nat.odd_iff]; have := c.isLt; change (c.val + 0) % 2 = 1 ↔ _; omega
      have hg' : (L % 2 = 1 ∧ (c.val - L) % 2 = 1) ∨
                 ((c.val - L) % 2 = 1 ∧ (2 * H - c.val) % 2 = 1) ∨
                 ((2 * H - c.val) % 2 = 1 ∧ L % 2 = 1) := by
        simp only [← hodd1, ← hodd2, ← hodd3]
        exact hgood
      have : L < c.val := hLc
      have := c.isLt
      omega
    · have : L < c.val := hLc
      have := c.isLt
      omega

-- Part 5: Explicit construction achieving H for any H ≥ 3

private def constrPair (H : ℕ) (hH : 3 ≤ H) (i : Fin (2 * (2 * H) - 3)) : Fin (2 * H) × Fin (2 * H) :=
  if h1 : i.val < 2 * H - 1 then
    (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
  else if h2 : i.val = 2 * H - 1 then
    (⟨0, by omega⟩, ⟨2 * H - 1, by omega⟩)
  else if h3 : i.val < 3 * H - 1 then
    (⟨2 * (i.val - 2 * H), by omega⟩, ⟨2 * (i.val - 2 * H) + 2, by omega⟩)
  else
    (⟨0, by omega⟩, ⟨2 * (i.val - (3 * H - 3)), by have := i.isLt; omega⟩)

private lemma constrPair_lt (H : ℕ) (hH : 3 ≤ H) (i : Fin (2 * (2 * H) - 3)) :
    (constrPair H hH i).1 < (constrPair H hH i).2 := by
  unfold constrPair
  have hi := i.isLt
  split_ifs <;> simp only [Fin.lt_iff_val_lt_val] <;> omega

private def constrDiag (H : ℕ) (hH : 3 ≤ H) (i : Fin (2 * (2 * H) - 3)) : Diagonal (2 * H) :=
  mkD (constrPair H hH i).1 (constrPair H hH i).2 (constrPair_lt H hH i).ne

private lemma constrPair_cases (H : ℕ) (hH : 3 ≤ H) (i : Fin (2 * (2 * H) - 3)) :
    let a := (constrPair H hH i).1.val
    let b := (constrPair H hH i).2.val
    (b = a + 1 ∧ i.val = a) ∨
    (a = 0 ∧ b = 2 * H - 1 ∧ i.val = 2 * H - 1) ∨
    (b = a + 2 ∧ a % 2 = 0 ∧ a < 2 * H - 2 ∧ i.val = 2 * H + a / 2) ∨
    (a = 0 ∧ b % 2 = 0 ∧ 4 ≤ b ∧ b ≤ 2 * H - 2 ∧ i.val = (3 * H - 3) + b / 2) := by
  have hi := i.isLt
  unfold constrPair
  by_cases h1 : i.val < 2 * H - 1
  · rw [dif_pos h1]; left; dsimp; omega
  · rw [dif_neg h1]
    by_cases h2 : i.val = 2 * H - 1
    · rw [dif_pos h2]; right; left; dsimp; omega
    · rw [dif_neg h2]
      by_cases h3 : i.val < 3 * H - 1
      · rw [dif_pos h3]; right; right; left; dsimp; omega
      · rw [dif_neg h3]; right; right; right; dsimp; omega

private lemma constrDiag_inj (H : ℕ) (hH : 3 ≤ H) : Function.Injective (constrDiag H hH) := by
  intro i j hij
  have hsym : s((constrPair H hH i).1, (constrPair H hH i).2) =
      s((constrPair H hH j).1, (constrPair H hH j).2) :=
    congrArg Subtype.val hij
  have hi := constrPair_lt H hH i
  have hj := constrPair_lt H hH j
  have hp : (constrPair H hH i).1 = (constrPair H hH j).1 ∧
            (constrPair H hH i).2 = (constrPair H hH j).2 := by
    rcases (Sym2.eq_iff.mp hsym) with h | ⟨h1, h2⟩
    · exact h
    · exfalso; rw [h1, h2] at hi; exact lt_asymm hi hj
  have h1 : (constrPair H hH i).1.val = (constrPair H hH j).1.val := congrArg Fin.val hp.1
  have h2 : (constrPair H hH i).2.val = (constrPair H hH j).2.val := congrArg Fin.val hp.2
  have hci := constrPair_cases H hH i
  have hcj := constrPair_cases H hH j
  apply Fin.ext
  rcases hci with hci | hci | hci | hci <;> rcases hcj with hcj | hcj | hcj | hcj <;> omega

private lemma constrDiag_noncross (H : ℕ) (hH : 3 ≤ H) :
    Pairwise fun i j => ¬ (constrDiag H hH i).Intersect (constrDiag H hH j) := by
  intro i j _
  unfold constrDiag
  rw [intersect_mkD_iff (constrPair_lt H hH i) (constrPair_lt H hH j)]
  simp only [Fin.lt_iff_val_lt_val]
  have hci := constrPair_cases H hH i
  have hcj := constrPair_cases H hH j
  have ha1 := (constrPair H hH i).1.isLt; have hb1 := (constrPair H hH i).2.isLt
  have ha2 := (constrPair H hH j).1.isLt; have hb2 := (constrPair H hH j).2.isLt
  rcases hci with hci | hci | hci | hci <;> rcases hcj with hcj | hcj | hcj | hcj <;> omega

private def constrDissection (H : ℕ) (hH : 3 ≤ H) : TriangleDissection (2 * H) where
  diagonals := ⟨constrDiag H hH, constrDiag_inj H hH⟩
  pairwise_not_intersect_diagonals := constrDiag_noncross H hH

private lemma exists_general (H : ℕ) (hH : 3 ≤ H) :
    ∃ C : TriangleDissection (2 * H), C.numOfIsoscelesTriangle = H := by
  refine ⟨constrDissection H hH, le_antisymm (upper_general H (by omega) (constrDissection H hH)) ?_⟩
  rw [numOfIsoscelesTriangle_eq_card]
  let ear : Fin H → Fin (2 * H) × Fin (2 * H) × Fin (2 * H) := fun k =>
    if hk : k.val < H - 1 then
      (⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩, ⟨2 * k.val + 2, by omega⟩)
    else
      (⟨0, by omega⟩, ⟨2 * H - 2, by omega⟩, ⟨2 * H - 1, by omega⟩)
  have hinj : Function.Injective ear := by
    intro k₁ k₂ h
    have hm := congrArg (fun t => t.2.1.val) h
    dsimp [ear] at hm
    apply Fin.ext
    have h1 := k₁.isLt; have h2 := k₂.isLt
    split_ifs at hm <;> dsimp at hm <;> omega
  have hsub : Finset.univ.image ear ⊆ specialSet (constrDissection H hH) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩
    refine mem_specialSet.mpr ?_
    dsimp [ear]
    split_ifs with hk
    · refine ⟨Fin.lt_iff_val_lt_val.mpr (by dsimp; omega),
              Fin.lt_iff_val_lt_val.mpr (by dsimp; omega), ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨⟨2 * k.val, by omega⟩, ?_⟩
        change s((constrPair H hH ⟨2 * k.val, by omega⟩).1, (constrPair H hH ⟨2 * k.val, by omega⟩).2) = _
        unfold constrPair
        rw [dif_pos (by dsimp; omega)]
      · refine ⟨⟨2 * k.val + 1, by omega⟩, ?_⟩
        change s((constrPair H hH ⟨2 * k.val + 1, by omega⟩).1, (constrPair H hH ⟨2 * k.val + 1, by omega⟩).2) = _
        unfold constrPair
        rw [dif_pos (by dsimp; omega)]
      · refine ⟨⟨2 * H + k.val, by omega⟩, ?_⟩
        change s((constrPair H hH ⟨2 * H + k.val, by omega⟩).1, (constrPair H hH ⟨2 * H + k.val, by omega⟩).2) = _
        unfold constrPair
        rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_pos (by dsimp; omega), Sym2.eq_swap]
        have h1 : (⟨2 * (2 * H + k.val - 2 * H), by omega⟩ : Fin (2 * H)) = ⟨2 * k.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨2 * (2 * H + k.val - 2 * H) + 2, by omega⟩ : Fin (2 * H)) = ⟨2 * k.val + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, h2]
      · left
        exact ⟨⟨2 * k.val, by dsimp; omega⟩, ⟨2 * k.val + 1, by dsimp; omega⟩⟩
      · left; dsimp; omega
    · refine ⟨Fin.lt_iff_val_lt_val.mpr (by dsimp; omega),
              Fin.lt_iff_val_lt_val.mpr (by dsimp; omega), ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨⟨4 * H - 4, by omega⟩, ?_⟩
        change s((constrPair H hH ⟨4 * H - 4, by omega⟩).1, (constrPair H hH ⟨4 * H - 4, by omega⟩).2) = _
        unfold constrPair
        rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
        have h2 : (⟨2 * (4 * H - 4 - (3 * H - 3)), by omega⟩ : Fin (2 * H)) = ⟨2 * H - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h2]
      · refine ⟨⟨2 * H - 2, by omega⟩, ?_⟩
        change s((constrPair H hH ⟨2 * H - 2, by omega⟩).1, (constrPair H hH ⟨2 * H - 2, by omega⟩).2) = _
        unfold constrPair
        rw [dif_pos (by dsimp; omega)]
        have h2 : (⟨2 * H - 2 + 1, by omega⟩ : Fin (2 * H)) = ⟨2 * H - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h2]
      · refine ⟨⟨2 * H - 1, by omega⟩, ?_⟩
        change s((constrPair H hH ⟨2 * H - 1, by omega⟩).1, (constrPair H hH ⟨2 * H - 1, by omega⟩).2) = _
        unfold constrPair
        rw [dif_neg (by dsimp; omega), dif_pos rfl, Sym2.eq_swap]
      · right; left
        exact ⟨⟨2 * H - 2, by dsimp; omega⟩, ⟨H - 1, by dsimp; omega⟩⟩
      · right; left; dsimp; omega
  calc H = (Finset.univ : Finset (Fin H)).card := by simp
    _ = (Finset.univ.image ear).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (specialSet (constrDissection H hH)).card := Finset.card_le_card hsub

/--
Let $P$ be a regular 2006-gon. A diagonal of $P$ is called good if its endpoints divide the boundary of $P$ into two parts, each composed of an odd number of sides of $P$. The sides of $P$ are also called good. Suppose $P$ has been dissected into triangles by 2003 diagonals, no two of which have a common point in the interior of $P$. Find the maximum number of isosceles triangles having two good sides that could appear in such a configuration.
-/
theorem imo_2006_p2 :
    IsGreatest {k | ∃ c : TriangleDissection 2006, c.numOfIsoscelesTriangle = k}
      imo_2006_p2_solution :=  by
  refine ⟨?_, ?_⟩
  · exact exists_general 1003 (by omega)
  · rintro k ⟨C, rfl⟩
    exact upper_general 1003 (by omega) C
