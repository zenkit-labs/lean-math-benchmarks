import Mathlib

/-
Let $p$ and $n$ be integers with $0\le p\le n-2$. Consider a set
$S$ of $n$ lines in the plane such that no two of them are parallel
and no three have a common point. Denote by $I$ the set of intersections
of lines in $S$. Let $O$ be a point in the plane not lying on any
line of $S$. A point $X\in I$ is colored red if the open line segment
$OX$ intersects at most $p$ lines in $S$. What is the minimum number
of red points that is contained in $I$?
Answer: $\frac{(p + 1)(p + 2)}{2}$
-/
open Affine
abbrev Point := EuclideanSpace ℝ (Fin 2)

def Line := {l : AffineSubspace ℝ Point // Module.rank ℝ l.direction = 1}
local instance : Membership Point Line where mem l X := X ∈ l.1

/-
A set of lines is in a general position if no two lines are parallel, and no three lines are concurrent.
-/
abbrev GeneralPosition (lines : Set Line) : Prop :=
  (∀ l1 ∈ lines, ∀ l2 ∈ lines, l1 ≠ l2 → ¬ l1.1 ∥ l2.1) ∧
  (∀ l1 ∈ lines, ∀ l2 ∈ lines, ∀ l3 ∈ lines, l1 ≠ l2 → l1 ≠ l3 → l2 ≠ l3 →
    (l1.1 : Set Point) ∩ l2.1 ∩ l3.1 = ∅)

-- The set of all intersections of a set of lines
abbrev intersections (lines : Set Line) : Set Point :=
  { X : Point | ∃ l1 ∈ lines, ∃ l2 ∈ lines, l1 ≠ l2 ∧ X ∈ l1 ∧ X ∈ l2 }

-- A point avoids a set of lines if it is not contained in any
abbrev Point.avoids (lines : Set Line) (X : Point) := ∀ l ∈ lines, X ∉ l

-- A predicate claiming that there at most `k` lines strictly between `O` `X`
abbrev atMostBetween (lines : Set Line) (p : ℕ) (O X : Point) : Prop :=
  { line ∈ lines | ∃ inter : Point, Sbtw ℝ O inter X ∧ inter ∈ line }.encard ≤ p

-- All points in the plane that have at most `p` lines
abbrev redPoints (lines : Set Line) (p : ℕ) (O : Point) : Set Point :=
  atMostBetween lines p O

-- The minimum possible number of red intersections given `p` and `n`
noncomputable
def minRed (p n : ℕ) : ℕ := sInf {
  (intersections lines ∩ redPoints lines p O).encard |
  -- we consider all general positions of `n` lines
  (lines : Set Line) (_ : lines.encard = n) (_ : GeneralPosition lines)
  -- and all positions of the point `O`
  (O : Point) (_ : O.avoids lines)
}

section Helpers
open scoped Classical

private def rot90 (v : Point) : Point :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![-v 1, v 0]

private lemma rot90_apply_zero (v : Point) : rot90 v 0 = -v 1 := rfl
private lemma rot90_apply_one (v : Point) : rot90 v 1 = v 0 := rfl

private lemma inner_pt (x y : Point) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma pt_ne_zero_iff (v : Point) : v ≠ 0 ↔ v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  constructor
  · intro hv
    by_contra h
    push_neg at h
    apply hv
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  · rintro (h | h) hv
    · exact h (by simpa using congr_arg (fun x : Point => x 0) hv)
    · exact h (by simpa using congr_arg (fun x : Point => x 1) hv)

private lemma rot90_ne_zero {v : Point} (hv : v ≠ 0) : rot90 v ≠ 0 := by
  rw [pt_ne_zero_iff] at hv ⊢
  simp only [rot90_apply_zero, rot90_apply_one, neg_ne_zero]
  tauto

private lemma inner_rot90_self_zero (v : Point) : inner ℝ v (rot90 v) = 0 := by
  rw [inner_pt, rot90_apply_zero, rot90_apply_one]
  ring

private lemma inner_self_pos {v : Point} (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 := by
  rw [pt_ne_zero_iff] at hv
  rcases hv with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

private lemma line_nonempty (l : Line) : (l.1 : Set Point).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hbot : l.1 = ⊥ := by
    rw [← AffineSubspace.coe_eq_bot_iff]
    exact h
  have hdir : l.1.direction = ⊥ := by rw [hbot]; simp
  have hrank := l.2
  rw [hdir, rank_bot] at hrank
  exact zero_ne_one hrank

private lemma line_exists_dir (l : Line) :
    ∃ d : Point, d ≠ 0 ∧ l.1.direction = Submodule.span ℝ {d} := by
  have hfin : Module.finrank ℝ l.1.direction = 1 := by
    have := congr_arg Cardinal.toNat l.2
    simpa [Module.finrank] using this
  have hne : l.1.direction ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfin
    omega
  obtain ⟨d, hd, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨d, hd_ne, ?_⟩
  have hle : Submodule.span ℝ {d} ≤ l.1.direction :=
    Submodule.span_singleton_le_iff_mem d l.1.direction |>.mpr hd
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ {d}) = 1 :=
    finrank_span_singleton hd_ne
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma mem_span_rot90_iff {v w : Point} (hv : v ≠ 0) :
    w ∈ Submodule.span ℝ {rot90 v} ↔ inner ℝ v w = 0 := by
  rw [Submodule.mem_span_singleton, inner_pt]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul, rot90_apply_zero, rot90_apply_one]
    ring
  · intro h
    have hpos : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := ne_of_gt (inner_self_pos hv)
    refine ⟨(-v 1 * w 0 + v 0 * w 1) / (v 0 ^ 2 + v 1 ^ 2), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, rot90_apply_zero]
      field_simp
      linear_combination -v 0 * h
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, rot90_apply_one]
      field_simp
      linear_combination -v 1 * h

private lemma line_exists_eq (l : Line) :
    ∃ (v : Point) (c : ℝ), v ≠ 0 ∧ (∀ P : Point, P ∈ l ↔ inner ℝ v P = c) ∧
      l.1.direction = Submodule.span ℝ {rot90 v} := by
  obtain ⟨P₀, hP₀⟩ := line_nonempty l
  obtain ⟨d, hd, hdir⟩ := line_exists_dir l
  let v : Point := rot90 d
  have hv : v ≠ 0 := rot90_ne_zero hd
  have hrotv : rot90 v = -d := by
    ext i
    fin_cases i
    · simp [v, rot90_apply_zero, rot90_apply_one]
    · simp [v, rot90_apply_zero, rot90_apply_one]
  have hspan : Submodule.span ℝ {rot90 v} = Submodule.span ℝ {d} := by
    rw [hrotv]
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton d))
    · rw [Submodule.span_singleton_le_iff_mem]
      have h1 : -(-d) ∈ Submodule.span ℝ {-d} :=
        Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton (-d)))
      simpa using h1
  refine ⟨v, inner ℝ v P₀, hv, ?_, by rw [hdir, hspan]⟩
  intro P
  have hmem : P ∈ l ↔ P - P₀ ∈ l.1.direction := by
    change P ∈ l.1 ↔ P -ᵥ P₀ ∈ l.1.direction
    exact AffineSubspace.vsub_right_mem_direction_iff_mem hP₀ P |>.symm
  rw [hmem, hdir, ← hspan, mem_span_rot90_iff hv, inner_sub_right, sub_eq_zero]

private noncomputable def mkLine (v : Point) (hv : v ≠ 0) (c : ℝ) : Line :=
  let P₀ : Point := (c / (v 0 ^ 2 + v 1 ^ 2)) • v
  let s : AffineSubspace ℝ Point := AffineSubspace.mk' P₀ (Submodule.span ℝ {rot90 v})
  ⟨s, by
    have hdir : s.direction = Submodule.span ℝ {rot90 v} := AffineSubspace.direction_mk' _ _
    rw [hdir, ← Module.finrank_eq_rank, finrank_span_singleton (rot90_ne_zero hv)]
    norm_cast⟩

private lemma mem_mkLine_iff {v : Point} (hv : v ≠ 0) (c : ℝ) (P : Point) :
    P ∈ mkLine v hv c ↔ inner ℝ v P = c := by
  let P₀ : Point := (c / (v 0 ^ 2 + v 1 ^ 2)) • v
  have hP₀_mem : P₀ ∈ (mkLine v hv c).1 := AffineSubspace.self_mem_mk' P₀ _
  have hdir : (mkLine v hv c).1.direction = Submodule.span ℝ {rot90 v} :=
    AffineSubspace.direction_mk' _ _
  have hmem : P ∈ mkLine v hv c ↔ P - P₀ ∈ (mkLine v hv c).1.direction := by
    change P ∈ (mkLine v hv c).1 ↔ P -ᵥ P₀ ∈ (mkLine v hv c).1.direction
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hP₀_mem P).symm
  rw [hmem, hdir, mem_span_rot90_iff hv, inner_sub_right, sub_eq_zero]
  have hinnerP₀ : inner ℝ v P₀ = c := by
    rw [inner_pt]
    have hpos : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := ne_of_gt (inner_self_pos hv)
    simp only [P₀, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [hinnerP₀]

private lemma line_parallel_iff_det_zero {l₁ l₂ : Line} {v₁ v₂ : Point}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hd₁ : l₁.1.direction = Submodule.span ℝ {rot90 v₁})
    (hd₂ : l₂.1.direction = Submodule.span ℝ {rot90 v₂}) :
    l₁.1 ∥ l₂.1 ↔ v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 := by
  have hne₁ : (l₁.1 : Set Point).Nonempty := line_nonempty l₁
  have hne₂ : (l₂.1 : Set Point).Nonempty := line_nonempty l₂
  have hpar : l₁.1 ∥ l₂.1 ↔ l₁.1.direction = l₂.1.direction := by
    rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
    have h1 : l₁.1 ≠ ⊥ := by
      intro h; rw [h] at hne₁; simp at hne₁
    have h2 : l₂.1 ≠ ⊥ := by
      intro h; rw [h] at hne₂; simp at hne₂
    simp [h1, h2]
  rw [hpar, hd₁, hd₂]
  constructor
  · intro h
    have hmem : rot90 v₂ ∈ Submodule.span ℝ {rot90 v₁} := by
      rw [h]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [mem_span_rot90_iff hv₁, inner_pt, rot90_apply_zero, rot90_apply_one] at hmem
    linarith
  · intro hdet
    have hmem : rot90 v₂ ∈ Submodule.span ℝ {rot90 v₁} := by
      rw [mem_span_rot90_iff hv₁, inner_pt, rot90_apply_zero, rot90_apply_one]
      linarith
    have hle : Submodule.span ℝ {rot90 v₂} ≤ Submodule.span ℝ {rot90 v₁} :=
      Submodule.span_singleton_le_iff_mem _ _ |>.mpr hmem
    have hf1 : Module.finrank ℝ (Submodule.span ℝ {rot90 v₁}) = 1 :=
      finrank_span_singleton (rot90_ne_zero hv₁)
    have hf2 : Module.finrank ℝ (Submodule.span ℝ {rot90 v₂}) = 1 :=
      finrank_span_singleton (rot90_ne_zero hv₂)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma lines_nonparallel_unique_inter {l₁ l₂ : Line} (hnp : ¬ l₁.1 ∥ l₂.1) :
    ∃! X : Point, X ∈ l₁ ∧ X ∈ l₂ := by
  obtain ⟨v₁, c₁, hv₁, heq₁, hd₁⟩ := line_exists_eq l₁
  obtain ⟨v₂, c₂, hv₂, heq₂, hd₂⟩ := line_exists_eq l₂
  have hdet : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
    intro h
    exact hnp ((line_parallel_iff_det_zero hv₁ hv₂ hd₁ hd₂).mpr h)
  let D := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
  let X : Point := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm
    ![(c₁ * v₂ 1 - c₂ * v₁ 1) / D, (v₁ 0 * c₂ - v₂ 0 * c₁) / D]
  refine ⟨X, ?_, ?_⟩
  · constructor
    · rw [heq₁, inner_pt]
      show v₁ 0 * ((c₁ * v₂ 1 - c₂ * v₁ 1) / D) + v₁ 1 * ((v₁ 0 * c₂ - v₂ 0 * c₁) / D) = c₁
      have hD : D ≠ 0 := hdet
      field_simp
      dsimp [D]; ring
    · rw [heq₂, inner_pt]
      show v₂ 0 * ((c₁ * v₂ 1 - c₂ * v₁ 1) / D) + v₂ 1 * ((v₁ 0 * c₂ - v₂ 0 * c₁) / D) = c₂
      have hD : D ≠ 0 := hdet
      field_simp
      dsimp [D]; ring
  · rintro Y ⟨hY₁, hY₂⟩
    rw [heq₁, inner_pt] at hY₁
    rw [heq₂, inner_pt] at hY₂
    have hD : D ≠ 0 := hdet
    ext i
    fin_cases i
    · show Y 0 = (c₁ * v₂ 1 - c₂ * v₁ 1) / D
      field_simp
      dsimp [D]
      linear_combination v₂ 1 * hY₁ - v₁ 1 * hY₂
    · show Y 1 = (v₁ 0 * c₂ - v₂ 0 * c₁) / D
      field_simp
      dsimp [D]
      linear_combination -v₂ 0 * hY₁ + v₁ 0 * hY₂

private lemma sbtw_iff_exists_t {O P X : Point} :
    Sbtw ℝ O P X ↔ O ≠ X ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = (1 - t) • O + t • X := by
  constructor
  · intro h
    have hne : O ≠ X := h.left_ne_right
    refine ⟨hne, ?_⟩
    obtain ⟨t, ⟨ht0, ht1⟩, hP⟩ := h.wbtw
    rw [AffineMap.lineMap_apply_module] at hP
    refine ⟨t, ?_, ?_, hP.symm⟩
    · refine lt_of_le_of_ne ht0 ?_
      intro ht
      apply h.ne_left
      rw [← hP, ← ht]
      simp
    · refine lt_of_le_of_ne ht1 ?_
      intro ht
      apply h.ne_right
      rw [← hP, ht]
      simp
  · rintro ⟨hne, t, ht0, ht1, rfl⟩
    refine ⟨⟨t, ⟨by linarith, by linarith⟩, by rw [AffineMap.lineMap_apply_module]⟩, ?_, ?_⟩
    · intro h
      have : t • (X - O) = 0 := by
        have h' : ((1 - t) • O + t • X) - O = 0 := sub_eq_zero.mpr h
        rw [show ((1 - t) • O + t • X) - O = t • (X - O) by module] at h'
        exact h'
      rcases smul_eq_zero.mp this with h0 | h0
      · linarith
      · exact hne (sub_eq_zero.mp h0).symm
    · intro h
      have : (1 - t) • (O - X) = 0 := by
        have h' : ((1 - t) • O + t • X) - X = 0 := sub_eq_zero.mpr h
        rw [show ((1 - t) • O + t • X) - X = (1 - t) • (O - X) by module] at h'
        exact h'
      rcases smul_eq_zero.mp this with h0 | h0
      · linarith
      · exact hne (sub_eq_zero.mp h0)

private lemma exists_sbtw_mem_line_iff {l : Line} {v : Point} {c : ℝ}
    (hl : ∀ P : Point, P ∈ l ↔ inner ℝ v P = c) {O X : Point} (hO : O ∉ l) :
    (∃ P : Point, Sbtw ℝ O P X ∧ P ∈ l) ↔
      (inner ℝ v O - c) * (inner ℝ v X - c) < 0 := by
  have hO_ne : inner ℝ v O - c ≠ 0 := by
    intro h
    exact hO ((hl O).mpr (sub_eq_zero.mp h))
  constructor
  · rintro ⟨P, hSbtw, hPl⟩
    obtain ⟨_, t, ht0, ht1, rfl⟩ := sbtw_iff_exists_t.mp hSbtw
    have hP : inner ℝ v ((1 - t) • O + t • X) = c := (hl _).mp hPl
    rw [inner_add_right, inner_smul_right, inner_smul_right] at hP
    have hlin : (1 - t) * (inner ℝ v O - c) + t * (inner ℝ v X - c) = 0 := by linarith
    have hX : inner ℝ v X - c = -((1 - t) / t) * (inner ℝ v O - c) := by
      field_simp
      linarith
    rw [hX]
    have hsq : 0 < (inner ℝ v O - c) ^ 2 := sq_pos_of_ne_zero hO_ne
    have hfrac : 0 < (1 - t) / t := div_pos (by linarith) ht0
    nlinarith
  · intro hmul
    set fO := inner ℝ v O - c
    set fX := inner ℝ v X - c
    have hne : O ≠ X := by
      intro h
      have hf : fO = fX := by dsimp [fO, fX]; rw [h]
      rw [hf] at hmul
      nlinarith [sq_nonneg fX]
    have hden_ne : fO - fX ≠ 0 := by
      intro h
      have : fO = fX := sub_eq_zero.mp h
      rw [this] at hmul
      nlinarith [sq_nonneg fX]
    let t := fO / (fO - fX)
    have ht0 : 0 < t := by
      dsimp [t]
      have hrewrite : fO / (fO - fX) = fO ^ 2 / (fO ^ 2 - fO * fX) := by
        have hpos : fO ^ 2 - fO * fX ≠ 0 := by nlinarith [sq_pos_of_ne_zero hO_ne]
        field_simp
      rw [hrewrite]
      exact div_pos (sq_pos_of_ne_zero hO_ne) (by nlinarith [sq_pos_of_ne_zero hO_ne])
    have ht1 : t < 1 := by
      dsimp [t]
      have hrewrite : fO / (fO - fX) = fO ^ 2 / (fO ^ 2 - fO * fX) := by
        have hpos : fO ^ 2 - fO * fX ≠ 0 := by nlinarith [sq_pos_of_ne_zero hO_ne]
        field_simp
      rw [hrewrite, div_lt_one (by nlinarith [sq_pos_of_ne_zero hO_ne])]
      linarith
    refine ⟨(1 - t) • O + t • X, sbtw_iff_exists_t.mpr ⟨hne, t, ht0, ht1, rfl⟩, ?_⟩
    rw [hl, inner_add_right, inner_smul_right, inner_smul_right]
    dsimp [t]
    have h1 : (1 - fO / (fO - fX)) * fO + (fO / (fO - fX)) * fX = 0 := by
      field_simp
      ring
    linarith [h1]

private lemma intersections_finite {lines : Set Line} (hfin : lines.Finite) (hg : GeneralPosition lines) :
    (intersections lines).Finite := by
  have hsub : intersections lines ⊆
      ⋃ l1 ∈ lines, ⋃ l2 ∈ lines, if l1 = l2 then (∅ : Set Point) else (l1.1 : Set Point) ∩ l2.1 := by
    intro X hX
    rcases hX with ⟨l1, hl1, l2, hl2, hne, h1, h2⟩
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨l1, hl1, l2, hl2, by simp only [hne, ↓reduceIte]; exact ⟨h1, h2⟩⟩
  refine Set.Finite.subset ?_ hsub
  refine hfin.biUnion fun l1 hl1 => hfin.biUnion fun l2 hl2 => ?_
  by_cases h : l1 = l2
  · simp [h]
  · simp only [h, ↓reduceIte]
    obtain ⟨X, _, huniq⟩ := lines_nonparallel_unique_inter (hg.1 l1 hl1 l2 hl2 h)
    refine (Set.finite_singleton X).subset ?_
    intro Y ⟨hY1, hY2⟩
    exact huniq Y ⟨hY1, hY2⟩

-- Step 1: Existence of a line ℓ ∈ lines and a point Q ∈ ℓ not on any other line,
-- with no line of `lines` intersecting the open segment OQ.
private lemma exists_boundary_line_point
    {lines : Set Line} (hfin : lines.Finite) (hne : lines.Nonempty)
    (hg : GeneralPosition lines) {O : Point} (hO : O.avoids lines) :
    ∃ l ∈ lines, ∃ Q : Point, Q ∈ l ∧
      (∀ l' ∈ lines, l' ≠ l → Q ∉ l') ∧
      (∀ l' ∈ lines, ∀ P : Point, Sbtw ℝ O P Q → P ∉ l') := by
  have hIfin : (intersections lines).Finite := intersections_finite hfin hg
  -- Choose r : ℝ so that u = (1, r) is not parallel to any line in `lines`
  -- and the line O + ℝ•u avoids all points in `intersections lines`.
  let bad_dir : Set ℝ :=
    ⋃ l ∈ lines, {r : ℝ | (WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![1, r]) ∈ l.1.direction}
  let bad_pt : Set ℝ :=
    ⋃ X ∈ intersections lines, {r : ℝ | (X - O) 1 = r * (X - O) 0}
  have hbad_dir_fin : bad_dir.Finite := by
    refine hfin.biUnion fun l _ => ?_
    obtain ⟨v, _, hv, _, hdir⟩ := line_exists_eq l
    have hsub : {r : ℝ | (WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![1, r]) ∈ l.1.direction} ⊆
        {r : ℝ | v 0 + v 1 * r = 0} := by
      intro r hr
      rw [Set.mem_setOf_eq] at hr ⊢
      rw [hdir, mem_span_rot90_iff hv, inner_pt] at hr
      change v 0 * 1 + v 1 * r = 0 at hr
      linarith
    refine Set.Finite.subset ?_ hsub
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        rcases (pt_ne_zero_iff v).mp hv with h | h
        · exact h
        · exact absurd hv1 h
      have hempty : {r : ℝ | v 0 + v 1 * r = 0} = ∅ := by
        ext r; simp [hv1, hv0]
      rw [hempty]; exact Set.finite_empty
    · refine (Set.finite_singleton (-v 0 / v 1)).subset ?_
      intro r hr
      rw [Set.mem_setOf_eq] at hr
      rw [Set.mem_singleton_iff]
      field_simp
      linarith
  have hbad_pt_fin : bad_pt.Finite := by
    refine hIfin.biUnion fun X hX => ?_
    have hXO : X ≠ O := by
      intro h
      rcases hX with ⟨l1, hl1, _, _, _, h1, _⟩
      rw [h] at h1
      exact hO l1 hl1 h1
    by_cases hx0 : (X - O) 0 = 0
    · have hx1 : (X - O) 1 ≠ 0 := by
        have hne' : X - O ≠ 0 := sub_ne_zero.mpr hXO
        rcases (pt_ne_zero_iff (X - O)).mp hne' with h | h
        · exact absurd hx0 h
        · exact h
      have hx1' : X 1 - O 1 ≠ 0 := hx1
      have hempty : {r : ℝ | (X - O) 1 = r * (X - O) 0} = ∅ := by
        ext r; simp [hx0, hx1']
      rw [hempty]; exact Set.finite_empty
    · refine (Set.finite_singleton ((X - O) 1 / (X - O) 0)).subset ?_
      intro r hr
      rw [Set.mem_setOf_eq] at hr
      rw [Set.mem_singleton_iff]
      field_simp
      linarith
  have hbad_fin : (bad_dir ∪ bad_pt).Finite := hbad_dir_fin.union hbad_pt_fin
  obtain ⟨r, hr⟩ := (Set.infinite_univ.diff hbad_fin).nonempty
  have hr_dir : r ∉ bad_dir := fun h => hr.2 (Or.inl h)
  have hr_pt : r ∉ bad_pt := fun h => hr.2 (Or.inr h)
  let u0 : Point := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![1, r]
  have hu0_not_dir : ∀ l ∈ lines, u0 ∉ l.1.direction := by
    intro l hl h
    exact hr_dir (Set.mem_biUnion hl h)
  have hu0_not_pt : ∀ X ∈ intersections lines, ∀ t : ℝ, O + t • u0 ≠ X := by
    intro X hX t ht
    apply hr_pt
    refine Set.mem_biUnion hX ?_
    rw [Set.mem_setOf_eq]
    have h0 : (X - O) 0 = t := by
      have := congr_arg (fun p : Point => p 0) ht
      simp [u0] at this
      show X 0 - O 0 = t
      linarith
    have h1 : (X - O) 1 = t * r := by
      have := congr_arg (fun p : Point => p 1) ht
      simp [u0] at this
      show X 1 - O 1 = t * r
      linarith
    rw [h0, h1]; ring
  -- Pick some l0 ∈ lines; O + ℝ•u0 intersects l0 at some t0 ≠ 0.
  obtain ⟨l0, hl0⟩ := hne
  obtain ⟨v0, c0, hv0, heq0, hd0⟩ := line_exists_eq l0
  have hvu0 : inner ℝ v0 u0 ≠ 0 := by
    intro h
    exact hu0_not_dir l0 hl0 (by rw [hd0, mem_span_rot90_iff hv0]; exact h)
  let t0 : ℝ := (c0 - inner ℝ v0 O) / inner ℝ v0 u0
  have ht0_ne : t0 ≠ 0 := by
    intro h
    have hnum : c0 - inner ℝ v0 O = 0 := by
      have := (div_eq_zero_iff.mp h).resolve_right hvu0
      exact this
    exact hO l0 hl0 ((heq0 O).mpr (by linarith))
  -- Orient u so that t0 > 0 along u
  let u : Point := if 0 < t0 then u0 else -u0
  have hu_not_dir : ∀ l ∈ lines, u ∉ l.1.direction := by
    intro l hl h
    dsimp [u] at h
    split_ifs at h with hpos
    · exact hu0_not_dir l hl h
    · exact hu0_not_dir l hl (by simpa using l.1.direction.neg_mem h)
  have hu_not_pt : ∀ X ∈ intersections lines, ∀ t : ℝ, O + t • u ≠ X := by
    intro X hX t ht
    dsimp [u] at ht
    split_ifs at ht with hpos
    · exact hu0_not_pt X hX t ht
    · exact hu0_not_pt X hX (-t) (by simpa [neg_smul, smul_neg] using ht)
  have hex_pos : ∃ l ∈ lines, ∃ t : ℝ, 0 < t ∧ O + t • u ∈ l := by
    refine ⟨l0, hl0, |t0|, abs_pos.mpr ht0_ne, ?_⟩
    rw [heq0, inner_add_right, inner_smul_right]
    dsimp [u]
    split_ifs with hpos
    · rw [abs_of_pos hpos]
      dsimp [t0]; field_simp; ring
    · have hneg : t0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) ht0_ne
      rw [abs_of_neg hneg, inner_neg_right]
      dsimp [t0]; field_simp; ring
  -- For each l ∈ lines, there is a unique t_l such that O + t_l • u ∈ l.
  -- Consider the finite nonempty set of positive hitting times T.
  let T : Set ℝ := {t : ℝ | 0 < t ∧ ∃ l ∈ lines, O + t • u ∈ l}
  have hT_nonempty : T.Nonempty := by
    rcases hex_pos with ⟨l, hl, t, ht, hmem⟩
    exact ⟨t, ht, l, hl, hmem⟩
  have hT_fin : T.Finite := by
    have hsub : T ⊆ ⋃ l ∈ lines, {t : ℝ | O + t • u ∈ l} := by
      rintro t ⟨_, l, hl, hmem⟩
      exact Set.mem_biUnion hl hmem
    refine Set.Finite.subset ?_ hsub
    refine hfin.biUnion fun l hl => ?_
    obtain ⟨v, c, hv, heq, hd⟩ := line_exists_eq l
    have hvu : inner ℝ v u ≠ 0 := by
      intro h
      exact hu_not_dir l hl (by rw [hd, mem_span_rot90_iff hv]; exact h)
    refine (Set.finite_singleton ((c - inner ℝ v O) / inner ℝ v u)).subset ?_
    intro t ht
    rw [Set.mem_setOf_eq, heq, inner_add_right, inner_smul_right] at ht
    rw [Set.mem_singleton_iff]
    field_simp
    linarith
  let tmin : ℝ := hT_fin.toFinset.min' (by simpa [Set.Finite.toFinset_nonempty] using hT_nonempty)
  have htmin_mem : tmin ∈ T := by
    have := Finset.min'_mem hT_fin.toFinset (by simpa [Set.Finite.toFinset_nonempty] using hT_nonempty)
    exact (Set.Finite.mem_toFinset hT_fin).mp this
  have htmin_le : ∀ t ∈ T, tmin ≤ t := fun t ht =>
    Finset.min'_le _ _ ((Set.Finite.mem_toFinset hT_fin).mpr ht)
  rcases htmin_mem with ⟨htmin_pos, l, hl, hQl⟩
  let Q : Point := O + tmin • u
  refine ⟨l, hl, Q, hQl, ?_, ?_⟩
  · intro l' hl' hne' hQl'
    have hQI : Q ∈ intersections lines := ⟨l, hl, l', hl', hne'.symm, hQl, hQl'⟩
    exact hu_not_pt Q hQI tmin rfl
  · intro l' hl' P hSbtw hPl'
    obtain ⟨_, s, hs0, hs1, rfl⟩ := sbtw_iff_exists_t.mp hSbtw
    have hPeq : (1 - s) • O + s • Q = O + (s * tmin) • u := by
      dsimp [Q]
      module
    rw [hPeq] at hPl'
    have hmemT : s * tmin ∈ T := ⟨mul_pos hs0 htmin_pos, l', hl', hPl'⟩
    have hle := htmin_le (s * tmin) hmemT
    nlinarith

-- Step 2: Count at least p + 1 red intersections on the boundary line l.
private lemma card_red_on_line_ge
    (p n : ℕ) (hpn : p + 2 ≤ n)
    {lines : Set Line} (hn : lines.encard = n) (hg : GeneralPosition lines)
    {O : Point} (hO : O.avoids lines)
    {l : Line} (hl : l ∈ lines) {Q : Point} (hQl : Q ∈ l)
    (hQ_only : ∀ l' ∈ lines, l' ≠ l → Q ∉ l')
    (hOQ_clear : ∀ l' ∈ lines, ∀ P : Point, Sbtw ℝ O P Q → P ∉ l') :
    ((p + 1 : ℕ) : ℕ∞) ≤ {X ∈ intersections lines ∩ redPoints lines p O | X ∈ l}.encard := by
  have hfin : lines.Finite := Set.finite_of_encard_eq_coe hn
  obtain ⟨d, hd0, hdir⟩ := line_exists_dir l
  let S' : Finset Line := (hfin.toFinset).erase l
  have hS'_card : S'.card = n - 1 := by
    have hcard : hfin.toFinset.card = n := by
      have h1 : (hfin.toFinset.card : ℕ∞) = lines.encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      rw [hn] at h1
      exact Nat.cast_injective h1
    rw [Finset.card_erase_of_mem ((Set.Finite.mem_toFinset hfin).mpr hl), hcard]
  -- Every l' ∈ S' intersects l at a unique point Q + s(l') • d with s(l') ≠ 0
  have hex_s : ∀ l' ∈ S', ∃ s : ℝ, s ≠ 0 ∧ Q + s • d ∈ l' := by
    intro l' hl'
    have hl'_mem : l' ∈ lines := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_of_mem_erase hl')
    have hl'_ne : l' ≠ l := Finset.ne_of_mem_erase hl'
    obtain ⟨X, ⟨hXl, hXl'⟩, _⟩ := lines_nonparallel_unique_inter (hg.1 l hl l' hl'_mem hl'_ne.symm)
    have hsub : X - Q ∈ l.1.direction := by
      change X -ᵥ Q ∈ l.1.direction
      exact AffineSubspace.vsub_mem_direction hXl hQl
    rw [hdir, Submodule.mem_span_singleton] at hsub
    obtain ⟨s, hs⟩ := hsub
    have hXeq : X = Q + s • d := by
      have : X - Q = s • d := hs.symm
      rw [← this]; abel
    have hs_ne : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_smul, add_zero] at hXeq
      rw [hXeq] at hXl'
      exact hQ_only l' hl'_mem hl'_ne hXl'
    exact ⟨s, hs_ne, hXeq ▸ hXl'⟩
  -- Define s_fn : Line → ℝ via Classical.choose
  let s_fn : Line → ℝ := fun l' =>
    if h : l' ∈ S' then Classical.choose (hex_s l' h) else 0
  have hs_ne : ∀ l' ∈ S', s_fn l' ≠ 0 := fun l' hl' => by
    simp only [s_fn, hl', ↓reduceDIte]
    exact (Classical.choose_spec (hex_s l' hl')).1
  have hs_mem : ∀ l' ∈ S', Q + s_fn l' • d ∈ l' := fun l' hl' => by
    simp only [s_fn, hl', ↓reduceDIte]
    exact (Classical.choose_spec (hex_s l' hl')).2
  have hs_mem_l : ∀ l' ∈ S', Q + s_fn l' • d ∈ l := fun l' _ => by
    rw [add_comm]
    change (s_fn l' • d) +ᵥ Q ∈ l.1
    exact AffineSubspace.vadd_mem_of_mem_direction
      (by rw [hdir]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))) hQl
  -- s_fn is injective on S' (since no 3 lines are concurrent)
  have hs_inj : Set.InjOn s_fn (S' : Set Line) := by
    intro l1 hl1 l2 hl2 heq
    by_contra hne
    have hl1_mem : l1 ∈ lines := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_of_mem_erase hl1)
    have hl2_mem : l2 ∈ lines := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_of_mem_erase hl2)
    have hl1_ne : l1 ≠ l := Finset.ne_of_mem_erase hl1
    have hl2_ne : l2 ≠ l := Finset.ne_of_mem_erase hl2
    have hempty := hg.2 l hl l1 hl1_mem l2 hl2_mem hl1_ne.symm hl2_ne.symm hne
    have hmem : Q + s_fn l1 • d ∈ (l.1 : Set Point) ∩ l1.1 ∩ l2.1 :=
      ⟨⟨hs_mem_l l1 hl1, hs_mem l1 hl1⟩, by rw [heq]; exact hs_mem l2 hl2⟩
    rw [hempty] at hmem
    exact hmem
  -- Key Pasch lemma: for l0 ∈ S', if l' ∈ lines meets open segment O (Q + s_fn l0 • d),
  -- then l' ∈ S' and s_fn l' * (s_fn l' - s_fn l0) < 0.
  have hpasch : ∀ l0 ∈ S', ∀ l' ∈ lines,
      (∃ P : Point, Sbtw ℝ O P (Q + s_fn l0 • d) ∧ P ∈ l') →
      l' ∈ S' ∧ s_fn l' * (s_fn l' - s_fn l0) < 0 := by
    intro l0 hl0 l' hl' hcross
    have hl'_ne : l' ≠ l := by
      intro h_eq
      rw [h_eq] at hcross
      obtain ⟨v, c, _, heq, _⟩ := line_exists_eq l
      have h1 := (exists_sbtw_mem_line_iff heq (hO l hl)).mp hcross
      have h2 : inner ℝ v (Q + s_fn l0 • d) = c := (heq _).mp (hs_mem_l l0 hl0)
      rw [h2, sub_self, mul_zero] at h1
      exact lt_irrefl 0 h1
    have hl'_S' : l' ∈ S' := Finset.mem_erase.mpr ⟨hl'_ne, (Set.Finite.mem_toFinset hfin).mpr hl'⟩
    refine ⟨hl'_S', ?_⟩
    obtain ⟨v', c', _, heq', _⟩ := line_exists_eq l'
    have hcross' : (inner ℝ v' O - c') * (inner ℝ v' (Q + s_fn l0 • d) - c') < 0 :=
      (exists_sbtw_mem_line_iff heq' (hO l' hl')).mp hcross
    have hOQ' : ¬ (inner ℝ v' O - c') * (inner ℝ v' Q - c') < 0 := by
      intro h
      obtain ⟨P, hSbtw, hPl'⟩ := (exists_sbtw_mem_line_iff heq' (hO l' hl')).mpr h
      exact hOQ_clear l' hl' P hSbtw hPl'
    have hfO_ne : inner ℝ v' O - c' ≠ 0 := by
      intro h; exact hO l' hl' ((heq' O).mpr (sub_eq_zero.mp h))
    have hfQ_ne : inner ℝ v' Q - c' ≠ 0 := by
      intro h; exact hQ_only l' hl' hl'_ne ((heq' Q).mpr (sub_eq_zero.mp h))
    have hOQ_pos : 0 < (inner ℝ v' O - c') * (inner ℝ v' Q - c') :=
      lt_of_le_of_ne (not_lt.mp hOQ') (Ne.symm (mul_ne_zero hfO_ne hfQ_ne))
    have hQX_neg : (inner ℝ v' Q - c') * (inner ℝ v' (Q + s_fn l0 • d) - c') < 0 := by
      have hprod : ((inner ℝ v' O - c') * (inner ℝ v' Q - c')) *
          ((inner ℝ v' O - c') * (inner ℝ v' (Q + s_fn l0 • d) - c')) < 0 :=
        mul_neg_of_pos_of_neg hOQ_pos hcross'
      have hsq : 0 < (inner ℝ v' O - c') ^ 2 := sq_pos_of_ne_zero hfO_ne
      nlinarith
    have hZ : inner ℝ v' (Q + s_fn l' • d) - c' = 0 :=
      sub_eq_zero.mpr ((heq' _).mp (hs_mem l' hl'_S'))
    rw [inner_add_right, inner_smul_right] at hZ hQX_neg
    set fQ := inner ℝ v' Q - c'
    set a := inner ℝ v' d
    set s' := s_fn l'
    set s0 := s_fn l0
    have hZ' : fQ + s' * a = 0 := by dsimp [fQ, a, s']; linarith
    have hQX' : fQ * (fQ + s0 * a) < 0 := by
      dsimp [fQ, a, s0]
      have : inner ℝ v' Q + s0 * inner ℝ v' d - c' = (inner ℝ v' Q - c') + s0 * inner ℝ v' d := by ring
      linarith
    have hs'_sq : 0 < s' ^ 2 := sq_pos_of_ne_zero (hs_ne l' hl'_S')
    have hfQ_sq : 0 < fQ ^ 2 := sq_pos_of_ne_zero hfQ_ne
    have hkey : s' ^ 2 * (fQ * (fQ + s0 * a)) = s' * (s' - s0) * fQ ^ 2 := by
      linear_combination (s' * fQ * s0) * hZ'
    nlinarith
  -- Split S' into positive and negative s_fn
  let Spos : Finset Line := S'.filter (fun l' => 0 < s_fn l')
  let Sneg : Finset Line := S'.filter (fun l' => s_fn l' < 0)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Spos, Sneg, Finset.mem_filter] at hx1 hx2
    linarith
  have hunion : Spos ∪ Sneg = S' := by
    ext x
    simp only [Finset.mem_union, Spos, Sneg, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_or_gt_of_ne (hs_ne x hx) with hlt | hgt
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl ⟨hx, hgt⟩
  have hcard_sum : Spos.card + Sneg.card = n - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hS'_card]
  -- Pick the elements of Spos with at most p elements strictly smaller in Spos
  let Gpos : Finset Line := Spos.filter (fun l0 => (Spos.filter (fun l' => s_fn l' < s_fn l0)).card ≤ p)
  let Gneg : Finset Line := Sneg.filter (fun l0 => (Sneg.filter (fun l' => s_fn l0 < s_fn l')).card ≤ p)
  -- Helper: for any finset F and injective f : Line → ℝ,
  -- #{x ∈ F | #{y ∈ F | f y < f x} ≤ p} ≥ min F.card (p + 1)
  have hrank_card : ∀ (F : Finset Line) (f : Line → ℝ),
      Set.InjOn f (F : Set Line) →
      min F.card (p + 1) ≤ (F.filter (fun x => (F.filter (fun y => f y < f x)).card ≤ p)).card := by
    intro F f hf
    -- Sort F by f into a list, or map via rank: x ↦ #{y ∈ F | f y < f x} is a bijection F → range F.card
    let rk : Line → ℕ := fun x => (F.filter (fun y => f y < f x)).card
    have hrk_lt : ∀ x ∈ F, rk x < F.card := by
      intro x hx
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro h
      have : x ∈ F.filter (fun y => f y < f x) := by rw [h]; exact hx
      exact lt_irrefl _ (Finset.mem_filter.mp this).2
    have hrk_inj : Set.InjOn rk (F : Set Line) := by
      intro x hx y hy hxy
      by_contra hne
      have hfne : f x ≠ f y := fun h => hne (hf hx hy h)
      rcases lt_or_gt_of_ne hfne with hlt | hgt
      · have hss : F.filter (fun z => f z < f x) ⊂ F.filter (fun z => f z < f y) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, lt_trans hz.2 hlt⟩
          · have : x ∈ F.filter (fun z => f z < f x) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨hx, hlt⟩
            exact lt_irrefl _ (Finset.mem_filter.mp this).2
        have := Finset.card_lt_card hss
        exact ne_of_lt this hxy
      · have hss : F.filter (fun z => f z < f y) ⊂ F.filter (fun z => f z < f x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, lt_trans hz.2 hgt⟩
          · have : y ∈ F.filter (fun z => f z < f y) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨hy, hgt⟩
            exact lt_irrefl _ (Finset.mem_filter.mp this).2
        have := Finset.card_lt_card hss
        exact ne_of_lt this hxy.symm
    have himg : F.image rk = Finset.range F.card := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (hrk_lt x hx)
      · rw [Finset.card_range, Finset.card_image_of_injOn hrk_inj]
    have hfilt : (F.filter (fun x => rk x ≤ p)).image rk = (Finset.range F.card).filter (· ≤ p) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hx, hle⟩, rfl⟩
        exact ⟨Finset.mem_range.mpr (hrk_lt x hx), hle⟩
      · rintro ⟨hk, hle⟩
        rw [← himg, Finset.mem_image] at hk
        obtain ⟨x, hx, rfl⟩ := hk
        exact ⟨x, ⟨hx, hle⟩, rfl⟩
    have hcard_eq : (F.filter (fun x => rk x ≤ p)).card = ((Finset.range F.card).filter (· ≤ p)).card := by
      rw [← hfilt, Finset.card_image_of_injOn (hrk_inj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))]
    rw [hcard_eq]
    have hsub : Finset.range (min F.card (p + 1)) ⊆ (Finset.range F.card).filter (· ≤ p) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      omega
    have := Finset.card_le_card hsub
    simpa [Finset.card_range] using this
  have hGpos_card : min Spos.card (p + 1) ≤ Gpos.card :=
    hrank_card Spos s_fn (hs_inj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))
  have hGneg_card : min Sneg.card (p + 1) ≤ Gneg.card := by
    have hinj_neg : Set.InjOn (fun x => -s_fn x) (Sneg : Set Line) := by
      intro x hx y hy h
      have h' : s_fn x = s_fn y := by linarith
      exact hs_inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h'
    have h := hrank_card Sneg (fun x => -s_fn x) hinj_neg
    have heq : Sneg.filter (fun x => (Sneg.filter (fun y => -s_fn y < -s_fn x)).card ≤ p) = Gneg := by
      congr 1; ext x; simp only [neg_lt_neg_iff]
    rwa [heq] at h
  -- Every l0 ∈ Gpos ∪ Gneg maps to a distinct red intersection on l!
  let G : Finset Line := Gpos ∪ Gneg
  have hG_disj : Disjoint Gpos Gneg :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hG_card : p + 1 ≤ G.card := by
    rw [Finset.card_union_of_disjoint hG_disj]
    omega
  let phi : Line → Point := fun l0 => Q + s_fn l0 • d
  have hphi_inj : Set.InjOn phi (G : Set Line) := by
    intro l1 hl1 l2 hl2 h
    have h1 : l1 ∈ S' := by
      rcases Finset.mem_union.mp hl1 with h1 | h1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    have h2 : l2 ∈ S' := by
      rcases Finset.mem_union.mp hl2 with h2 | h2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
    have hsmul : (s_fn l1 - s_fn l2) • d = 0 := by
      dsimp [phi] at h
      have : s_fn l1 • d - s_fn l2 • d = 0 := by
        have h' : (Q + s_fn l1 • d) - (Q + s_fn l2 • d) = 0 := sub_eq_zero.mpr h
        simpa [add_sub_add_left_eq_sub] using h'
      rwa [sub_smul]
    rcases smul_eq_zero.mp hsmul with hs0 | hd0'
    · exact hs_inj h1 h2 (sub_eq_zero.mp hs0)
    · exact absurd hd0' hd0
  have hphi_mem : ∀ l0 ∈ G, phi l0 ∈ {X ∈ intersections lines ∩ redPoints lines p O | X ∈ l} := by
    intro l0 hl0
    have hl0_S' : l0 ∈ S' := by
      rcases Finset.mem_union.mp hl0 with h | h
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    have hl0_lines : l0 ∈ lines := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_of_mem_erase hl0_S')
    have hl0_ne : l0 ≠ l := Finset.ne_of_mem_erase hl0_S'
    refine ⟨⟨⟨l, hl, l0, hl0_lines, hl0_ne.symm, hs_mem_l l0 hl0_S', hs_mem l0 hl0_S'⟩, ?_⟩,
      hs_mem_l l0 hl0_S'⟩
    -- Prove phi l0 ∈ redPoints lines p O
    rcases Finset.mem_union.mp hl0 with hpos | hneg
    · obtain ⟨hl0_pos, hle⟩ := Finset.mem_filter.mp hpos
      have hs0_pos : 0 < s_fn l0 := (Finset.mem_filter.mp hl0_pos).2
      have hsub : {l' ∈ lines | ∃ inter : Point, Sbtw ℝ O inter (phi l0) ∧ inter ∈ l'} ⊆
          ((Spos.filter (fun l' => s_fn l' < s_fn l0) : Finset Line) : Set Line) := by
        rintro l' ⟨hl', hcross⟩
        obtain ⟨hl'_S', hmul⟩ := hpasch l0 hl0_S' l' hl' hcross
        simp only [Finset.mem_coe, Finset.mem_filter, Spos]
        refine ⟨⟨hl'_S', ?_⟩, ?_⟩ <;> nlinarith
      calc {l' ∈ lines | ∃ inter : Point, Sbtw ℝ O inter (phi l0) ∧ inter ∈ l'}.encard
          ≤ ((Spos.filter (fun l' => s_fn l' < s_fn l0) : Finset Line) : Set Line).encard :=
            Set.encard_le_encard hsub
        _ = ((Spos.filter (fun l' => s_fn l' < s_fn l0)).card : ℕ∞) :=
            Set.encard_coe_eq_coe_finsetCard _
        _ ≤ (p : ℕ∞) := Nat.cast_le.mpr hle
    · obtain ⟨hl0_neg, hle⟩ := Finset.mem_filter.mp hneg
      have hs0_neg : s_fn l0 < 0 := (Finset.mem_filter.mp hl0_neg).2
      have hsub : {l' ∈ lines | ∃ inter : Point, Sbtw ℝ O inter (phi l0) ∧ inter ∈ l'} ⊆
          ((Sneg.filter (fun l' => s_fn l0 < s_fn l') : Finset Line) : Set Line) := by
        rintro l' ⟨hl', hcross⟩
        obtain ⟨hl'_S', hmul⟩ := hpasch l0 hl0_S' l' hl' hcross
        simp only [Finset.mem_coe, Finset.mem_filter, Sneg]
        refine ⟨⟨hl'_S', ?_⟩, ?_⟩ <;> nlinarith
      calc {l' ∈ lines | ∃ inter : Point, Sbtw ℝ O inter (phi l0) ∧ inter ∈ l'}.encard
          ≤ ((Sneg.filter (fun l' => s_fn l0 < s_fn l') : Finset Line) : Set Line).encard :=
            Set.encard_le_encard hsub
        _ = ((Sneg.filter (fun l' => s_fn l0 < s_fn l')).card : ℕ∞) :=
            Set.encard_coe_eq_coe_finsetCard _
        _ ≤ (p : ℕ∞) := Nat.cast_le.mpr hle
  have hsub_img : ((G.image phi : Finset Point) : Set Point) ⊆
      {X ∈ intersections lines ∩ redPoints lines p O | X ∈ l} := by
    intro X hX
    rw [Finset.mem_coe, Finset.mem_image] at hX
    obtain ⟨l0, hl0, rfl⟩ := hX
    exact hphi_mem l0 hl0
  calc ((p + 1 : ℕ) : ℕ∞)
      ≤ (G.card : ℕ∞) := Nat.cast_le.mpr hG_card
    _ = ((G.image phi).card : ℕ∞) := by rw [Finset.card_image_of_injOn hphi_inj]
    _ = ((G.image phi : Finset Point) : Set Point).encard :=
        (Set.encard_coe_eq_coe_finsetCard _).symm
    _ ≤ {X ∈ intersections lines ∩ redPoints lines p O | X ∈ l}.encard :=
        Set.encard_le_encard hsub_img

-- Step 3: Full lower bound by induction on p.
private lemma pbbasic029_lower :
    ∀ p n : ℕ, p + 2 ≤ n →
    ∀ (lines : Set Line), lines.encard = n → GeneralPosition lines →
    ∀ (O : Point), O.avoids lines →
    (((p + 1) * (p + 2) / 2 : ℕ) : ℕ∞) ≤ (intersections lines ∩ redPoints lines p O).encard := by
  intro p
  induction p with
  | zero =>
    intro n hpn lines hn hg O hO
    have hfin : lines.Finite := Set.finite_of_encard_eq_coe hn
    have hne : lines.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Set.encard_empty] at hn
      have : (0 : ℕ) = n := Nat.cast_injective hn
      omega
    obtain ⟨l, hl, Q, hQl, hQ_only, hOQ_clear⟩ := exists_boundary_line_point hfin hne hg hO
    have h1 := card_red_on_line_ge 0 n hpn hn hg hO hl hQl hQ_only hOQ_clear
    have hsub : {X ∈ intersections lines ∩ redPoints lines 0 O | X ∈ l} ⊆
        intersections lines ∩ redPoints lines 0 O := fun X hX => hX.1
    calc (((0 + 1) * (0 + 2) / 2 : ℕ) : ℕ∞)
        = ((0 + 1 : ℕ) : ℕ∞) := by norm_num
      _ ≤ {X ∈ intersections lines ∩ redPoints lines 0 O | X ∈ l}.encard := h1
      _ ≤ (intersections lines ∩ redPoints lines 0 O).encard := Set.encard_le_encard hsub
  | succ p ih =>
    intro n hpn lines hn hg O hO
    have hfin : lines.Finite := Set.finite_of_encard_eq_coe hn
    have hne : lines.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Set.encard_empty] at hn
      have : (0 : ℕ) = n := Nat.cast_injective hn
      omega
    obtain ⟨l, hl, Q, hQl, hQ_only, hOQ_clear⟩ := exists_boundary_line_point hfin hne hg hO
    let A : Set Point := {X ∈ intersections lines ∩ redPoints lines (p + 1) O | X ∈ l}
    have hA : ((p + 2 : ℕ) : ℕ∞) ≤ A.encard :=
      card_red_on_line_ge (p + 1) n hpn hn hg hO hl hQl hQ_only hOQ_clear
    let lines' : Set Line := lines \ {l}
    have hn' : lines'.encard = (n - 1 : ℕ) := by
      have h1 : lines = insert l lines' := by
        ext x; simp only [lines', Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
        by_cases hx : x = l <;> simp [hx, hl]
      have hnot : l ∉ lines' := by simp [lines']
      have h2 := Set.encard_insert_of_notMem hnot
      rw [← h1, hn] at h2
      have hfin' : lines'.Finite := hfin.diff
      rw [← hfin'.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at h2 ⊢
      norm_cast at h2 ⊢
      omega
    have hg' : GeneralPosition lines' := by
      refine ⟨fun l1 hl1 l2 hl2 hne => hg.1 l1 hl1.1 l2 hl2.1 hne,
              fun l1 hl1 l2 hl2 l3 hl3 h12 h13 h23 => hg.2 l1 hl1.1 l2 hl2.1 l3 hl3.1 h12 h13 h23⟩
    have hO' : O.avoids lines' := fun l' hl' => hO l' hl'.1
    let B : Set Point := intersections lines' ∩ redPoints lines' p O
    have hB : (((p + 1) * (p + 2) / 2 : ℕ) : ℕ∞) ≤ B.encard :=
      ih (n - 1) (by omega) lines' hn' hg' O hO'
    -- B ⊆ intersections lines ∩ redPoints lines (p + 1) O
    have hB_sub : B ⊆ intersections lines ∩ redPoints lines (p + 1) O := by
      rintro X ⟨⟨l1, hl1, l2, hl2, hne', hX1, hX2⟩, hred⟩
      refine ⟨⟨l1, hl1.1, l2, hl2.1, hne', hX1, hX2⟩, ?_⟩
      have hsub_cross : {m ∈ lines | ∃ inter : Point, Sbtw ℝ O inter X ∧ inter ∈ m} ⊆
          insert l {m ∈ lines' | ∃ inter : Point, Sbtw ℝ O inter X ∧ inter ∈ m} := by
        rintro m ⟨hm, hc⟩
        by_cases hml : m = l
        · exact Or.inl hml
        · exact Or.inr ⟨⟨hm, hml⟩, hc⟩
      calc {m ∈ lines | ∃ inter : Point, Sbtw ℝ O inter X ∧ inter ∈ m}.encard
          ≤ (insert l {m ∈ lines' | ∃ inter : Point, Sbtw ℝ O inter X ∧ inter ∈ m}).encard :=
            Set.encard_le_encard hsub_cross
        _ ≤ {m ∈ lines' | ∃ inter : Point, Sbtw ℝ O inter X ∧ inter ∈ m}.encard + 1 :=
            Set.encard_insert_le _ _
        _ ≤ (p : ℕ∞) + 1 := add_le_add hred le_rfl
        _ = ((p + 1 : ℕ) : ℕ∞) := by norm_cast
    have hA_sub : A ⊆ intersections lines ∩ redPoints lines (p + 1) O := fun X hX => hX.1
    -- A and B are disjoint because no 3 lines are concurrent
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro X ⟨_, hXl⟩ ⟨⟨l1, hl1, l2, hl2, hne', hX1, hX2⟩, _⟩
      have h1 : l ≠ l1 := fun h => hl1.2 h.symm
      have h2 : l ≠ l2 := fun h => hl2.2 h.symm
      have hempty := hg.2 l hl l1 hl1.1 l2 hl2.1 h1 h2 hne'
      have hmem : X ∈ (l.1 : Set Point) ∩ l1.1 ∩ l2.1 := ⟨⟨hXl, hX1⟩, hX2⟩
      rw [hempty] at hmem
      exact hmem
    have harith : (p + 1 + 1) * (p + 1 + 2) / 2 = (p + 1) * (p + 2) / 2 + (p + 2) := by
      have heven : 2 ∣ (p + 1) * (p + 2) := Nat.even_mul_succ_self (p + 1) |>.two_dvd
      obtain ⟨k, hk⟩ := heven
      have hk2 : (p + 1 + 1) * (p + 1 + 2) = 2 * (k + (p + 2)) := by
        have : (p + 1 + 1) * (p + 1 + 2) = (p + 1) * (p + 2) + 2 * (p + 2) := by ring
        omega
      rw [hk, hk2]
      omega
    calc (((p + 1 + 1) * (p + 1 + 2) / 2 : ℕ) : ℕ∞)
        = (((p + 1) * (p + 2) / 2 : ℕ) : ℕ∞) + ((p + 2 : ℕ) : ℕ∞) := by
          rw [harith]; norm_cast
      _ ≤ B.encard + A.encard := add_le_add hB hA
      _ = (B ∪ A).encard := (Set.encard_union_eq hAB_disj.symm).symm
      _ ≤ (intersections lines ∩ redPoints lines (p + 1) O).encard :=
          Set.encard_le_encard (Set.union_subset hB_sub hA_sub)

-- Step 4: Upper bound construction achieving (p + 1) * (p + 2) / 2 red intersections.
private lemma card_pairs_sum_le (p : ℕ) :
    ((Finset.range (p + 1) ×ˢ Finset.range (p + 1)).filter (fun ab => ab.1 + ab.2 ≤ p)).card =
      (p + 1) * (p + 2) / 2 := by
  induction p with
  | zero => decide
  | succ p ih =>
    let S_next := (Finset.range (p + 2) ×ˢ Finset.range (p + 2)).filter (fun ab => ab.1 + ab.2 ≤ p + 1)
    let S_prev := (Finset.range (p + 1) ×ˢ Finset.range (p + 1)).filter (fun ab => ab.1 + ab.2 ≤ p)
    let S_diag := (Finset.range (p + 2)).image (fun a => (a, p + 1 - a))
    have hdisj : Disjoint S_prev S_diag := by
      rw [Finset.disjoint_left]
      intro ab h1 h2
      simp only [S_prev, S_diag, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at h1 h2
      obtain ⟨a, ha, rfl⟩ := h2
      omega
    have hunion : S_next = S_prev ∪ S_diag := by
      ext ⟨a, b⟩
      simp only [S_next, S_prev, S_diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hle⟩
        by_cases hlt : a + b ≤ p
        · exact Or.inl ⟨⟨by omega, by omega⟩, hlt⟩
        · exact Or.inr ⟨a, by omega, rfl, by omega⟩
      · rintro (⟨⟨ha, hb⟩, hle⟩ | ⟨k, hk, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdiag_card : S_diag.card = p + 2 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a _ b _ h
      exact (Prod.mk.inj h).1
    have harith : (p + 1 + 1) * (p + 1 + 2) / 2 = (p + 1) * (p + 2) / 2 + (p + 2) := by
      have heven : 2 ∣ (p + 1) * (p + 2) := Nat.even_mul_succ_self (p + 1) |>.two_dvd
      obtain ⟨k, hk⟩ := heven
      have hk2 : (p + 1 + 1) * (p + 1 + 2) = 2 * (k + (p + 2)) := by
        have : (p + 1 + 1) * (p + 1 + 2) = (p + 1) * (p + 2) + 2 * (p + 2) := by ring
        omega
      rw [hk, hk2]; omega
    show S_next.card = _
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hdiag_card, harith]

private lemma pbbasic029_upper (p n : ℕ) (le : p + 2 ≤ n) :
    ∃ (lines : Set Line) (O : Point),
      lines.encard = n ∧ GeneralPosition lines ∧ O.avoids lines ∧
      (intersections lines ∩ redPoints lines p O).encard = (((p + 1) * (p + 2) / 2 : ℕ) : ℕ∞) := by
  let M : ℝ := (n : ℝ) ^ 2 + 1
  let v_of : Fin n → Point := fun k =>
    WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![(k.val : ℝ), -((k.val : ℝ) ^ 2 + M)]
  have hv_ne : ∀ k : Fin n, v_of k ≠ 0 := by
    intro k
    rw [pt_ne_zero_iff]
    right
    change -((k.val : ℝ) ^ 2 + M) ≠ 0
    rw [neg_ne_zero]
    dsimp [M]; positivity
  let line_of : Fin n → Line := fun k => mkLine (v_of k) (hv_ne k) 1
  have hline_mem : ∀ (k : Fin n) (P : Point),
      P ∈ line_of k ↔ (k.val : ℝ) * P 0 - ((k.val : ℝ) ^ 2 + M) * P 1 = 1 := by
    intro k P
    rw [mem_mkLine_iff, inner_pt]
    change (k.val : ℝ) * P 0 + -((k.val : ℝ) ^ 2 + M) * P 1 = 1 ↔ _
    constructor <;> intro h <;> linarith
  have hM_gt : ∀ i j : Fin n, 0 < M - (i.val : ℝ) * (j.val : ℝ) := by
    intro i j
    have hi : (i.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.isLt
    have hj : (j.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    dsimp [M]
    nlinarith
  have hdet_ne : ∀ i j : Fin n, i ≠ j →
      v_of i 0 * v_of j 1 - v_of i 1 * v_of j 0 ≠ 0 := by
    intro i j hij
    change (i.val : ℝ) * -((j.val : ℝ) ^ 2 + M) - -((i.val : ℝ) ^ 2 + M) * (j.val : ℝ) ≠ 0
    have hfac : (i.val : ℝ) * -((j.val : ℝ) ^ 2 + M) - -((i.val : ℝ) ^ 2 + M) * (j.val : ℝ) =
        ((j.val : ℝ) - (i.val : ℝ)) * (M - (i.val : ℝ) * (j.val : ℝ)) := by ring
    rw [hfac]
    have hdiff : (j.val : ℝ) - (i.val : ℝ) ≠ 0 := by
      intro h
      apply hij
      exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp h).symm)
    exact mul_ne_zero hdiff (ne_of_gt (hM_gt i j))
  have hline_inj : Function.Injective line_of := by
    intro i j hij
    by_contra hne
    have hpar : (line_of i).1 ∥ (line_of j).1 := by rw [hij]
    have hd_i : (line_of i).1.direction = Submodule.span ℝ {rot90 (v_of i)} :=
      AffineSubspace.direction_mk' _ _
    have hd_j : (line_of j).1.direction = Submodule.span ℝ {rot90 (v_of j)} :=
      AffineSubspace.direction_mk' _ _
    exact hdet_ne i j hne ((line_parallel_iff_det_zero (hv_ne i) (hv_ne j) hd_i hd_j).mp hpar)
  -- Explicit intersection point of line_of i and line_of j
  let X_of : Fin n → Fin n → Point := fun i j =>
    let D := M - (i.val : ℝ) * (j.val : ℝ)
    WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![(-(i.val : ℝ) - (j.val : ℝ)) / D, -1 / D]
  have hinner_X : ∀ i j k : Fin n,
      inner ℝ (v_of k) (X_of i j) - 1 =
        (((k.val : ℝ) - (i.val : ℝ)) * ((k.val : ℝ) - (j.val : ℝ))) /
          (M - (i.val : ℝ) * (j.val : ℝ)) := by
    intro i j k
    rw [inner_pt]
    change (k.val : ℝ) * ((-(i.val : ℝ) - (j.val : ℝ)) / (M - (i.val : ℝ) * (j.val : ℝ))) +
      -((k.val : ℝ) ^ 2 + M) * (-1 / (M - (i.val : ℝ) * (j.val : ℝ))) - 1 = _
    have hD : M - (i.val : ℝ) * (j.val : ℝ) ≠ 0 := ne_of_gt (hM_gt i j)
    field_simp
    ring
  have hX_mem : ∀ i j k : Fin n, X_of i j ∈ line_of k ↔ k = i ∨ k = j := by
    intro i j k
    rw [mem_mkLine_iff, ← sub_eq_zero, hinner_X, div_eq_zero_iff]
    have hD : M - (i.val : ℝ) * (j.val : ℝ) ≠ 0 := ne_of_gt (hM_gt i j)
    simp only [hD, or_false, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.ext (Nat.cast_injective h))
      · exact Or.inr (Fin.ext (Nat.cast_injective h))
    · rintro (rfl | rfl) <;> simp
  let lines : Set Line := Set.range line_of
  let O : Point := 0
  refine ⟨lines, O, ?_, ?_, ?_, ?_⟩
  · dsimp only [lines]
    rw [← Set.image_univ, hline_inj.injOn.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  · -- GeneralPosition
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hpar
      have hij : i ≠ j := fun h => hne (congr_arg line_of h)
      have hd_i : (line_of i).1.direction = Submodule.span ℝ {rot90 (v_of i)} :=
        AffineSubspace.direction_mk' _ _
      have hd_j : (line_of j).1.direction = Submodule.span ℝ {rot90 (v_of j)} :=
        AffineSubspace.direction_mk' _ _
      exact hdet_ne i j hij ((line_parallel_iff_det_zero (hv_ne i) (hv_ne j) hd_i hd_j).mp hpar)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ h12 h13 h23
      ext X
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro ⟨hXi, hXj⟩ hXk
      have hij : i ≠ j := fun h => h12 (congr_arg line_of h)
      have hik : i ≠ k := fun h => h13 (congr_arg line_of h)
      have hjk : j ≠ k := fun h => h23 (congr_arg line_of h)
      have hnp : ¬ (line_of i).1 ∥ (line_of j).1 := by
        intro hpar
        have hd_i : (line_of i).1.direction = Submodule.span ℝ {rot90 (v_of i)} :=
          AffineSubspace.direction_mk' _ _
        have hd_j : (line_of j).1.direction = Submodule.span ℝ {rot90 (v_of j)} :=
          AffineSubspace.direction_mk' _ _
        exact hdet_ne i j hij ((line_parallel_iff_det_zero (hv_ne i) (hv_ne j) hd_i hd_j).mp hpar)
      obtain ⟨Y, _, huniq⟩ := lines_nonparallel_unique_inter hnp
      have hXeq : X = X_of i j := by
        have h1 := huniq X ⟨hXi, hXj⟩
        have h2 := huniq (X_of i j) ⟨(hX_mem i j i).mpr (Or.inl rfl), (hX_mem i j j).mpr (Or.inr rfl)⟩
        exact h1.trans h2.symm
      rw [hXeq] at hXk
      rcases (hX_mem i j k).mp hXk with rfl | rfl
      · exact hik rfl
      · exact hjk rfl
  · -- O.avoids lines
    rintro _ ⟨k, rfl⟩ hmem
    rw [mem_mkLine_iff] at hmem
    simp [O] at hmem
  · -- Exact count of red intersections
    -- First characterize intersections lines
    have hX_unique : ∀ i j : Fin n, i ≠ j → ∀ X : Point,
        X ∈ line_of i ∧ X ∈ line_of j → X = X_of i j := by
      intro i j hij X hX
      have hnp : ¬ (line_of i).1 ∥ (line_of j).1 := by
        intro hpar
        have hd_i : (line_of i).1.direction = Submodule.span ℝ {rot90 (v_of i)} :=
          AffineSubspace.direction_mk' _ _
        have hd_j : (line_of j).1.direction = Submodule.span ℝ {rot90 (v_of j)} :=
          AffineSubspace.direction_mk' _ _
        exact hdet_ne i j hij ((line_parallel_iff_det_zero (hv_ne i) (hv_ne j) hd_i hd_j).mp hpar)
      obtain ⟨Y, _, huniq⟩ := lines_nonparallel_unique_inter hnp
      exact (huniq X hX).trans (huniq (X_of i j) ⟨(hX_mem i j i).mpr (Or.inl rfl), (hX_mem i j j).mpr (Or.inr rfl)⟩).symm
    -- Red condition for X_of i j with i < j
    have hred_iff : ∀ i j : Fin n, i.val < j.val →
        (X_of i j ∈ redPoints lines p O ↔ i.val + (n - 1 - j.val) ≤ p) := by
      intro i j hij
      have hcross_iff : ∀ k : Fin n,
          (∃ inter : Point, Sbtw ℝ O inter (X_of i j) ∧ inter ∈ line_of k) ↔
            k.val < i.val ∨ j.val < k.val := by
        intro k
        have hO_k : O ∉ line_of k := by
          rw [mem_mkLine_iff]; simp [O]
        rw [exists_sbtw_mem_line_iff (mem_mkLine_iff (hv_ne k) 1) hO_k]
        simp only [O, inner_zero_right, zero_sub, neg_mul, one_mul, neg_lt_zero]
        rw [hinner_X, div_pos_iff_of_pos_right (hM_gt i j)]
        constructor
        · intro h
          by_contra hnot
          push_neg at hnot
          have h1 : (i.val : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr hnot.1
          have h2 : (k.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hnot.2
          nlinarith
        · rintro (h | h)
          · have h1 : (k.val : ℝ) < (i.val : ℝ) := Nat.cast_lt.mpr h
            have h2 : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
            nlinarith
          · have h1 : (j.val : ℝ) < (k.val : ℝ) := Nat.cast_lt.mpr h
            have h2 : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
            nlinarith
      let Kfin : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < i.val ∨ j.val < k.val)
      have hset_eq : {l ∈ lines | ∃ inter : Point, Sbtw ℝ O inter (X_of i j) ∧ inter ∈ l} =
          ((Kfin.image line_of : Finset Line) : Set Line) := by
        ext l
        simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image, Kfin, Finset.mem_filter,
          Finset.mem_univ, true_and, lines, Set.mem_range]
        constructor
        · rintro ⟨⟨k, rfl⟩, hc⟩
          exact ⟨k, (hcross_iff k).mp hc, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨⟨k, rfl⟩, (hcross_iff k).mpr hk⟩
      have hK_card : Kfin.card = i.val + (n - 1 - j.val) := by
        let K1 : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < i.val)
        let K2 : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => j.val < k.val)
        have hdisj : Disjoint K1 K2 := by
          rw [Finset.disjoint_left]
          intro k h1 h2
          simp only [K1, K2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
        have hu : Kfin = K1 ∪ K2 := by
          ext k; simp [Kfin, K1, K2]
        have hc1 : K1.card = i.val := by
          have hbij : K1.image Fin.val = Finset.range i.val := by
            ext m
            simp only [Finset.mem_image, K1, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact hk
            · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
          rw [← Finset.card_range i.val, ← hbij, Finset.card_image_of_injective _ Fin.val_injective]
        have hc2 : K2.card = n - 1 - j.val := by
          have hbij : K2.image Fin.val = Finset.Ioo j.val n := by
            ext m
            simp only [Finset.mem_image, K2, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Ioo]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact ⟨hk, k.isLt⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨m, h2⟩, h1, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ioo]
          omega
        rw [hu, Finset.card_union_of_disjoint hdisj, hc1, hc2]
      change {l ∈ lines | ∃ inter : Point, Sbtw ℝ O inter (X_of i j) ∧ inter ∈ l}.encard ≤ p ↔ _
      rw [hset_eq, Set.encard_coe_eq_coe_finsetCard,
        Finset.card_image_of_injective _ hline_inj, hK_card, Nat.cast_le]
    -- Biject red intersections with {(a, b) ∈ range (p+1) ×ˢ range (p+1) | a + b ≤ p}
    let Pset : Finset (ℕ × ℕ) :=
      (Finset.range (p + 1) ×ˢ Finset.range (p + 1)).filter (fun ab => ab.1 + ab.2 ≤ p)
    let toPt : ℕ × ℕ → Point := fun ab =>
      if h : ab.1 < n ∧ n - 1 - ab.2 < n then
        X_of ⟨ab.1, h.1⟩ ⟨n - 1 - ab.2, h.2⟩
      else 0
    have hP_valid : ∀ ab ∈ Pset, ab.1 < n ∧ n - 1 - ab.2 < n ∧ ab.1 < n - 1 - ab.2 := by
      intro ab hab
      simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      omega
    have hset_red : intersections lines ∩ redPoints lines p O =
        ((Pset.image toPt : Finset Point) : Set Point) := by
      ext X
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hne, hXi, hXj⟩, hred⟩
        have hij : i ≠ j := fun h => hne (congr_arg line_of h)
        -- WLOG i < j
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have hXeq : X = X_of i j := hX_unique i j hij X ⟨hXi, hXj⟩
          rw [hXeq] at hred
          have hle : i.val + (n - 1 - j.val) ≤ p := (hred_iff i j hlt).mp hred
          refine ⟨(i.val, n - 1 - j.val), ?_, ?_⟩
          · simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
          · have hval : i.val < n ∧ n - 1 - (n - 1 - j.val) < n := by have := j.isLt; omega
            simp only [toPt, hval, and_self, ↓reduceDIte]
            have hj_eq : (⟨n - 1 - (n - 1 - j.val), hval.2⟩ : Fin n) = j := by
              ext; dsimp; have := j.isLt; omega
            rw [hj_eq]; exact hXeq.symm
        · have hXeq : X = X_of j i := hX_unique j i hij.symm X ⟨hXj, hXi⟩
          rw [hXeq] at hred
          have hle : j.val + (n - 1 - i.val) ≤ p := (hred_iff j i hgt).mp hred
          refine ⟨(j.val, n - 1 - i.val), ?_, ?_⟩
          · simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
          · have hval : j.val < n ∧ n - 1 - (n - 1 - i.val) < n := by have := i.isLt; omega
            simp only [toPt, hval, and_self, ↓reduceDIte]
            have hi_eq : (⟨n - 1 - (n - 1 - i.val), hval.2⟩ : Fin n) = i := by
              ext; dsimp; have := i.isLt; omega
            rw [hi_eq]; exact hXeq.symm
      · rintro ⟨ab, hab, rfl⟩
        obtain ⟨h1, h2, hlt⟩ := hP_valid ab hab
        have hcond : ab.1 < n ∧ n - 1 - ab.2 < n := ⟨h1, h2⟩
        simp only [toPt, hcond, and_self, ↓reduceDIte]
        let i : Fin n := ⟨ab.1, h1⟩
        let j : Fin n := ⟨n - 1 - ab.2, h2⟩
        have hij : i ≠ j := by
          intro h
          have := congr_arg Fin.val h
          dsimp [i, j] at this
          omega
        refine ⟨⟨line_of i, ⟨i, rfl⟩, line_of j, ⟨j, rfl⟩, fun h => hij (hline_inj h),
          (hX_mem i j i).mpr (Or.inl rfl), (hX_mem i j j).mpr (Or.inr rfl)⟩, ?_⟩
        rw [hred_iff i j hlt]
        simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        dsimp [i, j]
        omega
    have htoPt_inj : Set.InjOn toPt (Pset : Set (ℕ × ℕ)) := by
      intro ab1 h1 ab2 h2 heq
      obtain ⟨h1a, h1b, h1lt⟩ := hP_valid ab1 h1
      obtain ⟨h2a, h2b, h2lt⟩ := hP_valid ab2 h2
      simp only [toPt, h1a, h1b, h2a, h2b, and_self, ↓reduceDIte] at heq
      let i1 : Fin n := ⟨ab1.1, h1a⟩
      let j1 : Fin n := ⟨n - 1 - ab1.2, h1b⟩
      let i2 : Fin n := ⟨ab2.1, h2a⟩
      let j2 : Fin n := ⟨n - 1 - ab2.2, h2b⟩
      have hi1_mem : X_of i2 j2 ∈ line_of i1 := by
        rw [← heq]; exact (hX_mem i1 j1 i1).mpr (Or.inl rfl)
      have hj1_mem : X_of i2 j2 ∈ line_of j1 := by
        rw [← heq]; exact (hX_mem i1 j1 j1).mpr (Or.inr rfl)
      have hci := (hX_mem i2 j2 i1).mp hi1_mem
      have hcj := (hX_mem i2 j2 j1).mp hj1_mem
      have hvals : i1.val = i2.val ∧ j1.val = j2.val := by
        rcases hci with h | h <;> rcases hcj with h' | h'
        · have : i1.val = j1.val := by rw [h, h']
          dsimp [i1, j1] at this; omega
        · exact ⟨congr_arg Fin.val h, congr_arg Fin.val h'⟩
        · have hi := congr_arg Fin.val h
          have hj := congr_arg Fin.val h'
          dsimp [i1, j1, i2, j2] at hi hj; omega
        · have : i1.val = j1.val := by rw [h, h']
          dsimp [i1, j1] at this; omega
      dsimp [i1, j1, i2, j2] at hvals
      ext
      · exact hvals.1
      · rw [Finset.mem_coe] at h1 h2
        simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
        omega
    rw [hset_red, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injOn htoPt_inj, card_pairs_sum_le]

end Helpers

theorem PBBasic029 (p n : ℕ) (le : p+2 ≤ n) :
  minRed p n = (p+1) * (p+2) / 2 := by
  unfold minRed
  obtain ⟨lines₀, O₀, hn₀, hg₀, hO₀, hcard₀⟩ := pbbasic029_upper p n le
  have hmem : (p + 1) * (p + 2) / 2 ∈ {
    x : ℕ | ∃ (lines : Set Line) (_ : lines.encard = n) (_ : GeneralPosition lines)
      (O : Point) (_ : O.avoids lines), (intersections lines ∩ redPoints lines p O).encard = x
  } := ⟨lines₀, hn₀, hg₀, O₀, hO₀, hcard₀⟩
  have hle : sInf {
    x : ℕ | ∃ (lines : Set Line) (_ : lines.encard = n) (_ : GeneralPosition lines)
      (O : Point) (_ : O.avoids lines), (intersections lines ∩ redPoints lines p O).encard = x
  } ≤ (p + 1) * (p + 2) / 2 := Nat.sInf_le hmem
  have hge : (p + 1) * (p + 2) / 2 ≤ sInf {
    x : ℕ | ∃ (lines : Set Line) (_ : lines.encard = n) (_ : GeneralPosition lines)
      (O : Point) (_ : O.avoids lines), (intersections lines ∩ redPoints lines p O).encard = x
  } := by
    refine le_csInf ⟨_, hmem⟩ ?_
    rintro m ⟨lines, hn, hg, O, hO, hm⟩
    have hlow := pbbasic029_lower p n le lines hn hg O hO
    rw [hm] at hlow
    exact Nat.cast_le.mp hlow
  exact le_antisymm hle hge
