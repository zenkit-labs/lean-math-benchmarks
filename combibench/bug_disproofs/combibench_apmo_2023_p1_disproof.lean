import Mathlib

structure Square where
  (pos : ℝ × ℝ)
  (side_length : ℕ)

noncomputable def Square.vertices (s: Square) : Finset (ℝ × ℝ) :=
  let x := s.pos.1; let y := s.pos.2; let n : ℝ := s.side_length;
  {(x, y), (x + n, y), (x, y + n), (x + n, y + n)}

def Square.occupy (s : Square) : Set (ℝ × ℝ) :=
  let x := s.pos.1; let y := s.pos.2; let n : ℝ := s.side_length;
  {p | x ≤ p.1 ∧ p.1 ≤ x + n ∧ y ≤ p.2 ∧ p.2 ≤ y + n}

def touches_only_vertices (s1: Square) (s2: Square): Prop :=
  ∀ p ∈ s1.occupy ∩ s2.occupy, p ∈ s1.vertices ∧ p ∈ s2.vertices

/--
Formal Lean disproof showing that the formalized statement of `apmo_2023_p1` is false
for every `n ≥ 5` (in fact for every `n ≥ 4`), because `touches_only_vertices` is vacuously
true for disjoint squares and the second conjunct counts squares satisfying `touches_only_vertices`
rather than squares that actually intersect/touch.
-/
theorem apmo_2023_p1_disproof (n : ℕ) (h_n : n ≥ 5) :
    ¬ (∃ position : Fin n → ℝ × ℝ,
      (∀ n1 n2 : Fin n, n1 ≠ n2 → touches_only_vertices ⟨position n1, n1 + 1⟩ ⟨position n2, n2 + 1⟩) ∧
      ∀ m : Fin n, {S | ∃ i, S = ⟨position i, i + 1⟩ ∧ touches_only_vertices ⟨position m, m + 1⟩ S}.ncard = 2) := by
  rintro ⟨position, h1, h2⟩
  let m : Fin n := ⟨0, by omega⟩
  let f : Fin n → Square := fun i => ⟨position i, i.val + 1⟩
  let T : Set Square := {S | ∃ i : Fin n, S = f i ∧ touches_only_vertices (f m) S}
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hsl := congrArg Square.side_length hij
    dsimp [f] at hsl
    exact Fin.ext (by omega)
  have hT_fin : T.Finite := by
    refine (Set.finite_range f).subset ?_
    rintro S ⟨i, rfl, _⟩
    exact ⟨i, rfl⟩
  let U : Finset (Fin n) := Finset.univ.erase m
  have hsub : f '' (U : Set (Fin n)) ⊆ T := by
    rintro S ⟨i, hi, rfl⟩
    have him : m ≠ i := (Finset.mem_erase.mp hi).1.symm
    exact ⟨i, rfl, h1 m i him⟩
  have hcard_le : (f '' (U : Set (Fin n))).ncard ≤ T.ncard := Set.ncard_le_ncard hsub hT_fin
  rw [Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset] at hcard_le
  have hUcard : U.card = n - 1 := by
    simp [U]
  have hTm : T.ncard = 2 := h2 m
  omega

#print axioms apmo_2023_p1_disproof
