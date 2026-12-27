import Mathlib

open List Lex

/-- Formal disproof of `combibench::brualdi_ch4_35`:
The statement used reflexive `(· ≤ ·)` instead of strict `(· < ·)` inside `List.Lex`.
At `r = 1, n = 1, M = 1`, `A 0 = {0}` has `List.Lex (· ≤ ·) [0] [0]` true (since `0 ≤ 0`),
while its complement `(A 0)ᶜ = ∅` gives `List.Lex (· ≤ ·) [] []`, which is false. -/
theorem brualdi_ch4_35_disproof :
    ¬ (∀ (r n M : ℕ) (_ : M = ((@Finset.univ (Fin n)).powersetCard r).card)
      (A : Fin M → (Finset.powersetCard r (@Finset.univ (Fin n) _))),
      ∀ i j, (List.Lex (fun x1 x2 : Fin n => x1 ≤ x2)
        (Finset.sort (· ≤ ·) (A i)) (Finset.sort (· ≤ ·) (A j))) →
        (List.Lex (fun x1 x2 : Fin n => x1 ≤ x2)
        (Finset.sort (· ≤ ·) (A j)ᶜ) (Finset.sort (· ≤ ·) (A i)ᶜ))) := by
  intro h
  have hM : (1 : ℕ) = ((@Finset.univ (Fin 1)).powersetCard 1).card := by decide
  have hmem : ({(0 : Fin 1)} : Finset (Fin 1)) ∈ (@Finset.univ (Fin 1)).powersetCard 1 := by decide
  let A : Fin 1 → Finset.powersetCard 1 (@Finset.univ (Fin 1) _) := fun _ => ⟨{0}, hmem⟩
  have hs : Finset.sort (· ≤ ·) (A 0 : Finset (Fin 1)) = [0] := by
    change Finset.sort (· ≤ ·) ({(0 : Fin 1)} : Finset (Fin 1)) = [0]
    simp
  have hlex : List.Lex (fun x1 x2 : Fin 1 => x1 ≤ x2)
      (Finset.sort (· ≤ ·) (A 0)) (Finset.sort (· ≤ ·) (A 0)) := by
    rw [hs]
    exact List.Lex.rel (le_refl 0)
  have hres := h 1 1 1 hM A 0 0 hlex
  have hsc : Finset.sort (· ≤ ·) ((A 0 : Finset (Fin 1))ᶜ) = [] := by
    have hcomp : ((A 0 : Finset (Fin 1))ᶜ) = ∅ := by
      ext x; fin_cases x; simp [A]
    rw [hcomp]; simp
  rw [hsc] at hres
  cases hres

#print axioms brualdi_ch4_35_disproof
