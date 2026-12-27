import Mathlib

/--
Let $R$ be a commutative ring with identity, and let $P_1, \dots, P_m$ be prime ideals of $R$.
If $A$ is an ideal of $R$ such that
\[ A \subseteq P_1 \cup \cdots \cup P_m, \]
then there exists some $i$ ($1 \leq i \leq m$) for which $A \subseteq P_i$.
-/
theorem primeAvoidance {R : Type} [CommRing R] (A : Ideal R) (m : ℕ)
    (P : Fin (m + 1) → Ideal R)
    (pp : ∀ i : Fin (m + 1), (P i).IsPrime)
    (hA : A.carrier ⊆ ⋃ (i : Fin (m + 1)), P i) :
    ∃ i : Fin (m + 1), A.carrier ⊆ P i := by
  have hmem :
      (A : Set R) ⊆
        ⋃ i ∈ (↑(Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))),
          (P i : Set R) := by
    simpa using hA
  have h := (Ideal.subset_union_prime (s := (Finset.univ : Finset (Fin (m + 1))))
    (f := P) (0 : Fin (m + 1)) (0 : Fin (m + 1))
    (by intro i _ _ _; exact pp i) (I := A)).mp hmem
  rcases h with ⟨i, -, hi⟩
  exact ⟨i, hi⟩
