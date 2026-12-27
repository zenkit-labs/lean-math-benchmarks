import Mathlib

/--
Let $A \subseteq B$ where $A$ and $B$ are integral domains. Prove: $A$ has characteristic
$\mathrm{p}$ iff $B$ has characteristic $\mathrm{p}$.
-/
theorem ringChar_eq_prime_iff [CommRing B] [IsDomain B] (A : Subring B) : (ringChar B = p) ↔ (ringChar A = p) := by
  have h : ringChar A = ringChar B := by
    apply Nat.dvd_antisymm
    · have hB : ((ringChar B : ℕ) : B) = 0 :=
        (ringChar.spec (R := B) (ringChar B)).2 dvd_rfl
      have hA : ((ringChar B : ℕ) : A) = 0 := by
        apply Subtype.ext
        simpa using hB
      exact (ringChar.spec (R := A) (ringChar B)).1 hA
    · have hA : ((ringChar A : ℕ) : A) = 0 :=
        (ringChar.spec (R := A) (ringChar A)).2 dvd_rfl
      have hB : ((ringChar A : ℕ) : B) = 0 := by
        have h := congrArg Subtype.val hA
        change ((ringChar A : ℕ) : B) = 0 at h
        exact h
      exact (ringChar.spec (R := B) (ringChar A)).1 hB
  rw [h]
