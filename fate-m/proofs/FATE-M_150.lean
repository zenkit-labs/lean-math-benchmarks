import Mathlib

/--
Show that $m \mathbb{Z}$ is a subgroup of $n \mathbb{Z}$ if and only if $n$ divides $m$.
-/
theorem zmultiples_le_iff_dvd (m n : ℤ) :
    (AddSubgroup.zmultiples m : Set ℤ) ≤ AddSubgroup.zmultiples n ↔ n ∣ m := by
  constructor
  · intro h
    exact Int.mem_zmultiples_iff.mp (h (Int.mem_zmultiples_iff.mpr (dvd_refl m)))
  · intro h x hx
    exact Int.mem_zmultiples_iff.mpr (dvd_trans h (Int.mem_zmultiples_iff.mp hx))
