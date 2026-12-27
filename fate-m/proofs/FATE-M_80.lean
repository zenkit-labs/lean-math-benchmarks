import Mathlib

/--
Show that an $r$-cycle is an even permutation if and only if $r$ is odd.
-/
theorem isCycle_sign_one_iff_odd {α : Type*} [Fintype α] [DecidableEq α] (r : ℕ) {σ : Equiv.Perm α}
    (h1 : σ.IsCycle) (h2 : σ.support.card = r) : Equiv.Perm.sign σ = 1 ↔ Odd (r) := by
  rw [h1.sign, h2]
  rw [Units.ext_iff]
  have hval : ((-(-1 : ℤˣ) ^ r : ℤˣ)).val = -((-1 : ℤ) ^ r) := by simp
  rw [hval]
  constructor
  · intro h
    by_contra hnot
    have hev : Even r := Nat.not_odd_iff_even.mp hnot
    have hp : (-1 : ℤ) ^ r = 1 := hev.neg_one_pow
    rw [hp] at h
    norm_num at h
  · intro ho
    rcases ho with ⟨k, rfl⟩
    have h2k : (-1 : ℤ) ^ (2 * k) = 1 := by
      apply Even.neg_one_pow
      exact ⟨k, by ring⟩
    rw [pow_succ, h2k]
    norm_num
