import Mathlib

/--
Set $f:G\to H$ is a homomorphism between two groups.
If the range of $f$ has $n$ elements, then $x^{n} \in \operatorname{Ker} f$ for every $x \in G$.
-/
theorem pow_mem_ker_of_card_eq {G H : Type*} [Group G] [Group H] (f : G →* H) (n : ℕ)
    (h : Nat.card f.range = n) : ∀ g : G, (g ^ n) ∈ f.ker := by
  intro g
  rw [MonoidHom.mem_ker, map_pow]
  have hdvd : orderOf (f.rangeRestrict g) ∣ n := by
    rw [← h]
    exact orderOf_dvd_natCard (f.rangeRestrict g)
  have hpow : (f.rangeRestrict g) ^ n = 1 := by
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  have := congrArg Subtype.val hpow
  simpa using this
