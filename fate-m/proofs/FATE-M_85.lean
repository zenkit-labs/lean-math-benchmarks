import Mathlib

open Classical

/--
If $H$ and $K$ are subgroups of a group $G$ and if $|H|$ and $|K|$ are relatively prime,
prove that $H \cap K=\{1\}$.
-/
theorem inf_eq_bot_of_card_coprime {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (K : Subgroup G)
    (h : Nat.Coprime (Fintype.card H) (Fintype.card K)) : H ⊓ K = ⊥ := by
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_bot]
  constructor
  · rintro ⟨hxH, hxK⟩
    let a : H := ⟨x, hxH⟩
    let b : K := ⟨x, hxK⟩
    have hordH : orderOf x ∣ Fintype.card H := by
      have hxa : orderOf x ∣ orderOf a := by
        rw [orderOf_dvd_iff_pow_eq_one]
        simpa [a] using congrArg (fun y : H => (y : G)) (pow_orderOf_eq_one a)
      have ha : orderOf a ∣ Fintype.card H := orderOf_dvd_card
      exact dvd_trans hxa ha
    have hordK : orderOf x ∣ Fintype.card K := by
      have hxb : orderOf x ∣ orderOf b := by
        rw [orderOf_dvd_iff_pow_eq_one]
        simpa [b] using congrArg (fun y : K => (y : G)) (pow_orderOf_eq_one b)
      have hb : orderOf b ∣ Fintype.card K := orderOf_dvd_card
      exact dvd_trans hxb hb
    have hdvd : orderOf x ∣ 1 := by
      have hg := Nat.dvd_gcd hordH hordK
      rwa [h.gcd_eq_one] at hg
    have hord : orderOf x = 1 := Nat.dvd_one.mp hdvd
    exact orderOf_eq_one_iff.mp hord
  · intro hx
    subst hx
    exact ⟨H.one_mem, K.one_mem⟩
