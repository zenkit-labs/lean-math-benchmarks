import Mathlib

/--
Let $G$ be a group of order 4. Prove that $G$ must be abelian.
-/
theorem commutative_of_card_eq_four {G : Type*} [Group G] [Fintype G] (h : Fintype.card G = 4) :
    ∀ a b : G, a * b = b * a := by
  by_cases h4 : ∃ g : G, orderOf g = 4
  · rcases h4 with ⟨g, hg⟩
    let f : Fin 4 → G := fun k => g ^ k.val
    have hf : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      by_contra hne
      wlog hlt : i.val < j.val generalizing i j
      · exact this hij.symm (Ne.symm hne) (by omega)
      dsimp only [f] at hij
      have hpow : g ^ (j.val - i.val) = 1 := by
        have h1 : g ^ (j.val - i.val) * g ^ i.val = g ^ j.val := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have h2 : g ^ (j.val - i.val) * g ^ i.val = 1 * g ^ i.val := by
          rw [h1, ← hij, one_mul]
        exact mul_right_cancel h2
      have hdvd : orderOf g ∣ j.val - i.val := orderOf_dvd_of_pow_eq_one hpow
      rw [hg] at hdvd
      have hle : 4 ≤ j.val - i.val := Nat.le_of_dvd (by omega) hdvd
      omega
    have hsurj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp [h]⟩).2
    intro a b
    obtain ⟨i, rfl⟩ := hsurj a
    obtain ⟨j, rfl⟩ := hsurj b
    dsimp only [f]
    rw [← pow_add, add_comm, pow_add]
  · have hexp : ∀ x : G, x ^ 2 = 1 := by
      intro x
      have hdvd : orderOf x ∣ 4 := by
        simpa [h] using (orderOf_dvd_card (x := x))
      have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      have hpos : 0 < orderOf x := orderOf_pos x
      match hox : orderOf x with
      | 0 => omega
      | 1 =>
        have hx1 : x = 1 := by simpa [hox] using (pow_orderOf_eq_one x)
        simp [hx1]
      | 2 => simpa [hox] using (pow_orderOf_eq_one x)
      | 3 =>
        rw [hox] at hdvd
        norm_num at hdvd
      | 4 => exact (h4 ⟨x, hox⟩).elim
      | n + 5 => omega
    have hinv : ∀ x : G, x⁻¹ = x := by
      intro x
      calc
        x⁻¹ = x⁻¹ * 1 := (mul_one x⁻¹).symm
        _ = x⁻¹ * (x * x) := by rw [← pow_two, hexp x]
        _ = (x⁻¹ * x) * x := (mul_assoc _ _ _).symm
        _ = 1 * x := by rw [inv_mul_cancel]
        _ = x := one_mul x
    intro a b
    calc
      a * b = (a * b)⁻¹ := (hinv (a * b)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv a, hinv b]
