import Mathlib

open IntermediateField
/--Show that there is at most one extension \( F(\alpha) \) of a field \( F \) such that \( \alpha^4
\in F \), \( \alpha^2 \notin F \), and \( F(\alpha) = F(\alpha^2) \).-/
theorem exists_eq_adjoin_and_pow_four_mem_bot_and_not_pow_two_mem_bot (F : Type) [Field F] :
    Subsingleton {M : IntermediateField F (AlgebraicClosure F) //
    ∃ α : AlgebraicClosure F, M = F⟮α⟯ ∧ α ^ 4 ∈ (⊥ : IntermediateField F (AlgebraicClosure F)) ∧
    ¬ α ^ 2 ∈ (⊥ : IntermediateField F (AlgebraicClosure F)) ∧ F⟮α⟯ = F⟮α ^ 2⟯} := by
  let E := AlgebraicClosure F
  have key : ∀ (M : IntermediateField F E),
      (∃ α : E, M = F⟮α⟯ ∧ α ^ 4 ∈ (⊥ : IntermediateField F E) ∧
        ¬ α ^ 2 ∈ (⊥ : IntermediateField F E) ∧ F⟮α⟯ = F⟮α ^ 2⟯) →
      ∃ i : E, i ^ 2 = -1 ∧ M = F⟮i⟯ := by
    rintro M ⟨α, rfl, hα4, hα2, hEq⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hα4
    set u : E := α ^ 2 with hu_def
    have hu2 : u ^ 2 = algebraMap F E c := by
      calc u ^ 2 = α ^ 4 := by rw [hu_def]; ring
        _ = algebraMap F E c := hc.symm
    let S : IntermediateField F E :=
      { carrier := {x : E | ∃ a b : F, x = algebraMap F E a + algebraMap F E b * u}
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ * a₂ + b₁ * b₂ * c, a₁ * b₂ + b₁ * a₂, ?_⟩
          have : (algebraMap F E a₁ + algebraMap F E b₁ * u) *
              (algebraMap F E a₂ + algebraMap F E b₂ * u) =
              algebraMap F E a₁ * algebraMap F E a₂ +
              algebraMap F E b₁ * algebraMap F E b₂ * u ^ 2 +
              (algebraMap F E a₁ * algebraMap F E b₂ + algebraMap F E b₁ * algebraMap F E a₂) * u := by
            ring
          rw [this, hu2]
          simp only [map_add, map_mul]
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
          simp only [map_add]
          ring
        algebraMap_mem' := fun a => ⟨a, 0, by simp⟩
        inv_mem' := by
          rintro x ⟨a, b, rfl⟩
          by_cases h0 : algebraMap F E a + algebraMap F E b * u = 0
          · rw [h0, inv_zero]
            exact ⟨0, 0, by simp⟩
          · have hd : a ^ 2 - b ^ 2 * c ≠ 0 := by
              intro h
              by_cases hb : b = 0
              · rw [hb] at h h0
                simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, sq_eq_zero_iff] at h
                rw [h] at h0
                simp at h0
              · have hu_sq : (u - algebraMap F E (a / b)) * (u + algebraMap F E (a / b)) = 0 := by
                  have h1 : (a / b) ^ 2 = c := by
                    field_simp [hb]
                    linear_combination h
                  calc (u - algebraMap F E (a / b)) * (u + algebraMap F E (a / b))
                      = u ^ 2 - (algebraMap F E (a / b)) ^ 2 := by ring
                    _ = algebraMap F E c - algebraMap F E ((a / b) ^ 2) := by rw [hu2, map_pow]
                    _ = 0 := by rw [h1, sub_self]
                rcases mul_eq_zero.mp hu_sq with h1 | h1
                · apply hα2
                  rw [IntermediateField.mem_bot]
                  exact ⟨a / b, (sub_eq_zero.mp h1).symm⟩
                · apply hα2
                  rw [IntermediateField.mem_bot]
                  exact ⟨-(a / b), by rw [map_neg]; linear_combination -h1⟩
            refine ⟨a / (a ^ 2 - b ^ 2 * c), -b / (a ^ 2 - b ^ 2 * c), ?_⟩
            apply inv_eq_of_mul_eq_one_right
            have hd' : algebraMap F E (a ^ 2 - b ^ 2 * c) ≠ 0 := by
              intro h
              exact hd ((map_eq_zero (algebraMap F E)).mp h)
            calc (algebraMap F E a + algebraMap F E b * u) *
                  (algebraMap F E (a / (a ^ 2 - b ^ 2 * c)) +
                    algebraMap F E (-b / (a ^ 2 - b ^ 2 * c)) * u)
                = (algebraMap F E a ^ 2 - algebraMap F E b ^ 2 * u ^ 2) /
                    algebraMap F E (a ^ 2 - b ^ 2 * c) := by
                  simp only [map_div₀, map_neg]
                  field_simp [hd']
                  ring
              _ = algebraMap F E (a ^ 2 - b ^ 2 * c) / algebraMap F E (a ^ 2 - b ^ 2 * c) := by
                  rw [hu2]
                  simp only [map_sub, map_pow, map_mul]
              _ = 1 := div_self hd' }
    have hle : F⟮u⟯ ≤ S := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨0, 1, by simp⟩
    have hα_mem : α ∈ S := hle (hEq ▸ IntermediateField.mem_adjoin_simple_self F α)
    obtain ⟨a, b, hα_eq⟩ := hα_mem
    have hsq : u = algebraMap F E (a ^ 2 + b ^ 2 * c) + algebraMap F E (2 * a * b) * u := by
      calc u = α ^ 2 := rfl
        _ = (algebraMap F E a + algebraMap F E b * u) ^ 2 := by rw [hα_eq]
        _ = algebraMap F E a ^ 2 + algebraMap F E b ^ 2 * u ^ 2 +
              2 * algebraMap F E a * algebraMap F E b * u := by ring
        _ = algebraMap F E (a ^ 2 + b ^ 2 * c) + algebraMap F E (2 * a * b) * u := by
              rw [hu2]
              simp only [map_add, map_mul, map_pow, map_ofNat]
    have h2ab : 2 * a * b = 1 := by
      by_contra hne
      have h1 : 1 - 2 * a * b ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have h1' : algebraMap F E (1 - 2 * a * b) ≠ 0 := fun h => h1 ((map_eq_zero _).mp h)
      apply hα2
      rw [IntermediateField.mem_bot]
      refine ⟨(a ^ 2 + b ^ 2 * c) / (1 - 2 * a * b), ?_⟩
      rw [map_div₀, div_eq_iff h1', map_sub, map_one]
      linear_combination -hsq
    have habc : a ^ 2 + b ^ 2 * c = 0 := by
      have : algebraMap F E (a ^ 2 + b ^ 2 * c) = 0 := by
        rw [h2ab, map_one, one_mul] at hsq
        linear_combination -hsq
      exact (map_eq_zero _).mp this
    have hc_eq : c = -4 * a ^ 4 := by
      have h4 : 4 * a ^ 2 * b ^ 2 = 1 := by
        linear_combination (2 * a * b + 1) * h2ab
      linear_combination 4 * a ^ 2 * habc - c * h4
    have h2a2_ne : (2 * a ^ 2 : F) ≠ 0 := by
      intro h
      have h0 : 2 * a * b = 0 := by
        have : 2 * a = 0 ∨ a = 0 := by
          have : (2 * a) * a = 0 := by linear_combination h
          exact mul_eq_zero.mp this
        rcases this with h2a | ha
        · rw [h2a, zero_mul]
        · rw [ha, mul_zero, zero_mul]
      rw [h2ab] at h0
      exact one_ne_zero h0
    let i : E := algebraMap F E (2 * a ^ 2)⁻¹ * u
    refine ⟨i, ?_, ?_⟩
    · have h2a2_ne' : algebraMap F E (2 * a ^ 2) ≠ 0 := fun h => h2a2_ne ((map_eq_zero _).mp h)
      have hi2 : (algebraMap F E (2 * a ^ 2)) ^ 2 * i ^ 2 = -(algebraMap F E (2 * a ^ 2)) ^ 2 := by
        calc (algebraMap F E (2 * a ^ 2)) ^ 2 * i ^ 2
            = (algebraMap F E (2 * a ^ 2) * algebraMap F E (2 * a ^ 2)⁻¹) ^ 2 * u ^ 2 := by
              dsimp only [i]; ring
          _ = u ^ 2 := by
              rw [← map_mul, mul_inv_cancel₀ h2a2_ne, map_one, one_pow, one_mul]
          _ = algebraMap F E (-4 * a ^ 4) := by rw [hu2, hc_eq]
          _ = -(algebraMap F E (2 * a ^ 2)) ^ 2 := by
              rw [← map_pow, ← map_neg]
              congr 1
              ring
      have hsq_ne : (algebraMap F E (2 * a ^ 2)) ^ 2 ≠ 0 := pow_ne_zero 2 h2a2_ne'
      exact mul_left_cancel₀ hsq_ne (by rw [hi2]; ring)
    · rw [hEq]
      apply le_antisymm
      · rw [IntermediateField.adjoin_simple_le_iff]
        have hu_eq : u = algebraMap F E (2 * a ^ 2) * i := by
          dsimp only [i]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h2a2_ne, map_one, one_mul]
        rw [hu_eq]
        exact F⟮i⟯.mul_mem (F⟮i⟯.algebraMap_mem _) (IntermediateField.mem_adjoin_simple_self F i)
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact F⟮u⟯.mul_mem (F⟮u⟯.algebraMap_mem _) (IntermediateField.mem_adjoin_simple_self F u)
  constructor
  rintro ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩
  apply Subtype.ext
  dsimp only
  obtain ⟨i₁, hi₁, h1⟩ := key M₁ hM₁
  obtain ⟨i₂, hi₂, h2⟩ := key M₂ hM₂
  rw [h1, h2]
  have hprod : (i₁ - i₂) * (i₁ + i₂) = 0 := by
    linear_combination hi₁ - hi₂
  rcases mul_eq_zero.mp hprod with h | h
  · have : i₁ = i₂ := sub_eq_zero.mp h
    rw [this]
  · have : i₁ = -i₂ := eq_neg_of_add_eq_zero_left h
    rw [this]
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact F⟮i₂⟯.neg_mem (IntermediateField.mem_adjoin_simple_self F i₂)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hneg : -(-i₂) ∈ F⟮-i₂⟯ := F⟮-i₂⟯.neg_mem (IntermediateField.mem_adjoin_simple_self F (-i₂))
      rwa [neg_neg] at hneg
