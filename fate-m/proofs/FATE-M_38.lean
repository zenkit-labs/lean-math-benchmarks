import Mathlib

open Pointwise

/--
Let $H \leq G$ and let $g \in G$. Prove that if the right coset $H g$ equals some left coset of
$H$ in $G$ then it equals the left coset $g H$ and $g$ must be in $N_{G}(H)$.
-/
theorem coset_eq_and_mem_normalizer {G : Type*} [Group G] (H : Subgroup G) {g : G}
    (h : ∃ g' : G, MulOpposite.op g • H = g' • H.carrier) :
    MulOpposite.op g • H = g • H.carrier ∧ g ∈ Subgroup.normalizer H := by
  obtain ⟨g', hg'⟩ := h
  have hg'_set : (MulOpposite.op g • (H : Set G) : Set G) = g' • (H : Set G) := hg'
  -- g lies in the right coset op g • H
  have hg_mem : g ∈ g' • (H : Set G) := by
    rw [← hg'_set]
    refine ⟨1, H.one_mem, ?_⟩
    simp
  obtain ⟨a, ha, hga⟩ := hg_mem
  have hg'eq : g' = g * a⁻¹ := by
    have h1 : g' * a = g := hga
    calc g' = g' * (a * a⁻¹) := by simp
      _ = (g' * a) * a⁻¹ := by group
      _ = g * a⁻¹ := by rw [h1]
  have hleft : g' • (H : Set G) = g • (H : Set G) := by
    rw [hg'eq]
    ext x
    rw [Set.mem_smul_set, Set.mem_smul_set]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨a⁻¹ * b, H.mul_mem (H.inv_mem ha) hb, by simp [mul_assoc]⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨a * b, H.mul_mem ha hb, by simp [mul_assoc]⟩
  have hEq : (MulOpposite.op g • (H : Set G) : Set G) = g • (H : Set G) := by
    rw [hg'_set, hleft]
  refine ⟨hEq, ?_⟩
  rw [Subgroup.mem_normalizer_iff]
  intro b
  constructor
  · intro hb
    have hmem : g * b ∈ (g • (H : Set G) : Set G) := ⟨b, hb, rfl⟩
    rw [← hEq, Set.mem_smul_set] at hmem
    obtain ⟨c, hc, hceq⟩ := hmem
    have h1 : c * g = g * b := hceq
    have : g * b * g⁻¹ = c := by
      calc g * b * g⁻¹ = c * g * g⁻¹ := by rw [← h1]
        _ = c := by group
    rw [this]
    exact hc
  · intro hb
    have hmem : g * b ∈ (MulOpposite.op g • (H : Set G) : Set G) := by
      refine ⟨g * b * g⁻¹, hb, ?_⟩
      show (g * b * g⁻¹) * g = g * b
      group
    rw [hEq, Set.mem_smul_set] at hmem
    obtain ⟨c, hc, hceq⟩ := hmem
    have hcb : c = b := mul_left_cancel hceq
    rw [← hcb]
    exact hc
