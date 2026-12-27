import Mathlib

open Subgroup

theorem le_centralizer_centralizer_of_centralizer_eq_bot {G : Type} [Group G] (H K : Subgroup G)
    [H.Normal] (h1 : K ≤ H) [(K.subgroupOf H).Normal]
    (h2 : Subgroup.centralizer (K.subgroupOf H) = (⊥ : Subgroup H)) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (K : Set G) : Set G) := by
  intro h hh
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  have hxK : ∀ k ∈ K, k * x = x * k := Subgroup.mem_centralizer_iff.mp hx
  let h' : G := x * h * x⁻¹
  have hh' : h' ∈ H := (inferInstance : H.Normal).conj_mem h hh x
  have hxinv : ∀ k ∈ K, x⁻¹ * k * x = k := by
    intro k hk
    calc
      x⁻¹ * k * x = x⁻¹ * (k * x) := by group
      _ = x⁻¹ * (x * k) := by rw [hxK k hk]
      _ = k := by group
  have hconjK : ∀ k ∈ K, h * k * h⁻¹ ∈ K := by
    intro k hk
    let hH : H := ⟨h, hh⟩
    let kH : H := ⟨k, h1 hk⟩
    have hkHsub : kH ∈ K.subgroupOf H := by
      rw [Subgroup.mem_subgroupOf]
      exact hk
    have hc := (inferInstance : (K.subgroupOf H).Normal).conj_mem kH hkHsub hH
    rw [Subgroup.mem_subgroupOf] at hc
    simpa [hH, kH] using hc
  have hxcomm : ∀ k ∈ K, x * (h * k * h⁻¹) * x⁻¹ = h * k * h⁻¹ := by
    intro k hk
    have hc := hconjK k hk
    have hcx : (h * k * h⁻¹) * x = x * (h * k * h⁻¹) := hxK _ hc
    calc
      x * (h * k * h⁻¹) * x⁻¹ = ((h * k * h⁻¹) * x) * x⁻¹ := by rw [hcx]
      _ = h * k * h⁻¹ := by group
  have hconj_eq : ∀ k ∈ K, h' * k * h'⁻¹ = h * k * h⁻¹ := by
    intro k hk
    calc
      h' * k * h'⁻¹ = x * h * x⁻¹ * k * (x * h * x⁻¹)⁻¹ := rfl
      _ = x * h * (x⁻¹ * k * x) * h⁻¹ * x⁻¹ := by group
      _ = x * h * k * h⁻¹ * x⁻¹ := by rw [hxinv k hk]
      _ = x * (h * k * h⁻¹) * x⁻¹ := by group
      _ = h * k * h⁻¹ := hxcomm k hk
  let y : G := h⁻¹ * h'
  have hyH : y ∈ H := H.mul_mem (H.inv_mem hh) hh'
  have hyk : ∀ k ∈ K, y * k = k * y := by
    intro k hk
    have hconj : y * k * y⁻¹ = k := by
      calc
        y * k * y⁻¹ = h⁻¹ * (h' * k * h'⁻¹) * h := by dsimp [y]; group
        _ = h⁻¹ * (h * k * h⁻¹) * h := by rw [hconj_eq k hk]
        _ = k := by group
    calc
      y * k = (y * k * y⁻¹) * y := by group
      _ = k * y := by rw [hconj]
  have hy_cent : (⟨y, hyH⟩ : H) ∈ Subgroup.centralizer (K.subgroupOf H : Set H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    have hkz : (z : G) ∈ K := Subgroup.mem_subgroupOf.mp hz
    apply Subtype.ext
    exact (hyk (z : G) hkz).symm
  have hy_bot : (⟨y, hyH⟩ : H) ∈ (⊥ : Subgroup H) := by
    rw [← h2]
    exact hy_cent
  have hy_eq : (⟨y, hyH⟩ : H) = 1 := Subgroup.mem_bot.mp hy_bot
  have hy : y = 1 := by
    have := congrArg Subtype.val hy_eq
    simpa using this
  have h'eq : h' = h := by
    calc
      h' = h * (h⁻¹ * h') := by group
      _ = h * 1 := by rw [show h⁻¹ * h' = y from rfl, hy]
      _ = h := by group
  calc
    x * h = (x * h * x⁻¹) * x := by group
    _ = h * x := by
      change h' * x = h * x
      rw [h'eq]
