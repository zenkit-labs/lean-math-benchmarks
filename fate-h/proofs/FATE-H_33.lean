import Mathlib

open Polynomial

/- Let $f(x) \in \mathbb{Q}[x]$ be a polynomial of degree $n$ ($n>4$) and the splitting field $E$
of $f(x)$ has Galois group $S_n$ over $\mathbb{Q}$. Let $\alpha$ be a zero of $f(x)$ in $E$.
Prove that for any other root $\beta$ of $f(x)$, there are precisely $(n-1)!$ elements in
$\mathrm{Gal}(E/\mathbb{Q})$ that takes $\alpha $ to $\beta$ -/
theorem card_gal_map_eq_eq_factorial {n : Nat} (hn : n > 4) (f : ℚ[X]) (hf : f.degree = n)
    (hf' : Irreducible f) (h : f.Gal ≃* (Equiv.Perm <| Fin n))
    {a b : SplittingField f} (ha : f.aeval a = 0) (hb : f.aeval b = 0) (neq : a ≠ b) :
    Nat.card {h : f.Gal // h a = b} = Nat.factorial (n - 1) := by
  classical
  have hsep : f.Separable := hf'.separable
  have hRcard : Nat.card (f.rootSet f.SplittingField) = n := by
    rw [Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hsep (SplittingField.splits f)]
    exact Polynomial.natDegree_eq_of_degree_eq_some hf
  have hmin : ∀ x : f.SplittingField, f.aeval x = 0 → minpoly ℚ x = minpoly ℚ a := by
    intro x hx
    rw [← minpoly.eq_of_irreducible hf' hx, ← minpoly.eq_of_irreducible hf' ha]
  have hexists : ∀ x : f.SplittingField, f.aeval x = 0 → ∃ g : f.Gal, g a = x := by
    intro x hx
    exact (Normal.minpoly_eq_iff_mem_orbit f.SplittingField).mp (hmin x hx)
  obtain ⟨g0, hg0⟩ := hexists b hb
  let e : {g : f.Gal // g a = b} ≃ ↥(MulAction.stabilizer f.Gal a) :=
    { toFun := fun x =>
        ⟨g0⁻¹ * x.1, by
          change (g0⁻¹ * x.1) a = a
          change g0⁻¹ (x.1 a) = a
          rw [x.2, ← hg0]
          exact g0.symm_apply_apply a⟩
      invFun := fun x =>
        ⟨g0 * x.1, by
          change g0 (x.1 a) = b
          have hx : x.1 a = a := x.2
          rw [hx, hg0]⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact mul_inv_cancel_left g0 x.1
      right_inv := fun x => by
        apply Subtype.ext
        exact inv_mul_cancel_left g0 x.1 }
  have horbit : MulAction.orbit f.Gal a = f.rootSet f.SplittingField := by
    ext x
    simp only [MulAction.mem_orbit_iff, Polynomial.mem_rootSet]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨hf'.ne_zero, ?_⟩
      change f.aeval (g a) = 0
      rw [Polynomial.aeval_algHom_apply, ha, map_zero]
    · rintro ⟨_, hx⟩
      exact hexists x hx
  have hcard1 : Nat.card {g : f.Gal // g a = b} = Nat.card ↥(MulAction.stabilizer f.Gal a) :=
    Nat.card_congr e
  have hcard2 : Nat.card (MulAction.orbit f.Gal a) = n := by
    rw [horbit, hRcard]
  have hGnat : Nat.card f.Gal = Nat.factorial n := by
    rw [Nat.card_congr h.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  haveI : Fintype (MulAction.orbit f.Gal a) := by rw [horbit]; infer_instance
  haveI : Fintype ↥(MulAction.stabilizer f.Gal a) := Fintype.ofFinite _
  have hos_nat : Nat.card (MulAction.orbit f.Gal a) * Nat.card ↥(MulAction.stabilizer f.Gal a)
      = Nat.card f.Gal := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group f.Gal a
  have hmul : n * Nat.card ↥(MulAction.stabilizer f.Gal a) = n * Nat.factorial (n - 1) := by
    calc n * Nat.card ↥(MulAction.stabilizer f.Gal a)
        = Nat.card (MulAction.orbit f.Gal a) * Nat.card ↥(MulAction.stabilizer f.Gal a) := by
          rw [hcard2]
      _ = Nat.card f.Gal := hos_nat
      _ = Nat.factorial n := hGnat
      _ = n * Nat.factorial (n - 1) := (Nat.mul_factorial_pred (by omega)).symm
  rw [hcard1]
  exact Nat.mul_left_cancel (by omega : 0 < n) hmul
