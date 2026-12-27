import Mathlib

/--Suppose \( A \) and \( B \) are commutative rings containing a field \( k \), with \( B \)
finitely generated over \( k \) as a ring. If \( \varphi : A \to B \) is a ring homomorphism with
\( \varphi|_k = \text{Id} \) and if \( Q \subset B \) is a maximal ideal, prove that \( \varphi^{-1}
(Q) \subset A \) is a maximal ideal.-/
theorem comap_isMaximal_of_finiteType {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k B] (φ : A →ₐ[k] B) (Q : Ideal B) [hQ : Q.IsMaximal] :
    (Ideal.comap φ Q).IsMaximal := by
  let P : Ideal A := Ideal.comap φ Q
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  haveI : Algebra.FiniteType k (B ⧸ Q) :=
    Algebra.FiniteType.of_surjective ‹Algebra.FiniteType k B› (Ideal.Quotient.mkₐ k Q)
      Ideal.Quotient.mk_surjective
  haveI : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  haveI : P.IsPrime := Ideal.comap_isPrime φ.toRingHom Q
  haveI : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
  let ψ : (A ⧸ P) →ₐ[k] (B ⧸ Q) :=
    Ideal.Quotient.liftₐ P ((Ideal.Quotient.mkₐ k Q).comp φ) fun a ha => by
      simpa [Ideal.Quotient.eq_zero_iff_mem] using ha
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk Q (φ a) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    exact hx
  haveI : Module.Finite k (A ⧸ P) := Module.Finite.of_injective ψ.toLinearMap hψ
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => ?_⟩
  let f : (A ⧸ P) →ₗ[k] (A ⧸ P) := LinearMap.mulLeft k x
  have hfinj : Function.Injective f := fun a b hab => mul_left_cancel₀ hx hab
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hfinj 1
  exact ⟨y, hy⟩
