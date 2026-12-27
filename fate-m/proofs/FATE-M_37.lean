import Mathlib

/-
Prove that $R$ is a P.I.D. if and only if $R$ is a U.F.D. that is also a Bezout Domain.
-/
theorem isPrincipalIdealRing_iff_uniqueFactorizationMonoid_and_isBezout
    {R : Type*} [CommRing R] [IsDomain R] :
    IsPrincipalIdealRing R ↔ UniqueFactorizationMonoid R ∧ IsBezout R := by
  constructor
  · intro hpid
    have hbez : IsBezout R := ⟨fun I _ => hpid.principal I⟩
    refine ⟨?_, hbez⟩
    letI : IsBezout R := hbez
    exact ((IsBezout.TFAE (R := R)).out 1 2).mp hpid
  · rintro ⟨hufd, hbez⟩
    letI : IsBezout R := hbez
    exact ((IsBezout.TFAE (R := R)).out 2 1).mp hufd
