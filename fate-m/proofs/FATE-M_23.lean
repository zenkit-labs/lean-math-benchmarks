import Mathlib

theorem isMaximal_of_isPrime_of_fintype {R : Type*} [CommRing R] [Fintype R]
    (I : Ideal R) (hI : I.IsPrime) : I.IsMaximal := by
  haveI : I.IsPrime := hI
  haveI : IsDomain (R ⧸ I) := Ideal.Quotient.isDomain I
  haveI : Finite (R ⧸ I) := inferInstance
  have hfield : IsField (R ⧸ I) := Finite.isField_of_domain (R ⧸ I)
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h
    exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr h)
  · intro J x hIJ hxI hxJ
    have hx0 : Ideal.Quotient.mk I x ≠ 0 := by
      intro h
      exact hxI ((Ideal.Quotient.eq_zero_iff_mem).1 h)
    obtain ⟨b, hb⟩ := hfield.mul_inv_cancel hx0
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmul : Ideal.Quotient.mk I (x * y) = Ideal.Quotient.mk I (1 : R) := by
      simpa using hb
    have hxy : x * y - 1 ∈ I :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem (x * y) (1 : R)).1 hmul
    have hxyJ : x * y ∈ J := by
      have h := J.mul_mem_right y hxJ
      simpa [mul_comm] using h
    have hsubJ : x * y - 1 ∈ J := hIJ hxy
    have h1J : 1 ∈ J := by
      have h := J.sub_mem hxyJ hsubJ
      rwa [show x * y - (x * y - 1) = (1 : R) by ring] at h
    exact h1J
