import Mathlib

/--Let \( k \) be a field, \( A \) a local \( k \)-algebra with maximal ideal \( \mathfrak{m} \).
Assume that \( A \) is a localization of a \( k \)-algebra \( R \) and that \( A / \mathfrak{m} = k
\). Prove that there exists maximal ideal \( \mathfrak{n} \) of \( R \) with \( R_{\mathfrak{n}} = A
\).-/
theorem exists_isMaximal_atPrime_of_bijective {k R A : Type} [Field k] [CommRing R] [CommRing A] [Algebra k R]
    [Algebra R A] [Algebra k A] [IsScalarTower k R A] [IsLocalRing A]
    (h : Function.Bijective <| (IsLocalRing.residue A).comp (algebraMap k A))
    (S : Submonoid R) [IsLocalization S A] :
    ∃ n : Ideal R, ∃ hn : n.IsMaximal, IsLocalization.AtPrime A n := by
  classical
  let m : Ideal A := IsLocalRing.maximalIdeal A
  have hm : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal A
  haveI : m.IsMaximal := hm
  have hfield : IsField (A ⧸ m) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mp hm
  let n : Ideal R := Ideal.comap (algebraMap R A) m
  let g : R →+* A ⧸ m := (IsLocalRing.residue A).comp (algebraMap R A)
  have hg_surj : Function.Surjective g := by
    intro z
    obtain ⟨c, hc⟩ := h.2 z
    refine ⟨algebraMap k R c, ?_⟩
    change IsLocalRing.residue A (algebraMap R A (algebraMap k R c)) = z
    rw [← IsScalarTower.algebraMap_apply k R A]
    exact hc
  have hg_ker : RingHom.ker g = n := by
    ext r
    change Ideal.Quotient.mk m ((algebraMap R A) r) = 0 ↔ r ∈ n
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rfl
  have hn : n.IsMaximal := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : R) ∈ n := by
        rw [htop]
        simp
      have h2 : (algebraMap R A) (1 : R) ∈ m := (Ideal.mem_comap).mp h1
      exact (Ideal.IsMaximal.ne_top hm) (by
        rw [Ideal.eq_top_iff_one m]
        simpa using h2)
    · intro J hlt
      have hle : n ≤ J := le_of_lt hlt
      have hne : J ≠ n := ne_of_gt hlt
      obtain ⟨x, hxJ, hxn⟩ : ∃ x ∈ J, x ∉ n := by
        by_contra H
        apply hne
        ext y
        constructor
        · intro hyJ
          by_contra hyn
          exact H ⟨y, hyJ, hyn⟩
        · intro hyn
          exact hle hyn
      have hx0 : IsLocalRing.residue A (algebraMap R A x) ≠ 0 := by
        intro hzero
        apply hxn
        refine (Ideal.mem_comap).2 ?_
        exact (Ideal.Quotient.eq_zero_iff_mem).mp hzero
      let z : A ⧸ m := g x
      have hz0 : z ≠ 0 := hx0
      obtain ⟨w, hw⟩ := hfield.mul_inv_cancel hz0
      obtain ⟨y, hy⟩ := hg_surj w
      have hmul0 : g (x * y) = 1 := by
        calc
          g (x * y) = g x * g y := map_mul g x y
          _ = z * w := by rw [hy]
          _ = 1 := hw
      have hgsub : g (x * y - 1) = 0 := by
        rw [map_sub, hmul0, map_one, sub_self]
      have hsub : x * y - 1 ∈ n := by
        have : x * y - 1 ∈ RingHom.ker g := RingHom.mem_ker.mpr hgsub
        rwa [hg_ker] at this
      have h1J : (1 : R) ∈ J := by
        have hxyJ : x * y ∈ J := by
          rw [mul_comm]
          exact J.mul_mem_left y hxJ
        have hsubJ : x * y - 1 ∈ J := hle hsub
        have := J.sub_mem hxyJ hsubJ
        simpa using this
      exact (Ideal.eq_top_iff_one J).mpr h1J
  refine ⟨n, hn, ?_⟩
  haveI : n.IsPrime := hn.isPrime
  have hS : S ≤ n.primeCompl := by
    intro s hs
    have hu : IsUnit ((algebraMap R A) s) := IsLocalization.map_units A ⟨s, hs⟩
    have hnot : (algebraMap R A) s ∉ m := by
      intro hmem
      exact ((IsLocalRing.mem_maximalIdeal ((algebraMap R A) s)).mp hmem) hu
    simpa [n, Ideal.mem_comap] using hnot
  have hN : ∀ r ∈ n.primeCompl, IsUnit ((algebraMap R A) r) := by
    intro r hr
    have hnot : (algebraMap R A) r ∉ m := by
      simpa [n, Ideal.mem_comap] using hr
    by_contra hnu
    exact hnot ((IsLocalRing.mem_maximalIdeal ((algebraMap R A) r)).2 hnu)
  exact IsLocalization.of_le S n.primeCompl hS hN
