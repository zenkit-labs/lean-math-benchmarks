import Mathlib

private lemma norm_ne_two_zsqrtd_neg_five (a : Zsqrtd (-5)) : a.norm ≠ 2 := by
  intro h
  rw [Zsqrtd.norm_def] at h
  have hsq : 5 * (a.im * a.im) ≤ 2 := by
    nlinarith [sq_nonneg a.re]
  have him0 : a.im = 0 := by
    have hlt1 : a.im < 1 := by
      by_contra h1
      push_neg at h1
      have : 1 ≤ a.im * a.im := by nlinarith
      nlinarith
    have hgt1 : -1 < a.im := by
      by_contra h1
      push_neg at h1
      have : 1 ≤ a.im * a.im := by nlinarith
      nlinarith
    omega
  rw [him0] at h
  norm_num at h
  have hbound : -2 ≤ a.re ∧ a.re ≤ 2 := by
    constructor <;> nlinarith [sq_nonneg (a.re - 2), sq_nonneg (a.re + 2)]
  obtain ⟨hb1, hb2⟩ := hbound
  interval_cases a.re <;> norm_num at h

private lemma one_not_mem_span_zsqrtd_neg_five :
    (1 : Zsqrtd (-5)) ∉
      Ideal.span ({(2 : Zsqrtd (-5)), (1 : Zsqrtd (-5)) + ⟨0, 1⟩} : Set (Zsqrtd (-5))) := by
  intro h
  rw [Ideal.mem_span_pair] at h
  rcases h with ⟨p, q, hpq⟩
  have hre := congrArg Zsqrtd.re hpq
  have him := congrArg Zsqrtd.im hpq
  simp [Zsqrtd.mul_re, Zsqrtd.mul_im, Zsqrtd.add_re, Zsqrtd.add_im] at hre him
  omega

theorem not_isPrincipalIdealRing_Zsqrtd_neg_five : ¬IsPrincipalIdealRing (Zsqrtd (-5)) := by
  intro hpid
  let s : Zsqrtd (-5) := ⟨0, 1⟩
  let I : Ideal (Zsqrtd (-5)) := Ideal.span ({(2 : Zsqrtd (-5)), (1 : Zsqrtd (-5)) + s} : Set _)
  haveI : I.IsPrincipal := hpid.principal I
  let a : Zsqrtd (-5) := Submodule.IsPrincipal.generator I
  have ha : Ideal.span ({a} : Set (Zsqrtd (-5))) = I := by
    simpa [a] using Submodule.span_singleton_generator I
  have h2mem : (2 : Zsqrtd (-5)) ∈ Ideal.span ({a} : Set (Zsqrtd (-5))) := by
    rw [ha]
    exact Ideal.subset_span (by simp [I])
  have hsmem : (1 : Zsqrtd (-5)) + s ∈ Ideal.span ({a} : Set (Zsqrtd (-5))) := by
    rw [ha]
    exact Ideal.subset_span (by simp [I])
  rw [Ideal.mem_span_singleton] at h2mem hsmem
  rcases h2mem with ⟨x, hx⟩
  rcases hsmem with ⟨y, hy⟩
  have hnx : a.norm * x.norm = 4 := by
    rw [← Zsqrtd.norm_mul, ← hx]
    simp [Zsqrtd.norm_def]
  have hny : a.norm * y.norm = 6 := by
    rw [← Zsqrtd.norm_mul, ← hy]
    simp [s, Zsqrtd.norm_def]
  have hdiv4 : a.norm ∣ 4 := ⟨x.norm, by omega⟩
  have hdiv6 : a.norm ∣ 6 := ⟨y.norm, by omega⟩
  have hdiv2 : a.norm ∣ 2 := by
    simpa using dvd_sub hdiv6 hdiv4
  have hnn : 0 ≤ a.norm := Zsqrtd.norm_nonneg (by norm_num) a
  have hpos : 0 < a.norm := by
    by_contra hle
    push_neg at hle
    have : a.norm = 0 := by omega
    rw [this] at hnx
    norm_num at hnx
  have hle2 : a.norm ≤ 2 := Int.le_of_dvd (by norm_num) hdiv2
  have hcases : a.norm = 1 ∨ a.norm = 2 := by omega
  rcases hcases with hnorm | hnorm
  · have hu : IsUnit a := (Zsqrtd.norm_eq_one_iff' (by norm_num) a).mp hnorm
    rcases hu with ⟨u, hu⟩
    have hone : (1 : Zsqrtd (-5)) ∈ Ideal.span ({a} : Set (Zsqrtd (-5))) := by
      rw [Ideal.mem_span_singleton]
      refine ⟨(↑u⁻¹ : Zsqrtd (-5)), ?_⟩
      rw [← hu]
      exact (Units.mul_inv u).symm
    have htop : I = ⊤ := by
      rw [← ha]
      exact (Ideal.eq_top_iff_one _).mpr hone
    apply one_not_mem_span_zsqrtd_neg_five
    change (1 : Zsqrtd (-5)) ∈ I
    rw [htop]
    exact Submodule.mem_top
  · exact norm_ne_two_zsqrtd_neg_five a hnorm

