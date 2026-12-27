import Mathlib

private lemma exists_idempotent_of_principal_idempotent {A : Type*} [CommRing A]
    (h : ∀ I : Ideal A, I.IsPrincipal → I ^ 2 = I) (a : A) :
    ∃ e : A, e * e = e ∧ Ideal.span ({a} : Set A) = Ideal.span ({e} : Set A) := by
  have hI : (Ideal.span ({a} : Set A)).IsPrincipal := ⟨a, rfl⟩
  have hpow : (Ideal.span ({a} : Set A)) ^ 2 = Ideal.span ({a} : Set A) := h _ hI
  have ha : a ∈ Ideal.span ({a ^ 2} : Set A) := by
    rw [← Ideal.span_singleton_pow, hpow]
    exact Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton] at ha
  obtain ⟨b, hb⟩ := ha
  refine ⟨a * b, ?_, le_antisymm ?_ ?_⟩
  · calc
      (a * b) * (a * b) = (a ^ 2 * b) * b := by ring
      _ = a * b := by rw [← hb]
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨a, by calc a = a ^ 2 * b := hb
      _ = a * b * a := by ring⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨b, rfl⟩

private lemma idempotent_sup_span {A : Type*} [CommRing A] {e f : A}
    (he : e * e = e) (hf : f * f = f) :
    (e + f - e * f) * (e + f - e * f) = e + f - e * f ∧
      (Ideal.span ({e} : Set A)) ⊔ Ideal.span ({f} : Set A) =
        Ideal.span ({e + f - e * f} : Set A) := by
  have he2 : e ^ 2 = e := by simpa [sq] using he
  have hf2 : f ^ 2 = f := by simpa [sq] using hf
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · calc
      (e + f - e * f) * (e + f - e * f)
          = e ^ 2 + f ^ 2 + e ^ 2 * f ^ 2 + 2 * e * f - 2 * e ^ 2 * f - 2 * e * f ^ 2 := by ring
      _ = e + f + e * f + 2 * e * f - 2 * e * f - 2 * e * f := by rw [he2, hf2]
      _ = e + f - e * f := by ring
  · rw [sup_le_iff]
    constructor
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨e, ?_⟩
      calc
        e = e ^ 2 + e * f - e ^ 2 * f := by rw [he2]; ring
        _ = (e + f - e * f) * e := by ring
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨f, ?_⟩
      calc
        f = e * f + f ^ 2 - e * f ^ 2 := by rw [hf2]; ring
        _ = (e + f - e * f) * f := by ring
  · rw [Ideal.span_singleton_le_iff_mem]
    have he_mem : e ∈ Ideal.span ({e} : Set A) ⊔ Ideal.span ({f} : Set A) :=
      Ideal.mem_sup_left (Ideal.subset_span rfl)
    have hf_mem : f ∈ Ideal.span ({e} : Set A) ⊔ Ideal.span ({f} : Set A) :=
      Ideal.mem_sup_right (Ideal.subset_span rfl)
    exact Submodule.sub_mem _ (Submodule.add_mem _ he_mem hf_mem) (Ideal.mul_mem_left _ e hf_mem)

private lemma fg_ideal_exists_idempotent {A : Type*} [CommRing A]
    (h : ∀ I : Ideal A, I.IsPrincipal → I ^ 2 = I) {I : Ideal A} (hI : I.FG) :
    ∃ e : A, e * e = e ∧ I = Ideal.span ({e} : Set A) := by
  classical
  obtain ⟨s, rfl⟩ := hI
  induction s using Finset.induction with
  | empty =>
      refine ⟨0, by ring, ?_⟩
      ext x
      simp [Ideal.mem_span_singleton]
  | @insert a s _ ih =>
      obtain ⟨e, he, hes⟩ := ih
      obtain ⟨f, hf, hfs⟩ := exists_idempotent_of_principal_idempotent h a
      obtain ⟨hg, hsup⟩ := idempotent_sup_span hf he
      refine ⟨f + e - f * e, hg, ?_⟩
      rw [Finset.coe_insert, Ideal.span_insert, hfs, hes, hsup]

/--
Let \( A \) be a commutative ring. Prove that every principal ideal of \( A \) is idempotent
if and only if every finitely generated ideal is a direct summand of \( A \).
-/
theorem principal_ideal_idempotent_iff_fg_ideal_is_direct_summand (A : Type) [CommRing A] :
    (∀ I : Ideal A, I.IsPrincipal → I ^ 2 = I) ↔
    (∀ I : Ideal A, I.FG → (∃ J : Ideal A, I ⊔ J = ⊤ ∧ I ⊓ J = ⊥ )) := by
  constructor
  · intro h I hI
    obtain ⟨e, he, rfl⟩ := fg_ideal_exists_idempotent h hI
    refine ⟨Ideal.span ({1 - e} : Set A), ?_, ?_⟩
    · rw [eq_top_iff]
      intro x _
      have h1 : (1 : A) ∈ Ideal.span ({e} : Set A) ⊔ Ideal.span ({1 - e} : Set A) := by
        have hsum : e + (1 - e) ∈ Ideal.span ({e} : Set A) ⊔ Ideal.span ({1 - e} : Set A) :=
          Submodule.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
            (Ideal.mem_sup_right (Ideal.subset_span rfl))
        simpa [add_sub_cancel] using hsum
      simpa using Ideal.mul_mem_left _ x h1
    · rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hx
      obtain ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩ := hx
      rw [Submodule.mem_bot]
      have h1 : e * r * e = e * r := by
        calc
          e * r * e = (e * e) * r := by ring
          _ = e * r := by rw [he]
      have h2 : e * r * e = 0 := by
        rw [hs]
        calc
          (1 - e) * s * e = (e - e * e) * s := by ring
          _ = (e - e) * s := by rw [he]
          _ = 0 := by ring
      rw [← h1, h2]
  · intro h I hI
    have hfg : I.FG := by
      obtain ⟨a, rfl⟩ := hI
      exact ⟨{a}, by simp⟩
    obtain ⟨J, hsup, hinf⟩ := h I hfg
    apply le_antisymm
    · rw [sq]
      exact Ideal.mul_le_left
    · intro x hx
      have h1 : (1 : A) ∈ I ⊔ J := by rw [hsup]; trivial
      rw [Submodule.mem_sup] at h1
      obtain ⟨y, hy, z, hz, hyz⟩ := h1
      have hxz : x * z = 0 := by
        have hmem : x * z ∈ I ⊓ J :=
          ⟨Ideal.mul_mem_right z I hx, Ideal.mul_mem_left J x hz⟩
        rwa [hinf, Submodule.mem_bot] at hmem
      have hxeq : x = x * y := by
        calc
          x = x * 1 := by ring
          _ = x * (y + z) := by rw [hyz]
          _ = x * y + x * z := by ring
          _ = x * y := by rw [hxz, add_zero]
      rw [sq, hxeq]
      exact Ideal.mul_mem_mul hx hy
