import Mathlib

open RingTheory
open scoped Pointwise

private lemma mem_smul_top_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (x : M) : x ∈ (r • (⊤ : Submodule R M)) ↔ ∃ m : M, r • m = x := by
  change x ∈ Submodule.map (DistribMulAction.toLinearMap R M r) ⊤ ↔ _
  simp

private lemma isWeaklyRegular_of_exact {R : Type} [CommRing R] (rs : List R) :
    ∀ {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C]
      (i : A →ₗ[R] B) (p : B →ₗ[R] C),
      Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
      Sequence.IsWeaklyRegular A rs → Sequence.IsWeaklyRegular C rs →
      Sequence.IsWeaklyRegular B rs := by
  induction rs with
  | nil =>
    intro A B C _ _ _ _ _ _ _ _ _ _ _ _ _
    exact Sequence.IsWeaklyRegular.nil R B
  | cons r rs ih =>
    intro A B C _ _ _ _ _ _ i p hi hp hex hA hC
    rw [Sequence.isWeaklyRegular_cons_iff] at hA hC ⊢
    obtain ⟨hrA, hA'⟩ := hA
    obtain ⟨hrC, hC'⟩ := hC
    refine ⟨isSMulRegular_of_range_eq_ker hi hex hrA hrC, ?_⟩
    let i' : QuotSMulTop r A →ₗ[R] QuotSMulTop r B := QuotSMulTop.map r i
    let p' : QuotSMulTop r B →ₗ[R] QuotSMulTop r C := QuotSMulTop.map r p
    have hi' : Function.Injective i' := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero, mem_smul_top_iff] at hx
      obtain ⟨b, hb⟩ := hx
      have hpb : p b = 0 := hrC.eq_zero_of_smul_eq_zero <| by
        rw [← map_smul, hb]
        exact LinearMap.mem_ker.mp (hex ▸ ⟨a, rfl⟩)
      obtain ⟨a', ha'⟩ := hex ▸ LinearMap.mem_ker.mpr hpb
      rw [Submodule.Quotient.mk_eq_zero, mem_smul_top_iff]
      exact ⟨a', hi (by rw [map_smul, ha', hb])⟩
    have hp' : Function.Surjective p' := QuotSMulTop.map_surjective r hp
    have hex' : LinearMap.range i' = LinearMap.ker p' :=
      (LinearMap.exact_iff.mp (QuotSMulTop.map_exact r (LinearMap.exact_iff.mpr hex.symm) hp)).symm
    exact ih i' p' hi' hp' hex' hA' hC'

private lemma isWeaklyRegular_quot_pow {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (rs : List R) (hr : IsSMulRegular M r)
    (hreg : Sequence.IsWeaklyRegular (QuotSMulTop r M) rs) :
    ∀ k : ℕ, Sequence.IsWeaklyRegular (QuotSMulTop (r ^ (k + 1)) M) rs := by
  intro k
  induction k with
  | zero =>
    exact ((Submodule.quotEquivOfEq _ _ (by rw [zero_add, pow_one])).isWeaklyRegular_congr rs).mpr hreg
  | succ k ih =>
    have hi_le : (r ^ (k + 1) • (⊤ : Submodule R M)) ≤
        (r ^ (k + 2) • (⊤ : Submodule R M)).comap (LinearMap.lsmul R M r) := by
      intro m hm
      rw [Submodule.mem_comap, mem_smul_top_iff]
      obtain ⟨m₀, rfl⟩ := (mem_smul_top_iff _ m).mp hm
      refine ⟨m₀, ?_⟩
      change r ^ (k + 2) • m₀ = r • (r ^ (k + 1) • m₀)
      rw [pow_succ', mul_smul]
    have hp_le : (r ^ (k + 2) • (⊤ : Submodule R M)) ≤
        (r • (⊤ : Submodule R M)).comap LinearMap.id := by
      intro m hm
      rw [Submodule.mem_comap, LinearMap.id_apply, mem_smul_top_iff]
      obtain ⟨m₀, rfl⟩ := (mem_smul_top_iff _ m).mp hm
      refine ⟨r ^ (k + 1) • m₀, ?_⟩
      rw [← mul_smul, ← pow_succ']
    let i : QuotSMulTop (r ^ (k + 1)) M →ₗ[R] QuotSMulTop (r ^ (k + 2)) M :=
      Submodule.mapQ _ _ (LinearMap.lsmul R M r) hi_le
    let p : QuotSMulTop (r ^ (k + 2)) M →ₗ[R] QuotSMulTop r M :=
      Submodule.mapQ _ _ LinearMap.id hp_le
    have hi : Function.Injective i := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (r • m) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero, mem_smul_top_iff] at hx
      obtain ⟨m₀, hm₀⟩ := hx
      have hm_eq : r ^ (k + 1) • m₀ = m := by
        apply hr
        change r • (r ^ (k + 1) • m₀) = r • m
        rw [← mul_smul, ← pow_succ', hm₀]
      rw [Submodule.Quotient.mk_eq_zero, mem_smul_top_iff]
      exact ⟨m₀, hm_eq⟩
    have hp : Function.Surjective p := by
      intro z
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact ⟨Submodule.Quotient.mk m, rfl⟩
    have hex : LinearMap.range i = LinearMap.ker p := by
      ext y
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨m₀, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [LinearMap.mem_ker, ← hx]
        change Submodule.Quotient.mk (r • m₀) = 0
        rw [Submodule.Quotient.mk_eq_zero, mem_smul_top_iff]
        exact ⟨m₀, rfl⟩
      · intro hy
        rw [LinearMap.mem_ker] at hy
        change Submodule.Quotient.mk m = 0 at hy
        rw [Submodule.Quotient.mk_eq_zero, mem_smul_top_iff] at hy
        obtain ⟨m₀, hm₀⟩ := hy
        refine ⟨Submodule.Quotient.mk m₀, ?_⟩
        change Submodule.Quotient.mk (r • m₀) = Submodule.Quotient.mk m
        rw [hm₀]
    exact isWeaklyRegular_of_exact rs i p hi hp hex ih hreg

private lemma isWeaklyRegular_ofFn_pow {R : Type} [CommRing R] (rs : List R) :
    ∀ {M : Type} [AddCommGroup M] [Module R M] (a : Fin rs.length → ℕ+),
      Sequence.IsWeaklyRegular M rs →
      Sequence.IsWeaklyRegular M (List.ofFn (fun i => rs[i] ^ (a i).1)) := by
  induction rs with
  | nil =>
    intro M _ _ a _
    exact Sequence.IsWeaklyRegular.nil R M
  | cons r rs ih =>
    intro M _ _ a h
    have hlist : List.ofFn (fun i : Fin (r :: rs).length => (r :: rs)[i] ^ (a i).1) =
        r ^ (a ⟨0, Nat.succ_pos _⟩).1 ::
          List.ofFn (fun i : Fin rs.length => rs[i] ^ (a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).1) := by
      change List.ofFn (fun i : Fin (rs.length + 1) => (r :: rs)[i] ^ (a i).1) = _
      rw [List.ofFn_succ]
      rfl
    rw [hlist, Sequence.isWeaklyRegular_cons_iff]
    rw [Sequence.isWeaklyRegular_cons_iff] at h
    obtain ⟨hr, hrs⟩ := h
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (a ⟨0, Nat.succ_pos _⟩).1 = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (a ⟨0, Nat.succ_pos _⟩).pos.ne'
    rw [hk]
    refine ⟨hr.pow (k + 1), ?_⟩
    have hq : Sequence.IsWeaklyRegular (QuotSMulTop (r ^ (k + 1)) M) rs :=
      isWeaklyRegular_quot_pow r rs hr hrs k
    exact ih (fun i => a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) hq

/-- Show that if $x_1, \dots, x_r$ is a regular sequence in $R$,
then so is $x_1^{a_1}, \dots, x_r^{a_r}$ for any positive integers $a_1, \dots, a_r$. -/
theorem isRegular_ofFn_pow (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (rs : List R) (a : Fin rs.length → ℕ+) (h : Sequence.IsRegular M rs) :
    Sequence.IsRegular M (List.ofFn (fun i => rs[i] ^ (a i).1)) := by
  refine ⟨isWeaklyRegular_ofFn_pow rs a h.toIsWeaklyRegular, ?_⟩
  have hle : Ideal.ofList (List.ofFn (fun i => rs[i] ^ (a i).1)) ≤ Ideal.ofList rs := by
    rw [Ideal.ofList, Ideal.span_le]
    intro x hx
    simp only [Set.mem_setOf_eq, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    dsimp only
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (a i).1 = k + 1 := Nat.exists_eq_succ_of_ne_zero (a i).pos.ne'
    rw [hk, pow_succ]
    apply Ideal.mul_mem_left
    exact Ideal.subset_span (List.getElem_mem _)
  intro htop
  apply h.top_ne_smul
  exact (top_unique (htop.le.trans (Submodule.smul_mono_left hle))).symm
