import Mathlib

open Polynomial
/--Prove that for any $a,b \in \mathbb{F}_{p^n}$ that if $x^3+ax+b$ is irreducible then $-4a^3-27b^2$ is a
 square in $\mathbb{F}_{p^n}$.-/
theorem isSquare_discriminant_of_irreducible {p n : ℕ} [Fact p.Prime] (a b : GaloisField p n)
    (h_irr : Irreducible (X ^ 3 + C a * X + C b)) :
    IsSquare (- 4 * a ^ 3 - 27 * b ^ 2) := by
  classical
  let f : (GaloisField p n)[X] := X ^ 3 + C a * X + C b
  haveI : Fact (Irreducible f) := ⟨h_irr⟩
  haveI : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  let q := Fintype.card (GaloisField p n)
  obtain ⟨⟨m, _⟩, _, hq⟩ := FiniteField.card (GaloisField p n) p
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hf_ne : f ≠ 0 := h_irr.ne_zero
  have hdeg_lin : (C a * X + C b).natDegree < (X ^ 3 : (GaloisField p n)[X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_C_mul_le a X) (by simp)) (by simp))
  have hf_deg : f.natDegree = 3 := by
    dsimp [f]
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hdeg_lin, natDegree_X_pow]
  let K := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis hf_ne
  haveI : Fintype K := Fintype.ofEquiv (Fin pb.dim → GaloisField p n) pb.basis.equivFun.toEquiv.symm
  have hcardK : Fintype.card K = q ^ 3 := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
    change q ^ f.natDegree = q ^ 3
    rw [hf_deg]
  haveI : CharP K p := (Algebra.charP_iff (GaloisField p n) K p).mp (by infer_instance)
  let ι : GaloisField p n →+* K := algebraMap (GaloisField p n) K
  have hq' : Fintype.card (GaloisField p n) = p ^ m := hq
  have hadd_pow : ∀ x y : K, (x + y) ^ q = x ^ q + y ^ q := fun x y => by
    change (x + y) ^ Fintype.card (GaloisField p n) =
      x ^ Fintype.card (GaloisField p n) + y ^ Fintype.card (GaloisField p n)
    rw [hq']
    exact add_pow_char_pow x y p m
  have hsub_pow : ∀ x y : K, (x - y) ^ q = x ^ q - y ^ q := fun x y => by
    change (x - y) ^ Fintype.card (GaloisField p n) =
      x ^ Fintype.card (GaloisField p n) - y ^ Fintype.card (GaloisField p n)
    rw [hq']
    exact sub_pow_char_pow x y m
  have hι_pow : ∀ c : GaloisField p n, (ι c) ^ q = ι c := fun c => by
    rw [← map_pow]
    exact congrArg ι (FiniteField.pow_card c)
  have hpow3 : ∀ x : K, x ^ (q ^ 3) = x := fun x => by
    rw [← hcardK]
    exact FiniteField.pow_card x
  have hfixed : ∀ x : K, x ^ q = x → ∃ c : GaloisField p n, ι c = x := by
    intro x hx
    let g : K[X] := X ^ q - X
    have hg_ne : g ≠ 0 := by
      intro h0
      have hc := congrArg (fun P => P.coeff q) h0
      simp [g, coeff_X_pow, coeff_X, hq_gt.ne] at hc
    have hg_deg : g.natDegree = q := by
      dsimp [g]
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact hq_gt),
        natDegree_X_pow]
    let S : Finset K := Finset.univ.image ι
    have hS_card : S.card = q := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ]
    have hS_sub : S ⊆ g.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
      simp [g, hι_pow c]
    have hcard_le : g.roots.toFinset.card ≤ S.card := by
      calc g.roots.toFinset.card
          ≤ g.roots.card := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := card_roots' g
        _ = S.card := by rw [hg_deg, hS_card]
    have hS_eq : S = g.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub hcard_le
    have hx_mem : x ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
      simp [g, hx]
    rcases Finset.mem_image.mp hx_mem with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  let α₁ : K := AdjoinRoot.root f
  let α₂ : K := α₁ ^ q
  let α₃ : K := α₂ ^ q
  have hα3_pow : α₃ ^ q = α₁ := by
    dsimp [α₃, α₂]
    rw [← pow_mul, ← pow_mul, show q * (q * q) = q ^ 3 by ring]
    exact hpow3 α₁
  have hα1 : α₁ ^ 3 + ι a * α₁ + ι b = 0 := by
    have h0 : aeval α₁ f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa [f, ι] using h0
  have hα2 : α₂ ^ 3 + ι a * α₂ + ι b = 0 := by
    have h0 : (α₁ ^ 3 + ι a * α₁ + ι b) ^ q = 0 ^ q := congrArg (fun x : K => x ^ q) hα1
    rw [zero_pow (by omega : q ≠ 0), hadd_pow, hadd_pow, mul_pow, hι_pow, hι_pow,
      ← pow_mul, mul_comm 3 q, pow_mul] at h0
    exact h0
  have hα3 : α₃ ^ 3 + ι a * α₃ + ι b = 0 := by
    have h0 : (α₂ ^ 3 + ι a * α₂ + ι b) ^ q = 0 ^ q := congrArg (fun x : K => x ^ q) hα2
    rw [zero_pow (by omega : q ≠ 0), hadd_pow, hadd_pow, mul_pow, hι_pow, hι_pow,
      ← pow_mul, mul_comm 3 q, pow_mul] at h0
    exact h0
  have hα1_not_F : ∀ c : GaloisField p n, ι c ≠ α₁ := by
    intro c hc
    have hfc : f.eval c = 0 := by
      apply ι.injective
      simpa [f, hc] using hα1
    have hdvd : X - C c ∣ f := dvd_iff_isRoot.mpr hfc
    rcases hdvd with ⟨g, hg⟩
    rcases h_irr.isUnit_or_isUnit hg with hu | hu
    · have hd1 : (X - C c).natDegree = 1 := natDegree_X_sub_C c
      have hd0 : (X - C c).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      omega
    · have hg0 : g ≠ 0 := hu.ne_zero
      have hdeg := congrArg natDegree hg
      rw [hf_deg, natDegree_mul (X_sub_C_ne_zero c) hg0, natDegree_X_sub_C,
        natDegree_eq_zero_of_isUnit hu] at hdeg
      omega
  have h12 : α₁ ≠ α₂ := by
    intro heq
    obtain ⟨c, hc⟩ := hfixed α₁ heq.symm
    exact hα1_not_F c hc
  have h31 : α₃ ≠ α₁ := by
    intro heq
    have h : α₃ ^ q = α₁ ^ q := congrArg (fun x : K => x ^ q) heq
    rw [hα3_pow] at h
    exact h12 h
  have h23 : α₂ ≠ α₃ := by
    intro heq
    have h : α₂ ^ q = α₃ ^ q := congrArg (fun x : K => x ^ q) heq
    rw [hα3_pow] at h
    exact h31 h
  let e1 : K := α₁ + α₂ + α₃
  let e2 : K := α₁ * α₂ + α₂ * α₃ + α₃ * α₁
  let e3 : K := α₁ * α₂ * α₃
  let hdiff : K[X] := C e1 * X ^ 2 + C (ι a - e2) * X + C (ι b + e3)
  have hdiff_eval : ∀ x : K, hdiff.eval x = (x ^ 3 + ι a * x + ι b) - (x - α₁) * (x - α₂) * (x - α₃) := by
    intro x
    simp only [hdiff, e1, e2, e3, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hdiff_zero : hdiff = 0 := by
    by_contra hne
    have hdeg_le : hdiff.natDegree ≤ 2 := by
      dsimp [hdiff]
      refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (natDegree_C_mul_le _ _) (by simp)
    let R : Finset K := {α₁, α₂, α₃}
    have hR_card : R.card = 3 := by
      dsimp [R]
      rw [Finset.card_insert_of_not_mem (by simp [h12, h31.symm]),
        Finset.card_insert_of_not_mem (by simp [h23]), Finset.card_singleton]
    have hR_sub : R ⊆ hdiff.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, hdiff_eval]
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hα1]; ring
      · rw [hα2]; ring
      · rw [hα3]; ring
    have hle : 3 ≤ 2 := by
      calc 3 = R.card := hR_card.symm
        _ ≤ hdiff.roots.toFinset.card := Finset.card_le_card hR_sub
        _ ≤ hdiff.roots.card := Multiset.toFinset_card_le _
        _ ≤ hdiff.natDegree := card_roots' hdiff
        _ ≤ 2 := hdeg_le
    omega
  have he1 : e1 = 0 := by
    have h := congrArg (fun P => P.coeff 2) hdiff_zero
    simpa [hdiff] using h
  have he2 : ι a = e2 := by
    have h := congrArg (fun P => P.coeff 1) hdiff_zero
    have h' : ι a - e2 = 0 := by simpa [hdiff] using h
    exact sub_eq_zero.mp h'
  have he3 : ι b = -e3 := by
    have h := congrArg (fun P => P.coeff 0) hdiff_zero
    have h' : ι b + e3 = 0 := by simpa [hdiff] using h
    exact eq_neg_of_add_eq_zero_left h'
  let δ : K := (α₁ - α₂) * (α₂ - α₃) * (α₃ - α₁)
  have hδ_pow : δ ^ q = δ := by
    dsimp [δ]
    rw [mul_pow, mul_pow, hsub_pow, hsub_pow, hsub_pow, hα3_pow]
    change (α₂ - α₃) * (α₃ - α₁) * (α₁ - α₂) = (α₁ - α₂) * (α₂ - α₃) * (α₃ - α₁)
    ring
  obtain ⟨d, hd⟩ := hfixed δ hδ_pow
  have hδ_sq : δ * δ = ι (-4 * a ^ 3 - 27 * b ^ 2) := by
    rw [map_sub, map_mul, map_neg, map_ofNat, map_pow, map_mul, map_ofNat, map_pow, he2, he3]
    have hα3_eq : α₃ = -α₁ - α₂ := by
      have : α₁ + α₂ + α₃ = 0 := he1
      linear_combination this
    dsimp [δ, e2, e3]
    rw [hα3_eq]
    ring
  refine ⟨d, (ι.injective ?_).symm⟩
  rw [map_mul, hd, hδ_sq]
