import Mathlib

open Matrix

private lemma gl_mul_apply {p : ℕ} (g h : GL (Fin 2) (ZMod p)) (i j : Fin 2) :
    (g * h).val i j = g.val i 0 * h.val 0 j + g.val i 1 * h.val 1 j := by
  change (g.val * h.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private def borelSubgroup (p : ℕ) [Fact p.Prime] : Subgroup (GL (Fin 2) (ZMod p)) where
  carrier := { g | g.val 1 0 = 0 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b).val 1 0 = 0
    rw [gl_mul_apply, ha, hb]
    ring
  inv_mem' {a} ha := by
    change (a⁻¹).val 1 0 = 0
    have h00 : (a⁻¹ * a).val 0 0 = 1 := by simp
    have h10 : (a⁻¹ * a).val 1 0 = 0 := by simp
    rw [gl_mul_apply, ha] at h00 h10
    have ha00 : a.val 0 0 ≠ 0 := by
      intro h0
      rw [h0] at h00
      simp at h00
    simp only [mul_zero, add_zero] at h10
    exact (mul_eq_zero.mp h10).resolve_right ha00

private def unipSubgroup (p : ℕ) [Fact p.Prime] : Subgroup (GL (Fin 2) (ZMod p)) where
  carrier := { g | g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 1 1 = 1 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨ha00, ha10, ha11⟩
    rcases hb with ⟨hb00, hb10, hb11⟩
    refine ⟨?_, ?_, ?_⟩
    · change (a * b).val 0 0 = 1
      rw [gl_mul_apply, ha00, hb00, hb10]; ring
    · change (a * b).val 1 0 = 0
      rw [gl_mul_apply, ha10, hb10]; ring
    · change (a * b).val 1 1 = 1
      rw [gl_mul_apply, ha10, ha11, hb11]; ring
  inv_mem' {a} ha := by
    have hinv10 : (a⁻¹).val 1 0 = 0 := (borelSubgroup p).inv_mem ha.2.1
    have h00 : (a⁻¹ * a).val 0 0 = 1 := by simp
    have h11 : (a * a⁻¹).val 1 1 = 1 := by simp
    rw [gl_mul_apply, ha.1, ha.2.1] at h00
    rw [gl_mul_apply, ha.2.1, ha.2.2] at h11
    refine ⟨?_, hinv10, ?_⟩
    · simpa using h00
    · simpa using h11

private def upperMat {p : ℕ} (a b d : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p)
  | 0, 0 => a
  | 0, 1 => b
  | 1, 0 => 0
  | 1, 1 => d

private def mkUpper {p : ℕ} [Fact p.Prime] (a d : (ZMod p)ˣ) (b : ZMod p) :
    GL (Fin 2) (ZMod p) where
  val := upperMat a.val b d.val
  inv := upperMat (a⁻¹).val (-((a⁻¹).val * b * (d⁻¹).val)) (d⁻¹).val
  val_inv := by
    have ha : a.val * (a⁻¹).val = 1 := a.val_inv
    have hd : d.val * (d⁻¹).val = 1 := d.val_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, upperMat, Matrix.one_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
    · rw [mul_zero, add_zero]; exact ha
    · calc
        a.val * -((a⁻¹).val * b * (d⁻¹).val) + b * (d⁻¹).val
            = -((a.val * (a⁻¹).val) * b * (d⁻¹).val) + b * (d⁻¹).val := by ring
        _ = 0 := by rw [ha]; ring
    · ring
    · rw [zero_mul, zero_add]; exact hd
  inv_val := by
    have ha : (a⁻¹).val * a.val = 1 := a.inv_val
    have hd : (d⁻¹).val * d.val = 1 := d.inv_val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, upperMat, Matrix.one_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
    · rw [mul_zero, add_zero]; exact ha
    · calc
        (a⁻¹).val * b + -((a⁻¹).val * b * (d⁻¹).val) * d.val
            = (a⁻¹).val * b - (a⁻¹).val * b * ((d⁻¹).val * d.val) := by ring
        _ = 0 := by rw [hd]; ring
    · ring
    · rw [zero_mul, zero_add]; exact hd

private lemma borel_diag_ne_zero {p : ℕ} [Fact p.Prime] {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ borelSubgroup p) :
    g.val 0 0 ≠ 0 ∧ g.val 1 1 ≠ 0 := by
  have h00 : (g⁻¹ * g).val 0 0 = 1 := by simp
  have h11 : (g * g⁻¹).val 1 1 = 1 := by simp
  rw [gl_mul_apply, hg] at h00
  rw [gl_mul_apply, hg] at h11
  constructor
  · intro h0; rw [h0] at h00; simp at h00
  · intro h0; rw [h0] at h11; simp at h11

private lemma card_unip (p : ℕ) [Fact p.Prime] : Nat.card (unipSubgroup p) = p := by
  let e : ZMod p ≃ unipSubgroup p :=
    { toFun := fun b => ⟨mkUpper 1 1 b, ⟨rfl, rfl, rfl⟩⟩
      invFun := fun g => g.1.val 0 1
      left_inv := fun _ => rfl
      right_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext
        apply Units.ext
        ext i j
        fin_cases i <;> fin_cases j
        · exact hg.1.symm
        · rfl
        · exact hg.2.1.symm
        · exact hg.2.2.symm }
  rw [← Nat.card_congr e, Nat.card_zmod]

private lemma card_borel (p : ℕ) [Fact p.Prime] :
    Nat.card (borelSubgroup p) = (p - 1) * (p - 1) * p := by
  let e : (ZMod p)ˣ × (ZMod p)ˣ × ZMod p ≃ borelSubgroup p :=
    { toFun := fun ⟨a, d, b⟩ => ⟨mkUpper a d b, rfl⟩
      invFun := fun ⟨g, hg⟩ =>
        (Units.mk0 _ (borel_diag_ne_zero hg).1,
         Units.mk0 _ (borel_diag_ne_zero hg).2,
         g.val 0 1)
      left_inv := fun ⟨a, d, b⟩ => by
        refine Prod.ext (Units.ext rfl) (Prod.ext (Units.ext rfl) rfl)
      right_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext
        apply Units.ext
        ext i j
        fin_cases i <;> fin_cases j
        · rfl
        · rfl
        · exact hg.symm
        · rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_units, ZMod.card]
  ring

private lemma normalizer_unip (p : ℕ) [Fact p.Prime] :
    (unipSubgroup p).normalizer = borelSubgroup p := by
  ext g
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro hg
    let u : GL (Fin 2) (ZMod p) := mkUpper 1 1 1
    have hu : u ∈ unipSubgroup p := ⟨rfl, rfl, rfl⟩
    have hconj : g * u * g⁻¹ ∈ unipSubgroup p := (hg u).mp hu
    have hmul : (g * u * g⁻¹) * g = g * u := by group
    have h11 : ((g * u * g⁻¹) * g).val 1 1 = (g * u).val 1 1 :=
      congrArg (fun x : GL (Fin 2) (ZMod p) => x.val 1 1) hmul
    rw [gl_mul_apply (g * u * g⁻¹) g, gl_mul_apply g u, hconj.2.1, hconj.2.2] at h11
    have hu01 : u.val 0 1 = 1 := rfl
    have hu11 : u.val 1 1 = 1 := rfl
    rw [hu01, hu11] at h11
    change g.val 1 0 = 0
    linear_combination -h11
  · intro hg
    have hconj_mem : ∀ x ∈ borelSubgroup p, ∀ h ∈ unipSubgroup p,
        x * h * x⁻¹ ∈ unipSubgroup p := by
      intro x hx h hh
      have hxinv : (x⁻¹).val 1 0 = 0 := (borelSubgroup p).inv_mem hx
      have hx00 : x.val 0 0 * (x⁻¹).val 0 0 = 1 := by
        have hmul00 : (x * x⁻¹).val 0 0 = 1 := by simp
        rw [gl_mul_apply, hxinv] at hmul00
        simpa using hmul00
      have hx11 : x.val 1 1 * (x⁻¹).val 1 1 = 1 := by
        have hmul11 : (x * x⁻¹).val 1 1 = 1 := by simp
        rw [gl_mul_apply, hx] at hmul11
        simpa using hmul11
      have hxh00 : (x * h).val 0 0 = x.val 0 0 := by
        rw [gl_mul_apply, hh.1, hh.2.1]; ring
      have hxh10 : (x * h).val 1 0 = 0 := by
        rw [gl_mul_apply, hx, hh.2.1]; ring
      have hxh11 : (x * h).val 1 1 = x.val 1 1 := by
        rw [gl_mul_apply, hx, hh.2.2]; ring
      refine ⟨?_, ?_, ?_⟩
      · change ((x * h) * x⁻¹).val 0 0 = 1
        rw [gl_mul_apply, hxh00, hxinv]; simpa using hx00
      · change ((x * h) * x⁻¹).val 1 0 = 0
        rw [gl_mul_apply, hxh10, hxinv]; ring
      · change ((x * h) * x⁻¹).val 1 1 = 1
        rw [gl_mul_apply, hxh11, hxh10]; simpa using hx11
    intro h
    constructor
    · exact hconj_mem g hg h
    · intro h'
      have := hconj_mem g⁻¹ ((borelSubgroup p).inv_mem hg) (g * h * g⁻¹) h'
      simpa [mul_assoc] using this

/-- Prove that the number of Sylow $p$-subgroups of $\operatorname{GL}_2(\mathbb{F}_p)$ is $p + 1$.
-/
theorem card_sylow_gl_two_eq_add_one (p : ℕ) [Fact p.Prime] :
    Nat.card (Sylow p <| GL (Fin 2) (ZMod p)) = p + 1 := by
  have hp : p.Prime := Fact.out
  have hcardG : Nat.card (GL (Fin 2) (ZMod p)) = (p + 1) * ((p - 1) * (p - 1) * p) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, Fin.val_one, pow_one, ZMod.card]
    have h1 : 1 ≤ p := hp.one_le
    have h2 : 1 ≤ p ^ 2 := by nlinarith
    have h3 : p ≤ p ^ 2 := by nlinarith
    zify [h1, h2, h3]
    ring
  have hU_card : Nat.card (unipSubgroup p) = p ^ 1 := by
    rw [pow_one, card_unip]
  have hU_pgroup : IsPGroup p (unipSubgroup p) := IsPGroup.of_card hU_card
  have hU_index : (unipSubgroup p).index = (p + 1) * ((p - 1) * (p - 1)) := by
    have hlag := Subgroup.index_mul_card (unipSubgroup p)
    rw [card_unip, hcardG] at hlag
    have hpos : 0 < p := hp.pos
    nlinarith
  have hU_not_dvd : ¬ p ∣ (unipSubgroup p).index := by
    rw [hU_index]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have h1' : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h1
      exact hp.not_dvd_one h1'
    · have h2' : p ∣ p - 1 := by
        rcases hp.dvd_mul.mp h2 with h | h <;> exact h
      have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      have hle : p ≤ p - 1 := Nat.le_of_dvd hpos h2'
      omega
  let P : Sylow p (GL (Fin 2) (ZMod p)) := hU_pgroup.toSylow hU_not_dvd
  rw [Sylow.card_eq_index_normalizer P]
  have hnorm : P.normalizer = borelSubgroup p := normalizer_unip p
  rw [hnorm]
  have hBlag := Subgroup.index_mul_card (borelSubgroup p)
  rw [card_borel, hcardG] at hBlag
  have hBpos : 0 < (p - 1) * (p - 1) * p := by
    have h1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have h2 : 0 < p := hp.pos
    positivity
  exact Nat.eq_of_mul_eq_mul_right hBpos (by linarith)
