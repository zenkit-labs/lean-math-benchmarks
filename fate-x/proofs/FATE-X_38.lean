import Mathlib

open Polynomial DualNumber

/--
Let \( k \) be a field, and let \( R = k[t]/(t^2) \). Set
\[
p(x) = tx^3 + tx^2 - x^2 - x \in R[x].
\]
Let \( S = R[x]/(p) \).
-/
abbrev S (k : Type) [Field k] : Type := ((DualNumber k)[X] ⧸ Ideal.span {((C ε) * X^3 + (C ε) * X^2 - X^2 - X : (DualNumber k)[X])})

/--
\(S\) has a \(R\) module structure inherited from R[x].
-/
noncomputable instance (k : Type) [Field k] : Module (DualNumber k) (S k) := Module.compHom _ C

private lemma span_eq (k : Type) [Field k] :
    Ideal.span {((C ε) * X^3 + (C ε) * X^2 - X^2 - X : (DualNumber k)[X])}
      = Ideal.span {(X^2 + X : (DualNumber k)[X])} := by
  have hsq : ((C (ε : DualNumber k) * X : (DualNumber k)[X]) ^ 2) = 0 := by
    have h : (C (ε : DualNumber k) * C (ε : DualNumber k) : (DualNumber k)[X]) = 0 := by
      rw [← C_mul, DualNumber.eps_mul_eps, C_0]
    calc (C (ε : DualNumber k) * X : (DualNumber k)[X]) ^ 2
        = (C (ε : DualNumber k) * C (ε : DualNumber k)) * X^2 := by ring
      _ = 0 := by rw [h, zero_mul]
  have hp : ((C ε) * X^3 + (C ε) * X^2 - X^2 - X : (DualNumber k)[X]) =
      (C ε * X - 1) * (X^2 + X) := by ring
  have hprod : (-(C ε * X + 1) * (C ε * X - 1) : (DualNumber k)[X]) = 1 := by
    calc (-(C ε * X + 1) * (C ε * X - 1) : (DualNumber k)[X])
        = 1 - (C (ε : DualNumber k) * X) ^ 2 := by ring
      _ = 1 := by rw [hsq, sub_zero]
  have hg : (X^2 + X : (DualNumber k)[X]) =
      (-(C ε * X + 1)) * ((C ε) * X^3 + (C ε) * X^2 - X^2 - X) := by
    rw [hp, ← mul_assoc, hprod, one_mul]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [hp]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [hg]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

private lemma mod_mem_span (k : Type) [Field k] (f : (DualNumber k)[X]) :
    f - (C (f.eval 0) + C (f.eval 0 - f.eval (-1)) * X) ∈
      Ideal.span {(X^2 + X : (DualNumber k)[X])} := by
  let J : Ideal (DualNumber k)[X] := Ideal.span {(X^2 + X : (DualNumber k)[X])}
  have hX2 : (X^2 + X : (DualNumber k)[X]) ∈ J := Ideal.subset_span (Set.mem_singleton _)
  refine Polynomial.induction_on' f (fun p q hp hq => ?_) (fun n a => ?_)
  · have hsum : (p + q) - (C ((p + q).eval 0) + C ((p + q).eval 0 - (p + q).eval (-1)) * X) =
        (p - (C (p.eval 0) + C (p.eval 0 - p.eval (-1)) * X)) +
        (q - (C (q.eval 0) + C (q.eval 0 - q.eval (-1)) * X)) := by
      rw [eval_add, eval_add, C_add,
        show (p.eval 0 + q.eval 0) - (p.eval (-1) + q.eval (-1)) =
          (p.eval 0 - p.eval (-1)) + (q.eval 0 - q.eval (-1)) by ring, C_add]
      ring
    rw [hsum]
    exact J.add_mem hp hq
  · induction n with
    | zero =>
      simp only [monomial_zero_left, eval_C, sub_self, C_0, zero_mul, add_zero, sub_self]
      exact J.zero_mem
    | succ n ihn =>
      have hmon : monomial (n + 1) a = monomial n a * X := by rw [monomial_mul_X]
      rw [hmon]
      set g := monomial n a
      have h1 : X * (g - (C (g.eval 0) + C (g.eval 0 - g.eval (-1)) * X)) ∈ J :=
        J.mul_mem_left X ihn
      have h2 : C (g.eval 0 - g.eval (-1)) * (X^2 + X) ∈ J :=
        J.mul_mem_left _ hX2
      have hdiff : g * X - (C ((g * X).eval 0) + C ((g * X).eval 0 - (g * X).eval (-1)) * X) =
          X * (g - (C (g.eval 0) + C (g.eval 0 - g.eval (-1)) * X)) +
          C (g.eval 0 - g.eval (-1)) * (X^2 + X) := by
        rw [eval_mul, eval_mul, eval_X, eval_X, mul_zero, zero_sub, mul_neg_one, neg_neg, C_0,
          zero_add, C_sub]
        ring
      rw [hdiff]
      exact J.add_mem h1 h2

/--
Let \( k \) be a field, and let \( R = k[t]/(t^2) \). Set
\[
p(x) = tx^3 + tx^2 - x^2 - x \in R[x].
\]
Show that \( S = R[x]/(p) \) is a free \( R \)-module of rank \( 2 \).
-/
theorem free_dualNumber_and_rank_eq_2 (k : Type) [Field k] :
    Module.Free (DualNumber k) (S k) ∧ Module.rank (DualNumber k) (S k) = 2 := by
  let I : Ideal (DualNumber k)[X] :=
    Ideal.span {((C ε) * X^3 + (C ε) * X^2 - X^2 - X : (DualNumber k)[X])}
  have hI : I = Ideal.span {(X^2 + X : (DualNumber k)[X])} := span_eq k
  let φ : (DualNumber k)[X] → (DualNumber k × DualNumber k) :=
    fun f => (f.eval 0, f.eval (-1))
  have hφ_add : ∀ p q, φ (p + q) = φ p + φ q := fun p q =>
    Prod.ext (eval_add) (eval_add)
  have hφ_sub : ∀ p q, φ (p - q) = φ p - φ q := fun p q =>
    Prod.ext (eval_sub p q 0) (eval_sub p q (-1))
  have hφ_ker : ∀ a ∈ I, φ a = 0 := by
    intro a ha
    rw [hI] at ha
    refine Submodule.span_induction (p := fun x _ => φ x = 0) ?_ ?_ ?_ ?_ ha
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      apply Prod.ext
      · change eval 0 (X^2 + X) = 0
        rw [eval_add, eval_pow, eval_X]; ring
      · change eval (-1) (X^2 + X) = 0
        rw [eval_add, eval_pow, eval_X]; ring
    · exact Prod.ext eval_zero eval_zero
    · intro x y _ _ hx hy
      rw [hφ_add, hx, hy, add_zero]
    · intro r x _ hx
      change φ (r * x) = 0
      have hx1 : x.eval 0 = 0 := congrArg Prod.fst hx
      have hx2 : x.eval (-1) = 0 := congrArg Prod.snd hx
      apply Prod.ext
      · change eval 0 (r * x) = 0
        rw [eval_mul, hx1, mul_zero]
      · change eval (-1) (r * x) = 0
        rw [eval_mul, hx2, mul_zero]
  let toFun : S k → (DualNumber k × DualNumber k) :=
    fun s => Quotient.liftOn' s φ (fun a b hab => by
      have hab' : a - b ∈ I :=
        (Submodule.Quotient.eq I).mp (Quotient.sound' hab)
      have h0 : φ (a - b) = 0 := hφ_ker _ hab'
      rw [hφ_sub] at h0
      exact sub_eq_zero.mp h0)
  let invFun : (DualNumber k × DualNumber k) → S k :=
    fun v => Submodule.Quotient.mk (C v.1 + C (v.1 - v.2) * X)
  have hleft : Function.LeftInverse invFun toFun := by
    intro s
    refine Quotient.inductionOn' s fun f => ?_
    change Submodule.Quotient.mk (C (f.eval 0) + C (f.eval 0 - f.eval (-1)) * X) =
      Submodule.Quotient.mk f
    rw [Submodule.Quotient.eq]
    have hmem : f - (C (f.eval 0) + C (f.eval 0 - f.eval (-1)) * X) ∈ I := by
      rw [hI]
      exact mod_mem_span k f
    have hneg := I.neg_mem hmem
    have : -(f - (C (f.eval 0) + C (f.eval 0 - f.eval (-1)) * X)) =
        (C (f.eval 0) + C (f.eval 0 - f.eval (-1)) * X) - f := by ring
    rw [← this]
    exact hneg
  have hright : Function.RightInverse invFun toFun := by
    intro v
    change φ (C v.1 + C (v.1 - v.2) * X) = v
    apply Prod.ext
    · change eval 0 (C v.1 + C (v.1 - v.2) * X) = v.1
      rw [eval_add, eval_mul, eval_C, eval_C, eval_X]; ring
    · change eval (-1) (C v.1 + C (v.1 - v.2) * X) = v.2
      rw [eval_add, eval_mul, eval_C, eval_C, eval_X]; ring
  let e : S k ≃ₗ[DualNumber k] (DualNumber k × DualNumber k) :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_add' := fun x y => by
        refine Quotient.inductionOn₂' x y fun p q => ?_
        exact hφ_add p q
      map_smul' := fun r x => by
        refine Quotient.inductionOn' x fun p => ?_
        change φ (C r * p) = r • φ p
        apply Prod.ext
        · change eval 0 (C r * p) = r * eval 0 p
          rw [eval_mul, eval_C]
        · change eval (-1) (C r * p) = r * eval (-1) p
          rw [eval_mul, eval_C] }
  let e2 : S k ≃ₗ[DualNumber k] (Fin 2 → DualNumber k) :=
    e.trans (LinearEquiv.finTwoArrow (DualNumber k) (DualNumber k)).symm
  refine ⟨Module.Free.of_equiv e2.symm, ?_⟩
  rw [e2.rank_eq, rank_fin_fun]
  norm_num
