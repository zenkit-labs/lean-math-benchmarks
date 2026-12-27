import Mathlib

open Function

set_option autoImplicit false

variable {n : ℕ}

def Adjacent (x y : Fin n × Fin n) : Prop := x ⋖ y ∨ y ⋖ x

abbrev NordicSquare (n : ℕ) := Fin n × Fin n ≃ Fin (n ^ 2)

namespace NordicSquare
variable {sq : NordicSquare n}

def IsValley (sq : NordicSquare n) (x : Fin n × Fin n) : Prop :=
  ∀ ⦃y : Fin n × Fin n⦄, Adjacent x y → sq x ≤ sq y

structure UphillPath (sq : NordicSquare n) extends
    RelSeries {p | Adjacent p.1 p.2 ∧ sq p.1 < sq p.2} where
  head : sq.IsValley toRelSeries.head

namespace UphillPath

lemma toRelSeries_injective : Injective (toRelSeries : sq.UphillPath → RelSeries _) :=
  fun p q ↦ by cases p; congr!

instance [NeZero n] : Inhabited sq.UphillPath where
  default.toRelSeries := .singleton _ <| sq.symm 0
  default.head y _ := by simp

instance : CoeFun sq.UphillPath fun x ↦ Fin (x.length + 1) → Fin n × Fin n where coe f := f.1

lemma strictMono (p : sq.UphillPath) : StrictMono fun x ↦ sq (p x) :=
  Fin.strictMono_iff_lt_succ.2 fun i ↦ (p.toRelSeries.step i).2

lemma length_lt (p : sq.UphillPath) : p.length < n ^ 2 := by
  simpa using Fintype.card_le_of_injective _ p.strictMono.injective

instance : Finite sq.UphillPath :=
  @Finite.of_injective _ {l : List (Fin n × Fin n) // l.length ≤ n ^ 2}
    (List.finite_length_le _ _) (fun p ↦ ⟨p.toList, by simpa using p.length_lt⟩) fun p q hpq ↦
      toRelSeries_injective <| RelSeries.toList_injective congr(($hpq).val)

noncomputable instance : Fintype sq.UphillPath := .ofFinite _

end NordicSquare.UphillPath

abbrev imo_2022_p6_solution : ℕ → ℕ := fun n => 2 * n ^ 2 - 2 * n + 1

lemma fin_covBy_iff {n : ℕ} (a b : Fin n) : a ⋖ b ↔ a.1 + 1 = b.1 := by
  rw [covBy_iff_lt_and_eq_or_eq]
  constructor
  · rintro ⟨hlt, hmid⟩
    by_contra hne
    have hlt' : a.1 + 1 < b.1 := by
      have : a.1 < b.1 := hlt
      omega
    let c : Fin n := ⟨a.1 + 1, lt_trans hlt' b.2⟩
    have hac : a ≤ c := Fin.le_iff_val_le_val.2 (by dsimp [c]; omega)
    have hcb : c ≤ b := Fin.le_iff_val_le_val.2 (by dsimp [c]; omega)
    rcases hmid c hac hcb with h1 | h2
    · have := congrArg Fin.val h1; dsimp [c] at this; omega
    · have := congrArg Fin.val h2; dsimp [c] at this; omega
  · intro heq
    refine ⟨Fin.lt_iff_val_lt_val.2 (by omega), fun c hac hcb => ?_⟩
    have h1 : a.1 ≤ c.1 := hac
    have h2 : c.1 ≤ b.1 := hcb
    by_cases hca : c.1 = a.1
    · left; exact Fin.ext hca
    · right; exact Fin.ext (by omega)

private lemma prod_covBy_iff {n : ℕ} (x y : Fin n × Fin n) :
    x ⋖ y ↔ (x.1.1 + 1 = y.1.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2.1 + 1 = y.2.1) := by
  rw [Prod.covBy_iff, fin_covBy_iff, fin_covBy_iff]
  tauto

private lemma adjacent_symm {n : ℕ} {x y : Fin n × Fin n} (h : Adjacent x y) : Adjacent y x :=
  h.symm

private lemma adjacent_iff {n : ℕ} (x y : Fin n × Fin n) :
    Adjacent x y ↔
      (x.1.1 + 1 = y.1.1 ∧ x.2 = y.2) ∨
      (y.1.1 + 1 = x.1.1 ∧ x.2 = y.2) ∨
      (x.1 = y.1 ∧ x.2.1 + 1 = y.2.1) ∨
      (x.1 = y.1 ∧ y.2.1 + 1 = x.2.1) := by
  unfold Adjacent
  rw [prod_covBy_iff, prod_covBy_iff]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)

private noncomputable def upEdges {n : ℕ} (sq : NordicSquare n) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) := by
  classical
  exact Finset.univ.filter (fun e => Adjacent e.1 e.2 ∧ sq e.1 < sq e.2)

private lemma mem_upEdges {n : ℕ} {sq : NordicSquare n} {e : (Fin n × Fin n) × (Fin n × Fin n)} :
    e ∈ upEdges sq ↔ Adjacent e.1 e.2 ∧ sq e.1 < sq e.2 := by
  classical
  simp [upEdges]

private lemma card_covEdges (n : ℕ) :
    (by
      classical
      exact (Finset.univ.filter (fun e : (Fin n × Fin n) × (Fin n × Fin n) => e.1 ⋖ e.2)).card) =
      2 * n * (n - 1) := by
  classical
  let V := Finset.univ.filter (fun e : (Fin n × Fin n) × (Fin n × Fin n) =>
    e.1.1.1 + 1 = e.2.1.1 ∧ e.1.2 = e.2.2)
  let H := Finset.univ.filter (fun e : (Fin n × Fin n) × (Fin n × Fin n) =>
    e.1.1 = e.2.1 ∧ e.1.2.1 + 1 = e.2.2.1)
  have hunion : Finset.univ.filter (fun e : (Fin n × Fin n) × (Fin n × Fin n) => e.1 ⋖ e.2) =
      V ∪ H := by
    ext e
    simp only [V, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, prod_covBy_iff]
  have hdisj : Disjoint V H := by
    rw [Finset.disjoint_left]
    intro e heV heH
    simp only [V, H, Finset.mem_filter, Finset.mem_univ, true_and] at heV heH
    have : e.1.1.1 = e.2.1.1 := congrArg Fin.val heH.1
    omega
  have hVcard : V.card = (n - 1) * n := by
    have hbij : V.card = (Finset.univ : Finset (Fin (n - 1) × Fin n)).card := by
      refine Finset.card_bij
        (fun e he =>
          let h := (Finset.mem_filter.1 he).2
          (⟨e.1.1.1, by have := e.2.1.2; omega⟩, e.1.2))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb hab
        dsimp only at hab
        have ha' := (Finset.mem_filter.1 ha).2
        have hb' := (Finset.mem_filter.1 hb).2
        have h1 : a.1.1.1 = b.1.1.1 := congrArg (fun p : Fin (n - 1) × Fin n => p.1.1) hab
        have h2 : a.1.2 = b.1.2 := congrArg (fun p : Fin (n - 1) × Fin n => p.2) hab
        exact Prod.ext (Prod.ext (Fin.ext h1) h2)
          (Prod.ext (Fin.ext (by omega)) (by rw [← ha'.2, ← hb'.2, h2]))
      · intro p _
        let a : Fin n × Fin n := (⟨p.1.1, by have := p.1.2; omega⟩, p.2)
        let b : Fin n × Fin n := (⟨p.1.1 + 1, by have := p.1.2; omega⟩, p.2)
        refine ⟨(a, b), ?_, Prod.ext (Fin.ext rfl) rfl⟩
        simp [V, a, b]
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hHcard : H.card = n * (n - 1) := by
    have hbij : H.card = (Finset.univ : Finset (Fin n × Fin (n - 1))).card := by
      refine Finset.card_bij
        (fun e he =>
          let h := (Finset.mem_filter.1 he).2
          (e.1.1, ⟨e.1.2.1, by have := e.2.2.2; omega⟩))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb hab
        dsimp only at hab
        have ha' := (Finset.mem_filter.1 ha).2
        have hb' := (Finset.mem_filter.1 hb).2
        have h1 : a.1.1 = b.1.1 := congrArg (fun p : Fin n × Fin (n - 1) => p.1) hab
        have h2 : a.1.2.1 = b.1.2.1 := congrArg (fun p : Fin n × Fin (n - 1) => p.2.1) hab
        exact Prod.ext (Prod.ext h1 (Fin.ext h2))
          (Prod.ext (by rw [← ha'.1, ← hb'.1, h1]) (Fin.ext (by omega)))
      · intro p _
        let a : Fin n × Fin n := (p.1, ⟨p.2.1, by have := p.2.2; omega⟩)
        let b : Fin n × Fin n := (p.1, ⟨p.2.1 + 1, by have := p.2.2; omega⟩)
        refine ⟨(a, b), ?_, Prod.ext rfl (Fin.ext rfl)⟩
        simp [H, a, b]
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hVcard, hHcard]
  ring

private lemma card_upEdges {n : ℕ} (sq : NordicSquare n) :
    (upEdges sq).card = 2 * n * (n - 1) := by
  classical
  rw [← card_covEdges n]
  refine Finset.card_bij (fun e _ => if e.1 ⋖ e.2 then e else (e.2, e.1)) ?_ ?_ ?_
  · intro e he
    rw [mem_upEdges] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hcov
    · exact hcov
    · rcases he.1 with h1 | h2
      · exact (hcov h1).elim
      · exact h2
  · intro a ha b hb hab
    dsimp only at hab
    rw [mem_upEdges] at ha hb
    split_ifs at hab with h1 h2
    · exact hab
    · exfalso
      have heq1 : a.1 = b.2 := congrArg Prod.fst hab
      have heq2 : a.2 = b.1 := congrArg Prod.snd hab
      have hlt1 := ha.2; have hlt2 := hb.2
      rw [heq1, heq2] at hlt1
      exact lt_asymm hlt1 hlt2
    · exfalso
      have heq1 : a.2 = b.1 := congrArg Prod.fst hab
      have heq2 : a.1 = b.2 := congrArg Prod.snd hab
      have hlt1 := ha.2; have hlt2 := hb.2
      rw [heq1, heq2] at hlt1
      exact lt_asymm hlt1 hlt2
    · exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hne : e.1 ≠ e.2 := ne_of_lt he.lt
    have hsqne : sq e.1 ≠ sq e.2 := fun h => hne (sq.injective h)
    rcases lt_or_gt_of_ne hsqne with hlt | hgt
    · refine ⟨e, mem_upEdges.2 ⟨Or.inl he, hlt⟩, by simp [he]⟩
    · refine ⟨(e.2, e.1), mem_upEdges.2 ⟨Or.inr he, hgt⟩, ?_⟩
      have hnot : ¬ e.2 ⋖ e.1 := fun h => lt_asymm he.lt h.lt
      simp [hnot]

/-! ### Section 2: UphillPath helpers and lower bound -/

private def upholdSnoc {n : ℕ} {sq : NordicSquare n} (p : sq.UphillPath) (v : Fin n × Fin n)
    (h : Adjacent p.toRelSeries.last v ∧ sq p.toRelSeries.last < sq v) : sq.UphillPath where
  toRelSeries := p.toRelSeries.snoc v h
  head := by
    rw [RelSeries.head_snoc]
    exact p.head

private lemma upholdSnoc_last {n : ℕ} {sq : NordicSquare n} (p : sq.UphillPath)
    (v : Fin n × Fin n) (h : Adjacent p.toRelSeries.last v ∧ sq p.toRelSeries.last < sq v) :
    (upholdSnoc p v h).toRelSeries.last = v :=
  RelSeries.last_snoc p.toRelSeries v h

private lemma upholdSnoc_eq_prev {n : ℕ} {sq : NordicSquare n}
    {p₁ p₂ : sq.UphillPath} {v₁ v₂ : Fin n × Fin n}
    {h₁ : Adjacent p₁.toRelSeries.last v₁ ∧ sq p₁.toRelSeries.last < sq v₁}
    {h₂ : Adjacent p₂.toRelSeries.last v₂ ∧ sq p₂.toRelSeries.last < sq v₂}
    (heq : upholdSnoc p₁ v₁ h₁ = upholdSnoc p₂ v₂ h₂) :
    p₁.toRelSeries.last = p₂.toRelSeries.last ∧ v₁ = v₂ := by
  have hv : v₁ = v₂ := by
    have hlast : (upholdSnoc p₁ v₁ h₁).toRelSeries.last = (upholdSnoc p₂ v₂ h₂).toRelSeries.last :=
      congrArg (fun q : sq.UphillPath => q.toRelSeries.last) heq
    rw [upholdSnoc_last, upholdSnoc_last] at hlast
    exact hlast
  have hser : p₁.toRelSeries.snoc v₁ h₁ = p₂.toRelSeries.snoc v₂ h₂ :=
    congrArg NordicSquare.UphillPath.toRelSeries heq
  have hlen : p₁.length = p₂.length := by
    have := congrArg RelSeries.length hser
    exact Nat.succ.inj this
  have hfun : ∀ {r : SetRel (Fin n × Fin n) (Fin n × Fin n)}
      (a b : RelSeries r) (hab : a = b) (i : Fin (a.length + 1)) (j : Fin (b.length + 1)),
      i.1 = j.1 → a i = b j := by
    rintro _ a _ rfl i j hij; congr 1; exact Fin.ext hij
  have hp : p₁.toRelSeries.last = p₂.toRelSeries.last := by
    have h1 := RelSeries.snoc_castSucc p₁.toRelSeries v₁ h₁ (Fin.last p₁.length)
    have h2 := RelSeries.snoc_castSucc p₂.toRelSeries v₂ h₂ (Fin.last p₂.length)
    change p₁.toRelSeries (Fin.last p₁.length) = p₂.toRelSeries (Fin.last p₂.length)
    rw [← h1, ← h2]
    exact hfun _ _ hser (Fin.castSucc (Fin.last p₁.length)) (Fin.castSucc (Fin.last p₂.length))
      (by simp [hlen])
  exact ⟨hp, hv⟩

private def upholdEraseLast {n : ℕ} {sq : NordicSquare n} (p : sq.UphillPath) : sq.UphillPath where
  toRelSeries := p.toRelSeries.eraseLast
  head := by
    have hhead : p.toRelSeries.eraseLast.head = p.toRelSeries.head := by
      change p.toRelSeries (Fin.castLE (Nat.succ_le_succ (Nat.sub_le p.length 1)) 0) = p.toRelSeries 0
      congr 1
    rw [hhead]
    exact p.head

private lemma exists_uphillPath_ending_at {n : ℕ} (sq : NordicSquare n) (u : Fin n × Fin n) :
    ∃ p : sq.UphillPath, p.toRelSeries.last = u := by
  suffices ∀ (k : ℕ) (u : Fin n × Fin n), (sq u).1 = k → ∃ p : sq.UphillPath, p.toRelSeries.last = u by
    exact this (sq u).1 u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hku
    by_cases hval : sq.IsValley u
    · refine ⟨⟨RelSeries.singleton _ u, by simpa using hval⟩, by simp⟩
    · simp only [NordicSquare.IsValley, not_forall, not_le] at hval
      obtain ⟨w, hadj, hlt⟩ := hval
      have hlt_val : (sq w).1 < k := by rw [← hku]; exact hlt
      obtain ⟨p, hp⟩ := ih (sq w).1 hlt_val w rfl
      have hrel : Adjacent p.toRelSeries.last u ∧ sq p.toRelSeries.last < sq u := by
        rw [hp]; exact ⟨adjacent_symm hadj, hlt⟩
      exact ⟨upholdSnoc p u hrel, upholdSnoc_last p u hrel⟩

private noncomputable def edgePathMap {n : ℕ} [NeZero n] (sq : NordicSquare n) :
    Option (upEdges sq) → sq.UphillPath := fun
  | none => default
  | some ⟨(u, v), he⟩ =>
    let p := Classical.choose (exists_uphillPath_ending_at sq u)
    let hp : p.toRelSeries.last = u := Classical.choose_spec (exists_uphillPath_ending_at sq u)
    have he' : Adjacent u v ∧ sq u < sq v := mem_upEdges.1 he
    upholdSnoc p v (hp.symm ▸ he')

private lemma edgePathMap_injective {n : ℕ} [NeZero n] (sq : NordicSquare n) :
    Injective (edgePathMap sq) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some e =>
      rcases e with ⟨⟨u, v⟩, he⟩
      have hlen := congrArg (fun q : sq.UphillPath => q.length) hab
      dsimp only [edgePathMap] at hlen
      change 0 = _ + 1 at hlen
      omega
  | some e₁ =>
    cases b with
    | none =>
      rcases e₁ with ⟨⟨u, v⟩, he⟩
      have hlen := congrArg (fun q : sq.UphillPath => q.length) hab
      dsimp only [edgePathMap] at hlen
      change _ + 1 = 0 at hlen
      omega
    | some e₂ =>
      rcases e₁ with ⟨⟨u₁, v₁⟩, he₁⟩
      rcases e₂ with ⟨⟨u₂, v₂⟩, he₂⟩
      congr 1
      apply Subtype.ext
      dsimp only [edgePathMap] at hab
      obtain ⟨hlast_p, hv⟩ := upholdSnoc_eq_prev hab
      have hp₁ : (Classical.choose (exists_uphillPath_ending_at sq u₁)).toRelSeries.last = u₁ :=
        Classical.choose_spec (exists_uphillPath_ending_at sq u₁)
      have hp₂ : (Classical.choose (exists_uphillPath_ending_at sq u₂)).toRelSeries.last = u₂ :=
        Classical.choose_spec (exists_uphillPath_ending_at sq u₂)
      exact Prod.ext (hp₁.symm.trans (hlast_p.trans hp₂)) hv

private lemma imo_2022_p6_lower {n : ℕ} (hn : n > 0) (sq : NordicSquare n) :
    2 * n ^ 2 - 2 * n + 1 ≤ Fintype.card sq.UphillPath := by
  classical
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hcard := Fintype.card_le_of_injective (edgePathMap sq) (edgePathMap_injective sq)
  rw [Fintype.card_option, Fintype.card_coe, card_upEdges sq] at hcard
  have halg : 2 * n ^ 2 - 2 * n + 1 = 2 * n * (n - 1) + 1 := by
    cases n with
    | zero => omega
    | succ m =>
      have : 2 * (m + 1) ^ 2 - 2 * (m + 1) = 2 * (m + 1) * m := by
        have h1 : 2 * (m + 1) ^ 2 = 2 * (m + 1) * m + 2 * (m + 1) := by ring
        omega
      simp only [Nat.add_sub_cancel]
      omega
  omega

/-! ### Section 3: Explicit magic tree construction for upper bound -/

private def magicShift (n : ℕ) : ℕ := if n % 3 = 0 then 2 else 0

private def isPeak (n : ℕ) (x : Fin n × Fin n) : Bool :=
  let r := (x.1.1 + magicShift n) % 6
  if r = 0 then false
  else if r = 1 ∨ r = 5 then decide (x.2.1 % 2 = 1)
  else if r = 2 ∨ r = 4 then decide (x.2.1 % 2 = 0 ∧ 2 ≤ x.2.1)
  else decide (x.2.1 = 0)

private def magicRoot (n : ℕ) (hn : n > 0) : Fin n × Fin n :=
  if h : n % 3 = 0 then
    (⟨1, by omega⟩, ⟨1, by omega⟩)
  else
    (⟨0, hn⟩, ⟨0, hn⟩)

private def magicDepth (n : ℕ) (x : Fin n × Fin n) : ℕ :=
  let s := magicShift n
  let b := (x.1.1 + s) / 6
  let r := (x.1.1 + s) % 6
  if r = 0 then 10 * b + x.2.1
  else if r = 1 then if x.2.1 = 0 then 10 * b + 1 else 10 * b + x.2.1 + 1
  else if r = 2 then
    if x.1.1 = 0 then
      if x.2.1 = 1 then 5
      else if x.2.1 = 0 then 6
      else 3 + x.2.1 + 1
    else
      if x.2.1 = 0 then 10 * b + 2
      else if x.2.1 = 1 then 10 * b + 3
      else 10 * b + 3 + x.2.1 + 1
  else if r = 3 then 10 * b + 3 + x.2.1
  else if r = 4 then
    if x.2.1 = 1 then 10 * b + 5
    else if x.2.1 = 0 then 10 * b + 6
    else 10 * b + 3 + x.2.1 + 1
  else
    if x.2.1 = 0 then 10 * b + 7
    else 10 * (b + 1) + x.2.1 + 1

private lemma magicDepth_r0 {n : ℕ} {x : Fin n × Fin n} (h : (x.1.1 + magicShift n) % 6 = 0) :
    magicDepth n x = 10 * ((x.1.1 + magicShift n) / 6) + x.2.1 := by
  simp [magicDepth, h]

private lemma magicDepth_r1 {n : ℕ} {x : Fin n × Fin n} (h : (x.1.1 + magicShift n) % 6 = 1) :
    magicDepth n x = if x.2.1 = 0 then 10 * ((x.1.1 + magicShift n) / 6) + 1
      else 10 * ((x.1.1 + magicShift n) / 6) + x.2.1 + 1 := by
  simp [magicDepth, h]

private lemma magicDepth_r2 {n : ℕ} {x : Fin n × Fin n} (h : (x.1.1 + magicShift n) % 6 = 2) :
    magicDepth n x = if x.1.1 = 0 then
      (if x.2.1 = 1 then 5 else if x.2.1 = 0 then 6 else 3 + x.2.1 + 1)
    else
      (if x.2.1 = 0 then 10 * ((x.1.1 + magicShift n) / 6) + 2
       else if x.2.1 = 1 then 10 * ((x.1.1 + magicShift n) / 6) + 3
       else 10 * ((x.1.1 + magicShift n) / 6) + 3 + x.2.1 + 1) := by
  simp [magicDepth, h]

private lemma magicDepth_r3 {n : ℕ} {x : Fin n × Fin n} (h : (x.1.1 + magicShift n) % 6 = 3) :
    magicDepth n x = 10 * ((x.1.1 + magicShift n) / 6) + 3 + x.2.1 := by
  simp [magicDepth, h]

private lemma magicDepth_r4 {n : ℕ} {x : Fin n × Fin n} (h : (x.1.1 + magicShift n) % 6 = 4) :
    magicDepth n x = if x.2.1 = 1 then 10 * ((x.1.1 + magicShift n) / 6) + 5
      else if x.2.1 = 0 then 10 * ((x.1.1 + magicShift n) / 6) + 6
      else 10 * ((x.1.1 + magicShift n) / 6) + 3 + x.2.1 + 1 := by
  simp [magicDepth, h]

private lemma magicDepth_r5 {n : ℕ} {x : Fin n × Fin n} (h : (x.1.1 + magicShift n) % 6 = 5) :
    magicDepth n x = if x.2.1 = 0 then 10 * ((x.1.1 + magicShift n) / 6) + 7
      else 10 * ((x.1.1 + magicShift n) / 6 + 1) + x.2.1 + 1 := by
  simp [magicDepth, h]

private def magicParent (n : ℕ) (hn : n > 0) (x : Fin n × Fin n) : Fin n × Fin n :=
  let s := magicShift n
  let r := (x.1.1 + s) % 6
  if r = 0 then
    if _ : x.2.1 = 0 then
      if hi : 0 < x.1.1 then (⟨x.1.1 - 1, by omega⟩, x.2) else x
    else (x.1, ⟨x.2.1 - 1, by omega⟩)
  else if r = 1 then
    if hi : 0 < x.1.1 then (⟨x.1.1 - 1, by omega⟩, x.2) else x
  else if r = 2 then
    if _ : x.1.1 = 0 then
      if _ : x.2.1 = 0 then
        if h1 : 1 < n then (x.1, ⟨1, h1⟩) else x
      else
        if h1 : x.1.1 + 1 < n then (⟨x.1.1 + 1, h1⟩, x.2) else x
    else
      if _ : x.2.1 = 0 then (⟨x.1.1 - 1, by omega⟩, x.2)
      else if _ : x.2.1 = 1 then (x.1, ⟨0, hn⟩)
      else if h1 : x.1.1 + 1 < n then (⟨x.1.1 + 1, h1⟩, x.2) else x
  else if r = 3 then
    if _ : x.2.1 = 1 then
      if hi : 0 < x.1.1 then (⟨x.1.1 - 1, by omega⟩, x.2) else x
    else if _ : 0 < x.2.1 then (x.1, ⟨x.2.1 - 1, by omega⟩) else x
  else if r = 4 then
    if _ : x.2.1 = 0 then
      if h1 : 1 < n then (x.1, ⟨1, h1⟩) else x
    else if hi : 0 < x.1.1 then (⟨x.1.1 - 1, by omega⟩, x.2) else x
  else
    if _ : x.2.1 = 0 then
      if hi : 0 < x.1.1 then (⟨x.1.1 - 1, by omega⟩, x.2) else x
    else if h1 : x.1.1 + 1 < n then (⟨x.1.1 + 1, h1⟩, x.2) else x

private lemma peak_no_adj_peak {n : ℕ} {u v : Fin n × Fin n}
    (hadj : Adjacent u v) (hu : isPeak n u = true) : isPeak n v = false := by
  rw [adjacent_iff] at hadj
  simp only [isPeak] at hu ⊢
  set s := magicShift n
  have hru_lt : (u.1.1 + s) % 6 < 6 := Nat.mod_lt _ (by omega)
  generalize hru : (u.1.1 + s) % 6 = ru at *
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv2 : v.2.1 = u.2.1 := congrArg Fin.val h2.symm
    have hrv : (v.1.1 + s) % 6 = (ru + 1) % 6 := by omega
    rw [hrv, hv2]
    interval_cases ru <;> simp_all
    omega
  · have hv2 : v.2.1 = u.2.1 := congrArg Fin.val h2.symm
    have hrv : (v.1.1 + s) % 6 = (ru + 5) % 6 := by omega
    rw [hrv, hv2]
    interval_cases ru <;> simp_all
    omega
  · have hv1 : v.1.1 = u.1.1 := congrArg Fin.val h1.symm
    rw [hv1, hru]
    interval_cases ru <;> simp_all <;> omega
  · have hv1 : v.1.1 = u.1.1 := congrArg Fin.val h1.symm
    rw [hv1, hru]
    interval_cases ru <;> simp_all <;> omega

private lemma peak_has_adj {n : ℕ} (hn : n > 0) {u : Fin n × Fin n}
    (hu : isPeak n u = true) : ∃ v : Fin n × Fin n, Adjacent u v := by
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : u.1.1 = 0 := by omega
    simp [isPeak, magicShift] at hu
  · have hn2 : 2 ≤ n := by omega
    by_cases hu0 : u.1.1 = 0
    · refine ⟨(⟨1, by omega⟩, u.2), ?_⟩
      rw [adjacent_iff]; left; exact ⟨by dsimp; omega, rfl⟩
    · refine ⟨(⟨u.1.1 - 1, by omega⟩, u.2), ?_⟩
      rw [adjacent_iff]; right; left; exact ⟨by dsimp; omega, rfl⟩

private lemma magicRoot_not_peak (n : ℕ) (hn : n > 0) :
    isPeak n (magicRoot n hn) = false := by
  unfold isPeak magicRoot magicShift
  split_ifs <;> simp

-- Unified shift-parameterized helper for magicParent_valid
private lemma magicParent_valid {n : ℕ} (hn : n > 0) {u : Fin n × Fin n}
    (hnp : isPeak n u = false) (hne : u ≠ magicRoot n hn) :
    Adjacent (magicParent n hn u) u ∧
    isPeak n (magicParent n hn u) = false ∧
    magicDepth n (magicParent n hn u) < magicDepth n u := by
  have hu1 : u.1.1 < n := u.1.2
  have hu2 : u.2.1 < n := u.2.2
  have hne' : ¬ (u.1.1 = (magicRoot n hn).1.1 ∧ u.2.1 = (magicRoot n hn).2.1) := by
    rintro ⟨h1, h2⟩; exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
  set s := magicShift n
  have hs_cases : (s = 2 ∧ n % 3 = 0 ∧ 3 ≤ n ∧ (magicRoot n hn).1.1 = 1 ∧ (magicRoot n hn).2.1 = 1) ∨
      (s = 0 ∧ n % 3 ≠ 0 ∧ (magicRoot n hn).1.1 = 0 ∧ (magicRoot n hn).2.1 = 0) := by
    by_cases hm3 : n % 3 = 0
    · left; exact ⟨by simp [s, magicShift, hm3], hm3, by omega,
        by simp [magicRoot, hm3], by simp [magicRoot, hm3]⟩
    · right; exact ⟨by simp [s, magicShift, hm3], hm3,
        by simp [magicRoot, hm3], by simp [magicRoot, hm3]⟩
  -- Key property of n + s: (n + s) % 3 ≠ 0, so the last row never has r = 2 or r = 5!
  have hlast_not25 : (u.1.1 + s) % 6 = 2 ∨ (u.1.1 + s) % 6 = 5 → u.1.1 + 1 < n := by
    intro h25
    rcases hs_cases with ⟨hs, hm3, _, _, _⟩ | ⟨hs, hm3, _, _⟩ <;> omega
  -- Helper lemmas for moving up/down/left/right
  have hadj_up : ∀ (hi : 0 < u.1.1), Adjacent (⟨u.1.1 - 1, by omega⟩, u.2) u := fun hi => by
    rw [adjacent_iff]; left; exact ⟨by dsimp; omega, rfl⟩
  have hadj_dn : ∀ (hi : u.1.1 + 1 < n), Adjacent (⟨u.1.1 + 1, hi⟩, u.2) u := fun hi => by
    rw [adjacent_iff]; right; left; exact ⟨rfl, rfl⟩
  have hadj_lt : ∀ (hj : 0 < u.2.1), Adjacent (u.1, ⟨u.2.1 - 1, by omega⟩) u := fun hj => by
    rw [adjacent_iff]; right; right; left; exact ⟨rfl, by dsimp; omega⟩
  have hadj_rt : ∀ (hj : u.2.1 + 1 < n), Adjacent (u.1, ⟨u.2.1 + 1, hj⟩) u := fun hj => by
    rw [adjacent_iff]; right; right; right; exact ⟨rfl, rfl⟩
  have hru_lt : (u.1.1 + s) % 6 < 6 := Nat.mod_lt _ (by omega)
  generalize hr : (u.1.1 + s) % 6 = r at *
  have hnp' : isPeak n u = false := hnp
  simp only [isPeak, show (u.1.1 + magicShift n) % 6 = r from hr] at hnp'
  interval_cases r
  · -- r = 0
    have hr' : (u.1.1 + magicShift n) % 6 = 0 := hr
    by_cases hj0 : u.2.1 = 0
    · have hi0 : 0 < u.1.1 := by
        rcases hs_cases with ⟨hs, _, _, _, _⟩ | ⟨hs, _, hr1, hr2⟩
        · omega
        · by_contra h; apply hne'; omega
      have hp : magicParent n hn u = (⟨u.1.1 - 1, by omega⟩, u.2) := by
        simp [magicParent, hr', hj0, hi0]
      rw [hp]
      have hmod : (u.1.1 - 1 + magicShift n) % 6 = 5 := by change (u.1.1 - 1 + s) % 6 = 5; omega
      have hdiv : (u.1.1 - 1 + magicShift n) / 6 + 1 = (u.1.1 + magicShift n) / 6 := by
        change (u.1.1 - 1 + s) / 6 + 1 = (u.1.1 + s) / 6; omega
      refine ⟨hadj_up hi0, by simp [isPeak, hmod, hj0], ?_⟩
      rw [magicDepth_r5 hmod, magicDepth_r0 hr']; simp only [hj0, ↓reduceIte]; omega
    · have hp : magicParent n hn u = (u.1, ⟨u.2.1 - 1, by omega⟩) := by
        simp [magicParent, hr', hj0]
      rw [hp]
      refine ⟨hadj_lt (by omega), by simp [isPeak, hr'], ?_⟩
      rw [magicDepth_r0 (x := (u.1, ⟨u.2.1 - 1, by omega⟩)) hr', magicDepth_r0 hr']; dsimp only; omega
  · -- r = 1
    have hr' : (u.1.1 + magicShift n) % 6 = 1 := hr
    have hje : u.2.1 % 2 = 0 := by simpa using hnp'
    have hi0 : 0 < u.1.1 := by
      rcases hs_cases with ⟨hs, _, _, _, _⟩ | ⟨hs, _, _, _⟩ <;> omega
    have hp : magicParent n hn u = (⟨u.1.1 - 1, by omega⟩, u.2) := by
      simp [magicParent, hr', hi0]
    rw [hp]
    have hmod : (u.1.1 - 1 + magicShift n) % 6 = 0 := by change (u.1.1 - 1 + s) % 6 = 0; omega
    have hdiv : (u.1.1 - 1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 := by
      change (u.1.1 - 1 + s) / 6 = (u.1.1 + s) / 6; omega
    refine ⟨hadj_up hi0, by simp [isPeak, hmod], ?_⟩
    rw [magicDepth_r0 (x := (⟨u.1.1 - 1, by omega⟩, u.2)) hmod, magicDepth_r1 hr']
    dsimp only; split_ifs <;> omega
  · -- r = 2
    have hr' : (u.1.1 + magicShift n) % 6 = 2 := hr
    have hjcond : u.2.1 = 0 ∨ u.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, true_or,
        decide_eq_false_iff_not, not_and, not_le] at hnp'
      omega
    have h1n : u.1.1 + 1 < n := hlast_not25 (Or.inl rfl)
    by_cases hi0 : u.1.1 = 0
    · have hsh2 : magicShift n % 6 = 2 := by
        have : (0 + magicShift n) % 6 = 2 := by rw [← hi0]; exact hr'
        simpa using this
      have hsh2_eq : magicShift n = 2 := by
        rcases hs_cases with ⟨hs, _⟩ | ⟨hs, _⟩ <;> change s = 2 <;> omega
      have h1lt : 1 < n := by omega
      by_cases hj0 : u.2.1 = 0
      · have hp : magicParent n hn u = (u.1, ⟨1, h1lt⟩) := by
          simp [magicParent, hsh2, hi0, hj0, h1lt]
        rw [hp]
        have hadj' : Adjacent (u.1, ⟨1, h1lt⟩) u := by
          have : (⟨1, h1lt⟩ : Fin n) = ⟨u.2.1 + 1, by omega⟩ := Fin.ext (show 1 = u.2.1 + 1 by omega)
          rw [this]; exact hadj_rt (by omega)
        refine ⟨hadj', by simp [isPeak, hsh2, hi0], ?_⟩
        rw [magicDepth_r2 (x := (u.1, ⟨1, h1lt⟩)) hr', magicDepth_r2 hr']
        simp [hi0, hj0]
      · have hp : magicParent n hn u = (⟨u.1.1 + 1, h1n⟩, u.2) := by
          simp [magicParent, hsh2, hi0, hj0, h1lt]
        rw [hp]
        have hmod : (u.1.1 + 1 + magicShift n) % 6 = 3 := by rw [hi0, hsh2_eq]
        have hdiv : (u.1.1 + 1 + magicShift n) / 6 = 0 := by rw [hi0, hsh2_eq]
        refine ⟨hadj_dn h1n, by simp [isPeak, hmod, hj0], ?_⟩
        rw [magicDepth_r3 (x := (⟨u.1.1 + 1, h1n⟩, u.2)) hmod, magicDepth_r2 hr']
        dsimp only; simp only [hi0, hj0, ↓reduceIte]
        split_ifs <;> omega
    · by_cases hj0 : u.2.1 = 0
      · have hp : magicParent n hn u = (⟨u.1.1 - 1, by omega⟩, u.2) := by
          simp [magicParent, hr', hi0, hj0]
        rw [hp]
        have hmod : (u.1.1 - 1 + magicShift n) % 6 = 1 := by change (u.1.1 - 1 + s) % 6 = 1; omega
        have hdiv : (u.1.1 - 1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 := by
          change (u.1.1 - 1 + s) / 6 = (u.1.1 + s) / 6; omega
        refine ⟨hadj_up (by omega), by simp [isPeak, hmod, hj0], ?_⟩
        rw [magicDepth_r1 hmod, magicDepth_r2 hr']
        simp only [hi0, hj0, ↓reduceIte]; omega
      · by_cases hj1 : u.2.1 = 1
        · have hp : magicParent n hn u = (u.1, ⟨0, hn⟩) := by
            simp [magicParent, hr', hi0, hj1]
          rw [hp]
          have hadj' : Adjacent (u.1, ⟨0, hn⟩) u := by
            have : (⟨0, hn⟩ : Fin n) = ⟨u.2.1 - 1, by omega⟩ := Fin.ext (show 0 = u.2.1 - 1 by omega)
            rw [this]; exact hadj_lt (by omega)
          refine ⟨hadj', by simp [isPeak, hr'], ?_⟩
          rw [magicDepth_r2 (x := (u.1, ⟨0, hn⟩)) hr', magicDepth_r2 hr']
          dsimp only; simp only [hi0, hj1, ↓reduceIte, one_ne_zero]; omega
        · have hp : magicParent n hn u = (⟨u.1.1 + 1, h1n⟩, u.2) := by
            simp [magicParent, hr', hi0, hj0, hj1, h1n]
          rw [hp]
          have hmod : (u.1.1 + 1 + magicShift n) % 6 = 3 := by change (u.1.1 + 1 + s) % 6 = 3; omega
          have hdiv : (u.1.1 + 1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 := by
            change (u.1.1 + 1 + s) / 6 = (u.1.1 + s) / 6; omega
          refine ⟨hadj_dn h1n, by simp [isPeak, hmod, hj0], ?_⟩
          rw [magicDepth_r3 hmod, magicDepth_r2 hr']
          simp only [hi0, hj0, hj1, ↓reduceIte]; omega
  · -- r = 3
    have hr' : (u.1.1 + magicShift n) % 6 = 3 := hr
    have hjne0 : u.2.1 ≠ 0 := by simpa using hnp'
    by_cases hj1 : u.2.1 = 1
    · have hi0 : 0 < u.1.1 := by
        rcases hs_cases with ⟨hs, _, _, _, _⟩ | ⟨hs, _, _, _⟩ <;> omega
      have him1_ne0 : u.1.1 - 1 ≠ 0 := by
        rcases hs_cases with ⟨hs, _, _, hr1, hr2⟩ | ⟨hs, _, _, _⟩
        · by_contra h; apply hne'; omega
        · omega
      have hp : magicParent n hn u = (⟨u.1.1 - 1, by omega⟩, u.2) := by
        simp [magicParent, hr', hj1, hi0]
      rw [hp]
      have hmod : (u.1.1 - 1 + magicShift n) % 6 = 2 := by change (u.1.1 - 1 + s) % 6 = 2; omega
      have hdiv : (u.1.1 - 1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 := by
        change (u.1.1 - 1 + s) / 6 = (u.1.1 + s) / 6; omega
      refine ⟨hadj_up hi0, by simp [isPeak, hmod, hj1], ?_⟩
      rw [magicDepth_r2 hmod, magicDepth_r3 hr']
      simp only [him1_ne0, hj1, ↓reduceIte, one_ne_zero]; omega
    · have hjpos : 0 < u.2.1 := by omega
      have hp : magicParent n hn u = (u.1, ⟨u.2.1 - 1, by omega⟩) := by
        simp [magicParent, hr', hj1, hjpos]
      rw [hp]
      refine ⟨hadj_lt hjpos, ?_, ?_⟩
      · simp only [isPeak, hr', OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self,
          decide_eq_false_iff_not]; omega
      · rw [magicDepth_r3 (x := (u.1, ⟨u.2.1 - 1, by omega⟩)) hr', magicDepth_r3 hr']; dsimp only; omega
  · -- r = 4
    have hr' : (u.1.1 + magicShift n) % 6 = 4 := hr
    have hjcond : u.2.1 = 0 ∨ u.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, or_true,
        decide_eq_false_iff_not, not_and, not_le] at hnp'
      omega
    by_cases hj0 : u.2.1 = 0
    · have h1lt : 1 < n := by
        rcases hs_cases with ⟨hs, _, _, _, _⟩ | ⟨hs, _, _, _⟩ <;> omega
      have hp : magicParent n hn u = (u.1, ⟨1, h1lt⟩) := by
        simp [magicParent, hr', hj0, h1lt]
      rw [hp]
      have hadj' : Adjacent (u.1, ⟨1, h1lt⟩) u := by
        have : (⟨1, h1lt⟩ : Fin n) = ⟨u.2.1 + 1, by omega⟩ := Fin.ext (show 1 = u.2.1 + 1 by omega)
        rw [this]; exact hadj_rt (by omega)
      refine ⟨hadj', by simp [isPeak, hr'], ?_⟩
      rw [magicDepth_r4 (x := (u.1, ⟨1, h1lt⟩)) hr', magicDepth_r4 hr']
      dsimp only; simp only [hj0, ↓reduceIte, zero_ne_one]; omega
    · have hi0 : 0 < u.1.1 := by
        rcases hs_cases with ⟨hs, _, _, _, _⟩ | ⟨hs, _, _, _⟩ <;> omega
      have hp : magicParent n hn u = (⟨u.1.1 - 1, by omega⟩, u.2) := by
        simp [magicParent, hr', hj0, hi0]
      rw [hp]
      have hmod : (u.1.1 - 1 + magicShift n) % 6 = 3 := by change (u.1.1 - 1 + s) % 6 = 3; omega
      have hdiv : (u.1.1 - 1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 := by
        change (u.1.1 - 1 + s) / 6 = (u.1.1 + s) / 6; omega
      refine ⟨hadj_up hi0, by simp [isPeak, hmod, hj0], ?_⟩
      rw [magicDepth_r3 hmod, magicDepth_r4 hr']
      simp only [hj0, ↓reduceIte]; split_ifs <;> omega
  · -- r = 5
    have hr' : (u.1.1 + magicShift n) % 6 = 5 := hr
    have hje : u.2.1 % 2 = 0 := by simpa using hnp'
    by_cases hj0 : u.2.1 = 0
    · have hi0 : 0 < u.1.1 := by
        rcases hs_cases with ⟨hs, _, _, _, _⟩ | ⟨hs, _, _, _⟩ <;> omega
      have hp : magicParent n hn u = (⟨u.1.1 - 1, by omega⟩, u.2) := by
        simp [magicParent, hr', hj0, hi0]
      rw [hp]
      have hmod : (u.1.1 - 1 + magicShift n) % 6 = 4 := by change (u.1.1 - 1 + s) % 6 = 4; omega
      have hdiv : (u.1.1 - 1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 := by
        change (u.1.1 - 1 + s) / 6 = (u.1.1 + s) / 6; omega
      refine ⟨hadj_up hi0, by simp [isPeak, hmod, hj0], ?_⟩
      rw [magicDepth_r4 hmod, magicDepth_r5 hr']
      simp only [hj0, ↓reduceIte, zero_ne_one]; omega
    · have h1n : u.1.1 + 1 < n := hlast_not25 (Or.inr rfl)
      have hp : magicParent n hn u = (⟨u.1.1 + 1, h1n⟩, u.2) := by
        simp [magicParent, hr', hj0, h1n]
      rw [hp]
      have hmod : (u.1.1 + 1 + magicShift n) % 6 = 0 := by change (u.1.1 + 1 + s) % 6 = 0; omega
      have hdiv : (u.1.1 + 1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 + 1 := by
        change (u.1.1 + 1 + s) / 6 = (u.1.1 + s) / 6 + 1; omega
      refine ⟨hadj_dn h1n, by simp [isPeak, hmod], ?_⟩
      rw [magicDepth_r0 hmod, magicDepth_r5 hr']
      simp only [hj0, ↓reduceIte]; omega

private lemma magicShift_cases (n : ℕ) (hn : n > 0) :
    (magicShift n = 2 ∧ n % 3 = 0 ∧ 3 ≤ n ∧ (magicRoot n hn).1.1 = 1 ∧ (magicRoot n hn).2.1 = 1) ∨
    (magicShift n = 0 ∧ n % 3 ≠ 0 ∧ (magicRoot n hn).1.1 = 0 ∧ (magicRoot n hn).2.1 = 0) := by
  by_cases hm3 : n % 3 = 0
  · left; exact ⟨by simp [magicShift, hm3], hm3, by omega,
      by simp [magicRoot, hm3], by simp [magicRoot, hm3]⟩
  · right; exact ⟨by simp [magicShift, hm3], hm3,
      by simp [magicRoot, hm3], by simp [magicRoot, hm3]⟩

private lemma magicParent_unique_above {n : ℕ} (hn : n > 0) {u v : Fin n × Fin n}
    (hu : isPeak n u = false) (hv : isPeak n v = false)
    (h1 : v.1.1 + 1 = u.1.1) (h2 : v.2 = u.2) (hdep : magicDepth n v ≤ magicDepth n u) :
    u ≠ magicRoot n hn ∧ v = magicParent n hn u := by
  have hu1 : u.1.1 < n := u.1.2
  have hv2e : v.2.1 = u.2.1 := congrArg Fin.val h2
  have hi0 : 0 < u.1.1 := by omega
  have hs_cases := magicShift_cases n hn
  have hne_root_of_row : u.1.1 ≠ (magicRoot n hn).1.1 → u ≠ magicRoot n hn := fun h heq =>
    h (congrArg (fun p => p.1.1) heq)
  have hru_lt : (u.1.1 + magicShift n) % 6 < 6 := Nat.mod_lt _ (by omega)
  generalize hr : (u.1.1 + magicShift n) % 6 = r at *
  interval_cases r
  · have hvm : (v.1.1 + magicShift n) % 6 = 5 := by omega
    have hvd : (v.1.1 + magicShift n) / 6 + 1 = (u.1.1 + magicShift n) / 6 := by omega
    rw [magicDepth_r5 hvm, magicDepth_r0 hr, hv2e] at hdep
    by_cases hj0 : u.2.1 = 0
    · refine ⟨hne_root_of_row (by rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, hr1, _⟩ <;> omega), ?_⟩
      rw [show magicParent n hn u = (⟨u.1.1 - 1, by omega⟩, u.2) by
        simp [magicParent, hr, hj0, hi0]]
      exact Prod.ext (Fin.ext (by dsimp; omega)) h2
    · simp only [hj0, ↓reduceIte] at hdep; omega
  · refine ⟨hne_root_of_row (by rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, hr1, _⟩ <;> omega), ?_⟩
    rw [show magicParent n hn u = (⟨u.1.1 - 1, by omega⟩, u.2) by
      simp [magicParent, hr, hi0]]
    exact Prod.ext (Fin.ext (by dsimp; omega)) h2
  · have hvm : (v.1.1 + magicShift n) % 6 = 1 := by omega
    simp only [isPeak, hr] at hu
    simp only [isPeak, hvm, hv2e] at hv
    have hje : u.2.1 % 2 = 0 := by simpa using hv
    have hjcond : u.2.1 = 0 ∨ u.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, true_or,
        decide_eq_false_iff_not, not_and, not_le] at hu; omega
    have hj0 : u.2.1 = 0 := by omega
    have hi_ne0 : u.1.1 ≠ 0 := by omega
    refine ⟨hne_root_of_row (by rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, hr1, _⟩ <;> omega), ?_⟩
    rw [show magicParent n hn u = (⟨u.1.1 - 1, by omega⟩, u.2) by
      simp [magicParent, hr, hi_ne0, hj0]]
    exact Prod.ext (Fin.ext (by dsimp; omega)) h2
  · have hvm : (v.1.1 + magicShift n) % 6 = 2 := by omega
    have hvd : (v.1.1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 := by omega
    simp only [isPeak, hr] at hu
    have hjne0 : u.2.1 ≠ 0 := by simpa using hu
    rw [magicDepth_r2 hvm, magicDepth_r3 hr, hv2e] at hdep
    by_cases hv0 : v.1.1 = 0
    · have hvd0 : (u.1.1 + magicShift n) / 6 = 0 := by
        rcases hs_cases with ⟨hs, _, _, _, _⟩ | ⟨hs, _, _, _⟩ <;> omega
      simp only [hv0, hjne0, ↓reduceIte] at hdep
      split_ifs at hdep <;> omega
    · by_cases hj1 : u.2.1 = 1
      · refine ⟨hne_root_of_row (by rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, hr1, _⟩ <;> omega), ?_⟩
        rw [show magicParent n hn u = (⟨u.1.1 - 1, by omega⟩, u.2) by
          simp [magicParent, hr, hj1, hi0]]
        exact Prod.ext (Fin.ext (by dsimp; omega)) h2
      · simp only [hv0, hjne0, hj1, ↓reduceIte] at hdep; omega
  · have hvm : (v.1.1 + magicShift n) % 6 = 3 := by omega
    simp only [isPeak, hvm, hv2e] at hv
    have hjne0 : u.2.1 ≠ 0 := by simpa using hv
    refine ⟨hne_root_of_row (by rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, hr1, _⟩ <;> omega), ?_⟩
    rw [show magicParent n hn u = (⟨u.1.1 - 1, by omega⟩, u.2) by
      simp [magicParent, hr, hjne0, hi0]]
    exact Prod.ext (Fin.ext (by dsimp; omega)) h2
  · have hvm : (v.1.1 + magicShift n) % 6 = 4 := by omega
    simp only [isPeak, hr] at hu
    simp only [isPeak, hvm, hv2e] at hv
    have hje : u.2.1 % 2 = 0 := by simpa using hu
    have hjcond : u.2.1 = 0 ∨ u.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, or_true,
        decide_eq_false_iff_not, not_and, not_le] at hv; omega
    have hj0 : u.2.1 = 0 := by omega
    refine ⟨hne_root_of_row (by rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, hr1, _⟩ <;> omega), ?_⟩
    rw [show magicParent n hn u = (⟨u.1.1 - 1, by omega⟩, u.2) by
      simp [magicParent, hr, hj0, hi0]]
    exact Prod.ext (Fin.ext (by dsimp; omega)) h2

private lemma magicParent_unique_below {n : ℕ} (hn : n > 0) {u v : Fin n × Fin n}
    (hu : isPeak n u = false) (hv : isPeak n v = false)
    (h1 : u.1.1 + 1 = v.1.1) (h2 : v.2 = u.2) (hdep : magicDepth n v ≤ magicDepth n u) :
    u ≠ magicRoot n hn ∧ v = magicParent n hn u := by
  have hv1 : v.1.1 < n := v.1.2
  have hv2e : v.2.1 = u.2.1 := congrArg Fin.val h2
  have h1n : u.1.1 + 1 < n := by omega
  have hs_cases := magicShift_cases n hn
  have hne_root_of_row : u.1.1 ≠ (magicRoot n hn).1.1 → u ≠ magicRoot n hn := fun h heq =>
    h (congrArg (fun p => p.1.1) heq)
  have hru_lt : (u.1.1 + magicShift n) % 6 < 6 := Nat.mod_lt _ (by omega)
  generalize hr : (u.1.1 + magicShift n) % 6 = r at *
  interval_cases r
  · have hvm : (v.1.1 + magicShift n) % 6 = 1 := by omega
    have hvd : (v.1.1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 := by omega
    rw [magicDepth_r1 hvm, magicDepth_r0 hr, hv2e] at hdep
    split_ifs at hdep <;> omega
  · have hvm : (v.1.1 + magicShift n) % 6 = 2 := by omega
    have hvd : (v.1.1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 := by omega
    have hv0 : v.1.1 ≠ 0 := by omega
    rw [magicDepth_r2 hvm, magicDepth_r1 hr, hv2e] at hdep
    simp only [hv0, ↓reduceIte] at hdep
    split_ifs at hdep <;> omega
  · have hvm : (v.1.1 + magicShift n) % 6 = 3 := by omega
    have hvd : (v.1.1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 := by omega
    simp only [isPeak, hvm, hv2e] at hv
    have hjne0 : u.2.1 ≠ 0 := by simpa using hv
    rw [magicDepth_r3 hvm, magicDepth_r2 hr, hv2e] at hdep
    by_cases hi0 : u.1.1 = 0
    · have hsh2 : magicShift n % 6 = 2 := by
        have : (0 + magicShift n) % 6 = 2 := by rw [← hi0]; exact hr
        simpa using this
      have h1lt : 1 < n := by omega
      refine ⟨hne_root_of_row (by rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, hr1, _⟩ <;> omega), ?_⟩
      rw [show magicParent n hn u = (⟨u.1.1 + 1, h1n⟩, u.2) by
        simp [magicParent, hsh2, hi0, hjne0, h1lt]]
      exact Prod.ext (Fin.ext (by dsimp; omega)) h2
    · by_cases hj1 : u.2.1 = 1
      · simp only [hi0, hj1, ↓reduceIte, one_ne_zero] at hdep; omega
      · refine ⟨hne_root_of_row (by rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, hr1, _⟩ <;> omega), ?_⟩
        rw [show magicParent n hn u = (⟨u.1.1 + 1, h1n⟩, u.2) by
          simp [magicParent, hr, hi0, hjne0, hj1, h1n]]
        exact Prod.ext (Fin.ext (by dsimp; omega)) h2
  · have hvm : (v.1.1 + magicShift n) % 6 = 4 := by omega
    have hvd : (v.1.1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 := by omega
    simp only [isPeak, hr] at hu
    have hjne0 : u.2.1 ≠ 0 := by simpa using hu
    rw [magicDepth_r4 hvm, magicDepth_r3 hr, hv2e] at hdep
    simp only [hjne0, ↓reduceIte] at hdep
    split_ifs at hdep <;> omega
  · have hvm : (v.1.1 + magicShift n) % 6 = 5 := by omega
    have hvd : (v.1.1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 := by omega
    simp only [isPeak, hr] at hu
    simp only [isPeak, hvm, hv2e] at hv
    have hje : u.2.1 % 2 = 0 := by simpa using hv
    have hjcond : u.2.1 = 0 ∨ u.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, or_true,
        decide_eq_false_iff_not, not_and, not_le] at hu; omega
    have hj0 : u.2.1 = 0 := by omega
    rw [magicDepth_r5 hvm, magicDepth_r4 hr, hv2e] at hdep
    simp only [hj0, ↓reduceIte, zero_ne_one] at hdep; omega
  · have hvm : (v.1.1 + magicShift n) % 6 = 0 := by omega
    have hvd : (v.1.1 + magicShift n) / 6 = (u.1.1 + magicShift n) / 6 + 1 := by omega
    rw [magicDepth_r0 hvm, magicDepth_r5 hr, hv2e] at hdep
    by_cases hj0 : u.2.1 = 0
    · simp only [hj0, ↓reduceIte] at hdep; omega
    · refine ⟨hne_root_of_row (by rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, hr1, _⟩ <;> omega), ?_⟩
      rw [show magicParent n hn u = (⟨u.1.1 + 1, h1n⟩, u.2) by
        simp [magicParent, hr, hj0, h1n]]
      exact Prod.ext (Fin.ext (by dsimp; omega)) h2

private lemma magicParent_unique_left {n : ℕ} (hn : n > 0) {u v : Fin n × Fin n}
    (hu : isPeak n u = false) (hv : isPeak n v = false)
    (h1 : v.1 = u.1) (h2 : v.2.1 + 1 = u.2.1) (hdep : magicDepth n v ≤ magicDepth n u) :
    u ≠ magicRoot n hn ∧ v = magicParent n hn u := by
  have hu2 : u.2.1 < n := u.2.2
  have hv1e : v.1.1 = u.1.1 := congrArg Fin.val h1
  have hs_cases := magicShift_cases n hn
  have hne_root_of_row : u.1.1 ≠ (magicRoot n hn).1.1 → u ≠ magicRoot n hn := fun h heq =>
    h (congrArg (fun p => p.1.1) heq)
  have hne_root_of_col : u.2.1 ≠ (magicRoot n hn).2.1 → u ≠ magicRoot n hn := fun h heq =>
    h (congrArg (fun p => p.2.1) heq)
  have hru_lt : (u.1.1 + magicShift n) % 6 < 6 := Nat.mod_lt _ (by omega)
  generalize hr : (u.1.1 + magicShift n) % 6 = r at *
  have hvm : (v.1.1 + magicShift n) % 6 = r := by rw [hv1e, hr]
  interval_cases r
  · have hjne0 : u.2.1 ≠ 0 := by omega
    refine ⟨?_, ?_⟩
    · rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, _, hr2⟩
      · exact hne_root_of_row (by omega)
      · exact hne_root_of_col (by omega)
    · rw [show magicParent n hn u = (u.1, ⟨u.2.1 - 1, by omega⟩) by
        simp [magicParent, hr, hjne0]]
      exact Prod.ext h1 (Fin.ext (by dsimp; omega))
  · simp only [isPeak, hr, hv1e] at hu hv
    have h1' : u.2.1 % 2 = 0 := by simpa using hu
    have h2' : v.2.1 % 2 = 0 := by simpa using hv
    omega
  · simp only [isPeak, hr, hv1e] at hu hv
    have hu' : u.2.1 = 0 ∨ u.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, true_or,
        decide_eq_false_iff_not, not_and, not_le] at hu; omega
    have hv' : v.2.1 = 0 ∨ v.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, true_or,
        decide_eq_false_iff_not, not_and, not_le] at hv; omega
    have hj1 : u.2.1 = 1 := by omega
    have hv20 : v.2.1 = 0 := by omega
    rw [magicDepth_r2 hvm, magicDepth_r2 hr, hv1e] at hdep
    by_cases hi0 : u.1.1 = 0
    · simp only [hi0, hj1, hv20, ↓reduceIte, zero_ne_one] at hdep; omega
    · refine ⟨hne_root_of_row (by rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, hr1, _⟩ <;> omega), ?_⟩
      rw [show magicParent n hn u = (u.1, ⟨0, hn⟩) by
        simp [magicParent, hr, hi0, hj1]]
      exact Prod.ext h1 (Fin.ext (by dsimp; omega))
  · simp only [isPeak, hr, hv1e] at hv
    have hvne0 : v.2.1 ≠ 0 := by simpa using hv
    have hjne1 : u.2.1 ≠ 1 := by omega
    have hjpos : 0 < u.2.1 := by omega
    refine ⟨?_, ?_⟩
    · rcases hs_cases with ⟨hs, _, _, _, hr2⟩ | ⟨hs, _, hr1, _⟩
      · exact hne_root_of_col (by omega)
      · exact hne_root_of_row (by omega)
    · rw [show magicParent n hn u = (u.1, ⟨u.2.1 - 1, by omega⟩) by
        simp [magicParent, hr, hjne1, hjpos]]
      exact Prod.ext h1 (Fin.ext (by dsimp; omega))
  · simp only [isPeak, hr, hv1e] at hu hv
    have hu' : u.2.1 = 0 ∨ u.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, or_true,
        decide_eq_false_iff_not, not_and, not_le] at hu; omega
    have hv' : v.2.1 = 0 ∨ v.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, or_true,
        decide_eq_false_iff_not, not_and, not_le] at hv; omega
    have hj1 : u.2.1 = 1 := by omega
    have hv20 : v.2.1 = 0 := by omega
    rw [magicDepth_r4 hvm, magicDepth_r4 hr, hv1e] at hdep
    simp only [hj1, hv20, ↓reduceIte, zero_ne_one] at hdep; omega
  · simp only [isPeak, hr, hv1e] at hu hv
    have h1' : u.2.1 % 2 = 0 := by simpa using hu
    have h2' : v.2.1 % 2 = 0 := by simpa using hv
    omega

private lemma magicParent_unique_right {n : ℕ} (hn : n > 0) {u v : Fin n × Fin n}
    (hu : isPeak n u = false) (hv : isPeak n v = false)
    (h1 : v.1 = u.1) (h2 : u.2.1 + 1 = v.2.1) (hdep : magicDepth n v ≤ magicDepth n u) :
    u ≠ magicRoot n hn ∧ v = magicParent n hn u := by
  have hv2 : v.2.1 < n := v.2.2
  have hv1e : v.1.1 = u.1.1 := congrArg Fin.val h1
  have hs_cases := magicShift_cases n hn
  have hne_root_of_row : u.1.1 ≠ (magicRoot n hn).1.1 → u ≠ magicRoot n hn := fun h heq =>
    h (congrArg (fun p => p.1.1) heq)
  have hru_lt : (u.1.1 + magicShift n) % 6 < 6 := Nat.mod_lt _ (by omega)
  generalize hr : (u.1.1 + magicShift n) % 6 = r at *
  have hvm : (v.1.1 + magicShift n) % 6 = r := by rw [hv1e, hr]
  interval_cases r
  · rw [magicDepth_r0 hvm, magicDepth_r0 hr, hv1e] at hdep; omega
  · simp only [isPeak, hr, hv1e] at hu hv
    have h1' : u.2.1 % 2 = 0 := by simpa using hu
    have h2' : v.2.1 % 2 = 0 := by simpa using hv
    omega
  · simp only [isPeak, hr, hv1e] at hu hv
    have hu' : u.2.1 = 0 ∨ u.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, true_or,
        decide_eq_false_iff_not, not_and, not_le] at hu; omega
    have hv' : v.2.1 = 0 ∨ v.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, true_or,
        decide_eq_false_iff_not, not_and, not_le] at hv; omega
    have hj0 : u.2.1 = 0 := by omega
    have hv21 : v.2.1 = 1 := by omega
    rw [magicDepth_r2 hvm, magicDepth_r2 hr, hv1e] at hdep
    by_cases hi0 : u.1.1 = 0
    · have hsh2 : magicShift n % 6 = 2 := by
        have : (0 + magicShift n) % 6 = 2 := by rw [← hi0]; exact hr
        simpa using this
      have h1lt : 1 < n := by omega
      refine ⟨hne_root_of_row (by rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, hr1, _⟩ <;> omega), ?_⟩
      rw [show magicParent n hn u = (u.1, ⟨1, h1lt⟩) by
        simp [magicParent, hsh2, hi0, hj0, h1lt]]
      exact Prod.ext h1 (Fin.ext (by dsimp; omega))
    · simp only [hi0, hj0, hv21, ↓reduceIte, one_ne_zero] at hdep; omega
  · rw [magicDepth_r3 hvm, magicDepth_r3 hr, hv1e] at hdep; omega
  · simp only [isPeak, hr, hv1e] at hu hv
    have hu' : u.2.1 = 0 ∨ u.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, or_true,
        decide_eq_false_iff_not, not_and, not_le] at hu; omega
    have hv' : v.2.1 = 0 ∨ v.2.1 % 2 = 1 := by
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, or_true,
        decide_eq_false_iff_not, not_and, not_le] at hv; omega
    have hj0 : u.2.1 = 0 := by omega
    have h1lt : 1 < n := by omega
    refine ⟨hne_root_of_row (by rcases hs_cases with ⟨hs, _, _, hr1, _⟩ | ⟨hs, _, hr1, _⟩ <;> omega), ?_⟩
    rw [show magicParent n hn u = (u.1, ⟨1, h1lt⟩) by
      simp [magicParent, hr, hj0, h1lt]]
    exact Prod.ext h1 (Fin.ext (by dsimp; omega))
  · simp only [isPeak, hr, hv1e] at hu hv
    have h1' : u.2.1 % 2 = 0 := by simpa using hu
    have h2' : v.2.1 % 2 = 0 := by simpa using hv
    omega

private lemma magicParent_unique {n : ℕ} (hn : n > 0) {u v : Fin n × Fin n}
    (hu : isPeak n u = false) (hv : isPeak n v = false)
    (hadj : Adjacent v u) (hdep : magicDepth n v ≤ magicDepth n u) :
    u ≠ magicRoot n hn ∧ v = magicParent n hn u := by
  rw [adjacent_iff] at hadj
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact magicParent_unique_above hn hu hv h1 h2 hdep
  · exact magicParent_unique_below hn hu hv h1 h2 hdep
  · exact magicParent_unique_left hn hu hv h1 h2 hdep
  · exact magicParent_unique_right hn hu hv h1 h2 hdep

private def magicKey (n : ℕ) (x : Fin n × Fin n) :
    Bool ×ₗ ℕ ×ₗ Fin n ×ₗ Fin n :=
  toLex (isPeak n x, toLex (magicDepth n x, toLex (x.1, x.2)))

private lemma magicKey_injective (n : ℕ) : Injective (magicKey n) := by
  intro a b hab
  have h1 := congrArg (fun t => (ofLex (ofLex (ofLex t).2).2).1) hab
  have h2 := congrArg (fun t => (ofLex (ofLex (ofLex t).2).2).2) hab
  exact Prod.ext h1 h2

private lemma magicKey_lt_of_notPeak_peak {n : ℕ} {u v : Fin n × Fin n}
    (hu : isPeak n u = false) (hv : isPeak n v = true) :
    magicKey n u < magicKey n v := by
  apply Prod.Lex.left
  simp [hu, hv]

private lemma magicKey_lt_of_depth_lt {n : ℕ} {u v : Fin n × Fin n}
    (heq : isPeak n u = isPeak n v) (hdep : magicDepth n u < magicDepth n v) :
    magicKey n u < magicKey n v := by
  unfold magicKey
  rw [heq]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ hdep)

private lemma magicKey_le_imp_depth_le {n : ℕ} {u v : Fin n × Fin n}
    (heq : isPeak n u = isPeak n v) (hle : magicKey n u ≤ magicKey n v) :
    magicDepth n u ≤ magicDepth n v := by
  by_contra hgt
  have hlt : magicKey n v < magicKey n u := magicKey_lt_of_depth_lt heq.symm (by omega)
  exact not_lt_of_ge hle hlt

private noncomputable def magicSquare (n : ℕ) : NordicSquare n := by
  classical
  let S := (Finset.univ : Finset (Fin n × Fin n)).image (magicKey n)
  have hcard : S.card = n ^ 2 := by
    rw [Finset.card_image_of_injective _ (magicKey_injective n), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, sq]
  let iso : Fin (n ^ 2) ≃o S := S.orderIsoOfFin hcard
  let e1 : (Fin n × Fin n) ≃ S := Equiv.ofBijective
    (fun x => ⟨magicKey n x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
    ⟨fun a b hab => magicKey_injective n (congrArg Subtype.val hab),
     fun ⟨y, hy⟩ => by
       obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hy
       exact ⟨x, rfl⟩⟩
  exact e1.trans iso.symm.toEquiv

private lemma magicSquare_lt_iff {n : ℕ} (u v : Fin n × Fin n) :
    magicSquare n u < magicSquare n v ↔ magicKey n u < magicKey n v := by
  classical
  unfold magicSquare
  dsimp only [Equiv.trans_apply, OrderIso.coe_toEquiv]
  exact OrderIso.lt_iff_lt _

private lemma relSeries_snoc_eraseLast_eq {n : ℕ} {sq : NordicSquare n}
    (p : sq.UphillPath) (hlen : p.length ≠ 0)
    (hstep : Adjacent (upholdEraseLast p).toRelSeries.last p.toRelSeries.last ∧
      sq (upholdEraseLast p).toRelSeries.last < sq p.toRelSeries.last) :
    p.toRelSeries = (upholdEraseLast p).toRelSeries.snoc p.toRelSeries.last hstep := by
  have hlen_eq : p.length = ((upholdEraseLast p).toRelSeries.snoc p.toRelSeries.last hstep).length := by
    simp [upholdEraseLast, RelSeries.snoc]; omega
  apply RelSeries.ext hlen_eq
  funext i
  change p.toRelSeries i =
    ((upholdEraseLast p).toRelSeries.snoc p.toRelSeries.last hstep) (Fin.cast _ i)
  by_cases hi : i.1 < p.length
  · have hi' : i.1 < (upholdEraseLast p).length + 1 := by
      simp [upholdEraseLast]; omega
    have hcast : Fin.cast (by rw [hlen_eq]) i =
        Fin.cast (by simp [RelSeries.snoc]) (Fin.castSucc ⟨i.1, hi'⟩) := Fin.ext rfl
    rw [hcast, RelSeries.snoc_cast_castSucc]
    rfl
  · have hilast : i = Fin.last p.length := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    have hcast : Fin.cast (by rw [hlen_eq]) i =
        Fin.last ((upholdEraseLast p).toRelSeries.snoc p.toRelSeries.last hstep).length :=
      Fin.ext (show i.1 = ((upholdEraseLast p).toRelSeries.snoc p.toRelSeries.last hstep).length by
        have := i.2; rw [← hlen_eq]; omega)
    rw [hcast, hilast]
    exact (RelSeries.last_snoc (upholdEraseLast p).toRelSeries p.toRelSeries.last hstep).symm

private lemma imo_2022_p6_upper (n : ℕ) (hn : n > 0) :
    ∃ sq : NordicSquare n, Fintype.card sq.UphillPath = 2 * n ^ 2 - 2 * n + 1 := by
  classical
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let sq := magicSquare n
  refine ⟨sq, ?_⟩
  have hsq_lt : ∀ u v, sq u < sq v ↔ magicKey n u < magicKey n v := magicSquare_lt_iff
  have hvalley_iff : ∀ u, sq.IsValley u ↔ u = magicRoot n hn := by
    intro u
    constructor
    · intro hval
      by_cases hpk : isPeak n u = true
      · exfalso
        obtain ⟨v, hadj⟩ := peak_has_adj hn hpk
        have hvnp : isPeak n v = false := peak_no_adj_peak hadj hpk
        have hlt : sq v < sq u := (hsq_lt v u).2 (magicKey_lt_of_notPeak_peak hvnp hpk)
        exact not_lt_of_ge (hval hadj) hlt
      · have hunp : isPeak n u = false := by cases h : isPeak n u <;> simp_all
        by_contra hne
        obtain ⟨hadj, hpnp, hdep⟩ := magicParent_valid hn hunp hne
        have hlt : sq (magicParent n hn u) < sq u :=
          (hsq_lt _ _).2 (magicKey_lt_of_depth_lt (by rw [hpnp, hunp]) hdep)
        exact not_lt_of_ge (hval (adjacent_symm hadj)) hlt
    · rintro rfl v hadj
      by_cases hvpk : isPeak n v = true
      · exact le_of_lt ((hsq_lt _ _).2 (magicKey_lt_of_notPeak_peak (magicRoot_not_peak n hn) hvpk))
      · have hvnp : isPeak n v = false := by cases h : isPeak n v <;> simp_all
        by_contra hgt
        have hlt : sq v < sq (magicRoot n hn) := lt_of_not_ge hgt
        have hdep : magicDepth n v ≤ magicDepth n (magicRoot n hn) :=
          magicKey_le_imp_depth_le (by rw [hvnp, magicRoot_not_peak]) (le_of_lt ((hsq_lt _ _).1 hlt))
        exact (magicParent_unique hn (magicRoot_not_peak n hn) hvnp (adjacent_symm hadj) hdep).1 rfl
  have hroot_zero : sq.symm 0 = magicRoot n hn := by
    apply (hvalley_iff _).1
    intro y _
    simp
  -- Uniqueness of uphill paths ending at any non-peak cell u
  have hunique : ∀ (u : Fin n × Fin n), isPeak n u = false →
      ∀ (p q : sq.UphillPath), p.toRelSeries.last = u → q.toRelSeries.last = u → p = q := by
    suffices ∀ (k : ℕ) (u : Fin n × Fin n), (sq u).1 = k → isPeak n u = false →
        ∀ (p q : sq.UphillPath), p.toRelSeries.last = u → q.toRelSeries.last = u → p = q by
      intro u hu p q hp hq; exact this (sq u).1 u rfl hu p q hp hq
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u hku hunp p q hp hq
      by_cases hru : u = magicRoot n hn
      · have hlen0 : ∀ (r : sq.UphillPath), r.toRelSeries.last = magicRoot n hn → r.length = 0 := by
          intro r hr
          by_contra hne0
          have hlast_pos : 0 < r.length := Nat.pos_of_ne_zero hne0
          let idx : Fin r.length := ⟨r.length - 1, by omega⟩
          have hstep := r.toRelSeries.step idx
          have hsucc : idx.succ = Fin.last r.length := Fin.ext (by dsimp [idx]; omega)
          rw [hsucc] at hstep
          have hrl : r.toRelSeries (Fin.last r.length) = magicRoot n hn := hr
          rw [hrl] at hstep
          have hval : sq.IsValley (magicRoot n hn) := (hvalley_iff _).2 rfl
          exact not_lt_of_ge (hval (adjacent_symm hstep.1)) hstep.2
        have hp0 : p.length = 0 := hlen0 p (hru ▸ hp)
        have hq0 : q.length = 0 := hlen0 q (hru ▸ hq)
        apply NordicSquare.UphillPath.toRelSeries_injective
        apply RelSeries.ext (hp0.trans hq0.symm)
        funext i
        change p.toRelSeries i = q.toRelSeries (Fin.cast _ i)
        have hi0 : i = Fin.last p.length := Fin.ext (by omega)
        have hi0' : Fin.cast (by rw [hp0, hq0]) i = Fin.last q.length := Fin.ext (by omega)
        rw [hi0', hi0]
        exact hp.trans hq.symm
      · have hne0 : ∀ (r : sq.UphillPath), r.toRelSeries.last = u → r.length ≠ 0 := by
          intro r hr h0
          have hhead_eq : r.toRelSeries.head = u := by
            rw [← hr]
            change r.toRelSeries 0 = r.toRelSeries (Fin.last r.length)
            congr 1; ext; omega
          have hval : sq.IsValley u := hhead_eq ▸ r.head
          exact hru ((hvalley_iff u).1 hval)
        have hpne := hne0 p hp
        have hqne := hne0 q hq
        let p' := upholdEraseLast p
        let q' := upholdEraseLast q
        have hstep_pred : ∀ (r : sq.UphillPath) (hr : r.toRelSeries.last = u) (hrne : r.length ≠ 0),
            (upholdEraseLast r).toRelSeries.last = magicParent n hn u := by
          intro r hr hrne
          let idx : Fin r.length := ⟨r.length - 1, Nat.sub_lt (Nat.pos_of_ne_zero hrne) Nat.one_pos⟩
          have hst := r.toRelSeries.step idx
          have hsucc : idx.succ = Fin.last r.length := Fin.ext (by dsimp [idx]; omega)
          have hcs : idx.castSucc = Fin.castLE (Nat.succ_le_succ (Nat.sub_le r.length 1))
              (Fin.last (r.length - 1)) := Fin.ext rfl
          rw [hsucc] at hst
          have hlast_eq : r.toRelSeries (Fin.last r.length) = u := hr
          rw [hlast_eq] at hst
          have hw_eq : (upholdEraseLast r).toRelSeries.last = r.toRelSeries idx.castSucc := by
            rw [hcs]; rfl
          rw [hw_eq]
          set w := r.toRelSeries idx.castSucc
          have hwnp : isPeak n w = false := by
            by_contra hwpk
            have hwpkt : isPeak n w = true := by cases h : isPeak n w <;> simp_all
            have hlt_rev : sq u < sq w := (hsq_lt u w).2 (magicKey_lt_of_notPeak_peak hunp hwpkt)
            exact lt_asymm hst.2 hlt_rev
          have hdep : magicDepth n w ≤ magicDepth n u :=
            magicKey_le_imp_depth_le (by rw [hwnp, hunp]) (le_of_lt ((hsq_lt w u).1 hst.2))
          exact (magicParent_unique hn hunp hwnp hst.1 hdep).2
        have hp'_last : p'.toRelSeries.last = magicParent n hn u := hstep_pred p hp hpne
        have hq'_last : q'.toRelSeries.last = magicParent n hn u := hstep_pred q hq hqne
        obtain ⟨hadj_par, hpar_np, hpar_dep⟩ := magicParent_valid hn hunp hru
        have hpar_lt_sq : sq (magicParent n hn u) < sq u :=
          (hsq_lt _ _).2 (magicKey_lt_of_depth_lt (by rw [hpar_np, hunp]) hpar_dep)
        have hpar_lt : (sq (magicParent n hn u)).1 < k := by rw [← hku]; exact hpar_lt_sq
        have hp'q' : p' = q' := ih _ hpar_lt (magicParent n hn u) rfl hpar_np p' q' hp'_last hq'_last
        have hstep_p : Adjacent p'.toRelSeries.last p.toRelSeries.last ∧
            sq p'.toRelSeries.last < sq p.toRelSeries.last := by
          rw [hp'_last, hp]; exact ⟨hadj_par, hpar_lt_sq⟩
        have hstep_q : Adjacent q'.toRelSeries.last q.toRelSeries.last ∧
            sq q'.toRelSeries.last < sq q.toRelSeries.last := by
          rw [hq'_last, hq]; exact ⟨hadj_par, hpar_lt_sq⟩
        have hp_snoc := relSeries_snoc_eraseLast_eq p hpne hstep_p
        have hq_snoc := relSeries_snoc_eraseLast_eq q hqne hstep_q
        apply NordicSquare.UphillPath.toRelSeries_injective
        rw [hp_snoc, hq_snoc]
        have hp'q'_ser : p'.toRelSeries = q'.toRelSeries :=
          congrArg NordicSquare.UphillPath.toRelSeries hp'q'
        have hlast_pq : p.toRelSeries.last = q.toRelSeries.last := hp.trans hq.symm
        congr 1
  -- Bijectivity of edgePathMap sq
  have hbij : Bijective (edgePathMap sq) := by
    refine ⟨edgePathMap_injective sq, ?_⟩
    intro p
    by_cases hlen : p.length = 0
    · refine ⟨none, ?_⟩
      have hhead_eq : p.toRelSeries.head = magicRoot n hn := (hvalley_iff _).1 p.head
      apply NordicSquare.UphillPath.toRelSeries_injective
      apply RelSeries.ext (show (edgePathMap sq none).length = p.length from hlen.symm)
      funext i
      change (edgePathMap sq none).toRelSeries i = p.toRelSeries (Fin.cast _ i)
      have hi0 : i = 0 := Fin.ext (show i.1 = 0 by have := i.2; change i.1 < 0 + 1 at this; omega)
      have hi0' : Fin.cast (by rw [show (edgePathMap sq none).length = p.length from hlen.symm]) i = 0 :=
        Fin.ext (show i.1 = 0 by have := i.2; change i.1 < 0 + 1 at this; omega)
      rw [hi0', hi0]
      change sq.symm 0 = p.toRelSeries.head
      rw [hroot_zero, hhead_eq]
    · let p' := upholdEraseLast p
      let u := p'.toRelSeries.last
      let v := p.toRelSeries.last
      let idx : Fin p.length := ⟨p.length - 1, Nat.sub_lt (Nat.pos_of_ne_zero hlen) Nat.one_pos⟩
      have hst := p.toRelSeries.step idx
      have hsucc : idx.succ = Fin.last p.length := Fin.ext (by dsimp [idx]; omega)
      have hcs : idx.castSucc = Fin.castLE (Nat.succ_le_succ (Nat.sub_le p.length 1))
          (Fin.last (p.length - 1)) := Fin.ext rfl
      rw [hsucc] at hst
      have hu_eq : p.toRelSeries idx.castSucc = u := by rw [hcs]; rfl
      have hv_eq : p.toRelSeries (Fin.last p.length) = v := rfl
      rw [hu_eq, hv_eq] at hst
      have he : (u, v) ∈ upEdges sq := mem_upEdges.2 hst
      have hunp : isPeak n u = false := by
        by_contra hupk
        have hupkt : isPeak n u = true := by cases h : isPeak n u <;> simp_all
        have hvnp : isPeak n v = false := peak_no_adj_peak hst.1 hupkt
        have hlt_rev : sq v < sq u := (hsq_lt v u).2 (magicKey_lt_of_notPeak_peak hvnp hupkt)
        exact lt_asymm hst.2 hlt_rev
      refine ⟨some ⟨(u, v), he⟩, ?_⟩
      set p0 := Classical.choose (exists_uphillPath_ending_at sq u)
      have hp0 : p0.toRelSeries.last = u := Classical.choose_spec (exists_uphillPath_ending_at sq u)
      have hp0_eq : p0 = p' := hunique u hunp p0 p' hp0 rfl
      apply NordicSquare.UphillPath.toRelSeries_injective
      have hstep_p : Adjacent p'.toRelSeries.last p.toRelSeries.last ∧
          sq p'.toRelSeries.last < sq p.toRelSeries.last := hst
      rw [relSeries_snoc_eraseLast_eq p hlen hstep_p]
      change p0.toRelSeries.snoc v (hp0.symm ▸ hst) = p'.toRelSeries.snoc v hstep_p
      have hp0_ser : p0.toRelSeries = p'.toRelSeries :=
        congrArg NordicSquare.UphillPath.toRelSeries hp0_eq
      congr 1
  have hcard := Fintype.card_of_bijective hbij
  rw [← hcard, Fintype.card_option, Fintype.card_coe, card_upEdges sq]
  cases n with
  | zero => omega
  | succ m =>
    have : 2 * (m + 1) ^ 2 - 2 * (m + 1) = 2 * (m + 1) * m := by
      have h1 : 2 * (m + 1) ^ 2 = 2 * (m + 1) * m + 2 * (m + 1) := by ring
      omega
    simp only [Nat.add_sub_cancel]
    omega

/--
Let $n$ be a positive integer. A Nordic square is an $n \times n$ board containing all the integers from $1$ to $n^2$ so that each cell contains exactly one number. Two different cells are considered adjacent if they share an edge. Every cell that is adjacent only to cells containing larger numbers is called a valley. An uphill path is a sequence of one or more cells such that: (i) the first cell in the sequence is a valley, (ii) each subsequent cell in the sequence is adjacent to the previous cell, and (iii) the numbers written in the cells in the sequence are in increasing order. Find, as a function of $n$, the smallest possible total number of uphill paths in a Nordic square.
-/
lemma imo_2022_p6 (n : ℕ) (hn : n > 0) :
    IsLeast {k | ∃ (sq : NordicSquare n), k = Fintype.card sq.UphillPath}
      (imo_2022_p6_solution n) := by
  constructor
  · obtain ⟨sq, hsq⟩ := imo_2022_p6_upper n hn
    exact ⟨sq, by simpa [imo_2022_p6_solution] using hsq.symm⟩
  · rintro k ⟨sq, rfl⟩
    simpa [imo_2022_p6_solution] using imo_2022_p6_lower hn sq
