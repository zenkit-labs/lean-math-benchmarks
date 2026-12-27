import Mathlib

structure Pebble (n : ℕ) where
  weight : ℕ
  color : Fin n
deriving DecidableEq

namespace IMO2020P3

open Finset

private def vdeg {m n : ℕ} (a b : Fin m → Fin n) (S : Finset (Fin m)) (i : Fin n) : ℕ :=
  (S.filter (fun e => a e = i)).card + (S.filter (fun e => b e = i)).card

private def src {m n : ℕ} (a b : Fin m → Fin n) (dir : Fin m → Bool) (e : Fin m) : Fin n :=
  if dir e then b e else a e

private def dst {m n : ℕ} (a b : Fin m → Fin n) (dir : Fin m → Bool) (e : Fin m) : Fin n :=
  if dir e then a e else b e

private def outdeg {m n : ℕ} (a b : Fin m → Fin n) (dir : Fin m → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun e : Fin m => src a b dir e = i)).card

private def indeg {m n : ℕ} (a b : Fin m → Fin n) (dir : Fin m → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun e : Fin m => dst a b dir e = i)).card

private def imbal {m n : ℕ} (a b : Fin m → Fin n) (dir : Fin m → Bool) (i : Fin n) : ℤ :=
  (outdeg a b dir i : ℤ) - (indeg a b dir i : ℤ)

private def phi {m n : ℕ} (a b : Fin m → Fin n) (dir : Fin m → Bool) : ℕ :=
  ∑ i : Fin n, (imbal a b dir i).natAbs

private lemma vdeg_src_dst {m n : ℕ} (a b : Fin m → Fin n) (dir : Fin m → Bool)
    (S : Finset (Fin m)) (i : Fin n) :
    vdeg (src a b dir) (dst a b dir) S i = vdeg a b S i := by
  simp only [vdeg, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [src, dst]
  by_cases h : dir e = true <;> simp [h, add_comm]

private lemma outdeg_add_indeg {m n : ℕ} (a b : Fin m → Fin n) (dir : Fin m → Bool) (i : Fin n) :
    outdeg a b dir i + indeg a b dir i = vdeg a b Finset.univ i := by
  simpa [outdeg, indeg, vdeg] using vdeg_src_dst a b dir Finset.univ i

private lemma sum_imbal_eq_zero {m n : ℕ} (a b : Fin m → Fin n) (dir : Fin m → Bool) :
    ∑ i : Fin n, imbal a b dir i = 0 := by
  simp only [imbal, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin n, outdeg a b dir i = m := by
    simpa [outdeg] using (Finset.card_eq_sum_card_fiberwise (f := src a b dir)
      (s := (Finset.univ : Finset (Fin m))) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)).symm
  have h2 : ∑ i : Fin n, indeg a b dir i = m := by
    simpa [indeg] using (Finset.card_eq_sum_card_fiberwise (f := dst a b dir)
      (s := (Finset.univ : Finset (Fin m))) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)).symm
  have h1z : ∑ i : Fin n, (outdeg a b dir i : ℤ) = (m : ℤ) := by exact_mod_cast h1
  have h2z : ∑ i : Fin n, (indeg a b dir i : ℤ) = (m : ℤ) := by exact_mod_cast h2
  rw [h1z, h2z, sub_self]

private def IsDirPath {m n : ℕ} (a b : Fin m → Fin n) (dir : Fin m → Bool) :
    Fin n → Fin n → List (Fin m) → Prop
  | u, v, [] => u = v
  | u, v, e :: es => src a b dir e = u ∧ IsDirPath a b dir (dst a b dir e) v es

private lemma IsDirPath.append {m n : ℕ} {a b : Fin m → Fin n} {dir : Fin m → Bool}
    {u v w : Fin n} {es₁ es₂ : List (Fin m)}
    (h1 : IsDirPath a b dir u v es₁) (h2 : IsDirPath a b dir v w es₂) :
    IsDirPath a b dir u w (es₁ ++ es₂) := by
  induction es₁ generalizing u with
  | nil =>
      simp only [IsDirPath] at h1
      subst h1
      simpa using h2
  | cons e es ih =>
      simp only [IsDirPath] at h1
      exact ⟨h1.1, ih h1.2⟩

private lemma IsDirPath.suffix_of_append {m n : ℕ} {a b : Fin m → Fin n} {dir : Fin m → Bool}
    {u v : Fin n} {l₁ : List (Fin m)} {e : Fin m} {l₂ : List (Fin m)}
    (h : IsDirPath a b dir u v (l₁ ++ e :: l₂)) :
    IsDirPath a b dir (src a b dir e) v (e :: l₂) := by
  induction l₁ generalizing u with
  | nil =>
      simp only [List.nil_append, IsDirPath] at h
      exact ⟨rfl, h.2⟩
  | cons e' l₁ ih =>
      simp only [List.cons_append, IsDirPath] at h
      exact ih h.2

private lemma IsDirPath.exists_nodup {m n : ℕ} {a b : Fin m → Fin n} {dir : Fin m → Bool}
    {u v : Fin n} (es : List (Fin m)) (h : IsDirPath a b dir u v es) :
    ∃ es' : List (Fin m), es'.Nodup ∧ IsDirPath a b dir u v es' := by
  induction es generalizing u with
  | nil => exact ⟨[], List.nodup_nil, h⟩
  | cons e es ih =>
      rcases h with ⟨hsrc, hrest⟩
      obtain ⟨es', hnd, hp'⟩ := ih hrest
      by_cases hmem : e ∈ es'
      · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
        have hsuf : IsDirPath a b dir (src a b dir e) v (e :: l₂) := hp'.suffix_of_append
        rw [hsrc] at hsuf
        have hnd2 : (e :: l₂).Nodup := (List.nodup_append.mp hnd).2.1
        exact ⟨e :: l₂, hnd2, hsuf⟩
      · exact ⟨e :: es', List.nodup_cons.mpr ⟨hmem, hnd⟩, ⟨hsrc, hp'⟩⟩

private lemma imbal_flip_single {m n : ℕ} (a b : Fin m → Fin n) (dir : Fin m → Bool)
    (e₀ : Fin m) (x : Fin n) :
    imbal a b (fun e => if e = e₀ then !dir e else dir e) x =
      imbal a b dir x - (if x = src a b dir e₀ then 2 else 0) +
        (if x = dst a b dir e₀ then 2 else 0) := by
  let dir' := fun e => if e = e₀ then !dir e else dir e
  have hsum : ∀ d : Fin m → Bool,
      imbal a b d x = ∑ e : Fin m,
        ((if src a b d e = x then (1 : ℤ) else 0) - (if dst a b d e = x then (1 : ℤ) else 0)) := by
    intro d
    simp only [imbal, outdeg, indeg, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Finset.sum_sub_distrib]
  rw [hsum dir', hsum dir]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
  have hrest :
      ∑ e ∈ Finset.univ.erase e₀,
        ((if src a b dir' e = x then (1 : ℤ) else 0) - (if dst a b dir' e = x then (1 : ℤ) else 0)) =
      ∑ e ∈ Finset.univ.erase e₀,
        ((if src a b dir e = x then (1 : ℤ) else 0) - (if dst a b dir e = x then (1 : ℤ) else 0)) := by
    apply Finset.sum_congr rfl
    intro e he
    have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
    simp [dir', src, dst, hne]
  rw [hrest]
  have hsrc' : src a b dir' e₀ = dst a b dir e₀ := by
    simp only [dir', src, dst, ↓reduceIte]
    cases dir e₀ <;> rfl
  have hdst' : dst a b dir' e₀ = src a b dir e₀ := by
    simp only [dir', src, dst, ↓reduceIte]
    cases dir e₀ <;> rfl
  rw [hsrc', hdst']
  by_cases h1 : dst a b dir e₀ = x <;> by_cases h2 : src a b dir e₀ = x <;>
    simp [h1, h2, eq_comm] <;> omega

private lemma imbal_flip_path {m n : ℕ} (a b : Fin m → Fin n) (dir : Fin m → Bool)
    (u v : Fin n) (es : List (Fin m)) (hnd : es.Nodup) (hp : IsDirPath a b dir u v es) :
    ∀ x : Fin n,
      imbal a b (fun e => if e ∈ es then !dir e else dir e) x =
        imbal a b dir x - (if x = u then 2 else 0) + (if x = v then 2 else 0) := by
  induction es generalizing u with
  | nil =>
      intro x
      simp only [IsDirPath] at hp
      subst hp
      simp
  | cons e₀ rest ih =>
      intro x
      rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_rest⟩
      rcases hp with ⟨hsrc, hrest⟩
      let dir_rest : Fin m → Bool := fun e => if e ∈ rest then !dir e else dir e
      have hfun : (fun e => if e ∈ e₀ :: rest then !dir e else dir e) =
          (fun e => if e = e₀ then !dir_rest e else dir_rest e) := by
        funext e
        by_cases he : e = e₀
        · subst he; simp [dir_rest, hnotmem]
        · simp [dir_rest, he]
      rw [hfun, imbal_flip_single a b dir_rest e₀ x]
      have hsrc_rest : src a b dir_rest e₀ = u := by
        simpa [dir_rest, src, hnotmem] using hsrc
      have hdst_rest : dst a b dir_rest e₀ = dst a b dir e₀ := by
        simp [dir_rest, dst, hnotmem]
      rw [hsrc_rest, hdst_rest]
      have hih := ih (dst a b dir e₀) hnd_rest hrest x
      dsimp only [dir_rest]
      rw [hih]
      omega

private theorem euler_orient {m n : ℕ} (a b : Fin m → Fin n)
    (hdeg : ∀ i : Fin n, vdeg a b Finset.univ i = 4) :
    ∃ dir : Fin m → Bool,
      (∀ i : Fin n, outdeg a b dir i = 2) ∧ (∀ i : Fin n, indeg a b dir i = 2) := by
  classical
  obtain ⟨dir, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin m → Bool)) (phi a b) Finset.univ_nonempty
  have himbal_even : ∀ i : Fin n, ∃ k : ℤ, imbal a b dir i = 2 * k := by
    intro i
    have h4 : outdeg a b dir i + indeg a b dir i = 4 := by
      rw [outdeg_add_indeg, hdeg i]
    refine ⟨(outdeg a b dir i : ℤ) - 2, ?_⟩
    simp only [imbal]
    omega
  have hzero : ∀ i : Fin n, imbal a b dir i = 0 := by
    by_contra hne
    push_neg at hne
    have hpos : ∃ s : Fin n, 0 < imbal a b dir s := by
      by_contra hnpos
      push_neg at hnpos
      have hsum0 : ∑ i : Fin n, (-imbal a b dir i) = 0 := by
        rw [Finset.sum_neg_distrib, sum_imbal_eq_zero, neg_zero]
      have hall0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), -imbal a b dir i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by linarith [hnpos i])).mp hsum0
      obtain ⟨i, hi⟩ := hne
      have := hall0 i (Finset.mem_univ i)
      omega
    obtain ⟨s, hs_pos⟩ := hpos
    let R : Finset (Fin n) := Finset.univ.filter (fun v => ∃ es, IsDirPath a b dir s v es)
    have hsR : s ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨[], rfl⟩
    have hR_closed : ∀ e : Fin m, src a b dir e ∈ R → dst a b dir e ∈ R := by
      intro e he
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨es, hes⟩ := he
      exact ⟨es ++ [e], hes.append ⟨rfl, rfl⟩⟩
    have hsumR : ∑ v ∈ R, imbal a b dir v ≤ 0 := by
      have h1 : ∑ v ∈ R, (outdeg a b dir v : ℤ) =
          ∑ e : Fin m, if src a b dir e ∈ R then (1 : ℤ) else 0 := by
        calc
          ∑ v ∈ R, (outdeg a b dir v : ℤ)
              = ∑ v ∈ R, ∑ e : Fin m, if src a b dir e = v then (1 : ℤ) else 0 := by
                  apply Finset.sum_congr rfl
                  intro v _
                  simp only [outdeg, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
                    Nat.cast_one, Nat.cast_zero]
          _ = ∑ e : Fin m, ∑ v ∈ R, if src a b dir e = v then (1 : ℤ) else 0 := Finset.sum_comm
          _ = ∑ e : Fin m, if src a b dir e ∈ R then (1 : ℤ) else 0 := by
                  apply Finset.sum_congr rfl
                  intro e _
                  simp
      have h2 : ∑ v ∈ R, (indeg a b dir v : ℤ) =
          ∑ e : Fin m, if dst a b dir e ∈ R then (1 : ℤ) else 0 := by
        calc
          ∑ v ∈ R, (indeg a b dir v : ℤ)
              = ∑ v ∈ R, ∑ e : Fin m, if dst a b dir e = v then (1 : ℤ) else 0 := by
                  apply Finset.sum_congr rfl
                  intro v _
                  simp only [indeg, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
                    Nat.cast_one, Nat.cast_zero]
          _ = ∑ e : Fin m, ∑ v ∈ R, if dst a b dir e = v then (1 : ℤ) else 0 := Finset.sum_comm
          _ = ∑ e : Fin m, if dst a b dir e ∈ R then (1 : ℤ) else 0 := by
                  apply Finset.sum_congr rfl
                  intro e _
                  simp
      calc
        ∑ v ∈ R, imbal a b dir v
            = (∑ v ∈ R, (outdeg a b dir v : ℤ)) - (∑ v ∈ R, (indeg a b dir v : ℤ)) := by
                simp only [imbal, Finset.sum_sub_distrib]
        _ = ∑ e : Fin m, ((if src a b dir e ∈ R then (1 : ℤ) else 0) -
              (if dst a b dir e ∈ R then (1 : ℤ) else 0)) := by
                rw [h1, h2, Finset.sum_sub_distrib]
        _ ≤ ∑ _e : Fin m, (0 : ℤ) := by
                apply Finset.sum_le_sum
                intro e _
                by_cases hs' : src a b dir e ∈ R
                · have hd' : dst a b dir e ∈ R := hR_closed e hs'
                  simp [hs', hd']
                · by_cases hd' : dst a b dir e ∈ R <;> simp [hs', hd']
        _ = 0 := by simp
    have hneg : ∃ t ∈ R, imbal a b dir t < 0 := by
      by_contra hnneg
      push_neg at hnneg
      have hge : imbal a b dir s ≤ ∑ v ∈ R, imbal a b dir v :=
        Finset.single_le_sum (fun v hv => hnneg v hv) hsR
      linarith
    obtain ⟨t, htR, ht_neg⟩ := hneg
    obtain ⟨es0, hes0⟩ := (Finset.mem_filter.mp htR).2
    obtain ⟨es, hnd, hes⟩ := hes0.exists_nodup
    let dir' : Fin m → Bool := fun e => if e ∈ es then !dir e else dir e
    have hst : s ≠ t := by intro h; subst h; omega
    obtain ⟨ks, hks⟩ := himbal_even s
    obtain ⟨kt, hkt⟩ := himbal_even t
    have hlt : phi a b dir' < phi a b dir := by
      unfold phi
      apply Finset.sum_lt_sum
      · intro x _
        have hx := imbal_flip_path a b dir s t es hnd hes x
        change (imbal a b dir' x).natAbs ≤ (imbal a b dir x).natAbs
        rw [hx]
        by_cases hxs : x = s
        · subst hxs; simp [hst]; omega
        · by_cases hxt : x = t
          · subst hxt; simp [Ne.symm hst]; omega
          · simp [hxs, hxt]
      · refine ⟨s, Finset.mem_univ s, ?_⟩
        have hx := imbal_flip_path a b dir s t es hnd hes s
        change (imbal a b dir' s).natAbs < (imbal a b dir s).natAbs
        rw [hx]
        simp [hst]
        omega
    have hle := hmin dir' (Finset.mem_univ dir')
    omega
  refine ⟨dir, ?_, ?_⟩
  · intro i
    have h4 : outdeg a b dir i + indeg a b dir i = 4 := by rw [outdeg_add_indeg, hdeg i]
    have h0 : imbal a b dir i = 0 := hzero i
    simp only [imbal] at h0
    omega
  · intro i
    have h4 : outdeg a b dir i + indeg a b dir i = 4 := by rw [outdeg_add_indeg, hdeg i]
    have h0 : imbal a b dir i = 0 := hzero i
    simp only [imbal] at h0
    omega

private theorem four_regular_factor {m n : ℕ} (a b : Fin m → Fin n)
    (hdeg : ∀ i : Fin n, vdeg a b Finset.univ i = 4) :
    ∃ S : Finset (Fin m), S.card = n ∧ ∀ i : Fin n, vdeg a b S i = 2 := by
  classical
  obtain ⟨dir, hout, hin⟩ := euler_orient a b hdeg
  let a' : Fin m → Fin n := src a b dir
  let b' : Fin m → Fin n := dst a b dir
  let T : Fin n → Finset (Fin n) := fun i => (Finset.univ.filter (fun e => a' e = i)).image b'
  have hHall : ∀ X : Finset (Fin n), X.card ≤ (X.biUnion T).card := by
    intro X
    have h1 : 2 * X.card = (Finset.univ.filter (fun e : Fin m => a' e ∈ X)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := a')
        (s := Finset.univ.filter (fun e : Fin m => a' e ∈ X)) (t := X)
        (fun e he => (Finset.mem_filter.mp he).2)
      rw [hfib]
      have hcongr : ∑ i ∈ X, ((Finset.univ.filter (fun e : Fin m => a' e ∈ X)).filter
            (fun e => a' e = i)).card = ∑ i ∈ X, 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hEq : (Finset.univ.filter (fun e : Fin m => a' e ∈ X)).filter (fun e => a' e = i) =
            Finset.univ.filter (fun e : Fin m => a' e = i) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro h; rw [h]; exact hi
        rw [hEq]
        exact hout i
      rw [hcongr]
      simp [mul_comm]
    have h2 : 2 * (X.biUnion T).card =
        (Finset.univ.filter (fun e : Fin m => b' e ∈ X.biUnion T)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := b')
        (s := Finset.univ.filter (fun e : Fin m => b' e ∈ X.biUnion T)) (t := X.biUnion T)
        (fun e he => (Finset.mem_filter.mp he).2)
      rw [hfib]
      have hcongr : ∑ j ∈ X.biUnion T, ((Finset.univ.filter (fun e : Fin m => b' e ∈ X.biUnion T)).filter
            (fun e => b' e = j)).card = ∑ j ∈ X.biUnion T, 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hEq : (Finset.univ.filter (fun e : Fin m => b' e ∈ X.biUnion T)).filter
              (fun e => b' e = j) =
            Finset.univ.filter (fun e : Fin m => b' e = j) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro h; rw [h]; exact hj
        rw [hEq]
        exact hin j
      rw [hcongr]
      simp [mul_comm]
    have hsub : Finset.univ.filter (fun e : Fin m => a' e ∈ X) ⊆
        Finset.univ.filter (fun e : Fin m => b' e ∈ X.biUnion T) := by
      intro e he
      have hae : a' e ∈ X := (Finset.mem_filter.mp he).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨a' e, hae, Finset.mem_image.mpr ⟨e, by simp, rfl⟩⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp hHall
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  have hex : ∀ i : Fin n, ∃ e : Fin m, a' e = i ∧ b' e = f i := by
    intro i
    obtain ⟨e, he, hbe⟩ := Finset.mem_image.mp (hf_mem i)
    exact ⟨e, (Finset.mem_filter.mp he).2, hbe⟩
  choose edge hedge_a hedge_b using hex
  have hedge_inj : Function.Injective edge := by
    intro i j hij
    have := congrArg a' hij
    rwa [hedge_a, hedge_a] at this
  let S : Finset (Fin m) := Finset.univ.image edge
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fin]
  · intro i
    rw [← vdeg_src_dst a b dir S i]
    change (S.filter (fun e => a' e = i)).card + (S.filter (fun e => b' e = i)).card = 2
    have hfa : S.filter (fun e => a' e = i) = {edge i} := by
      ext e
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨k, rfl⟩, hak⟩
        rw [hedge_a] at hak
        rw [hak]
      · rintro rfl
        exact ⟨⟨i, rfl⟩, hedge_a i⟩
    obtain ⟨j, hfj⟩ := hf_bij.2 i
    have hfb : S.filter (fun e => b' e = i) = {edge j} := by
      ext e
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨k, rfl⟩, hbk⟩
        rw [hedge_b, ← hfj] at hbk
        rw [hf_inj hbk]
      · rintro rfl
        exact ⟨⟨j, rfl⟩, by rw [hedge_b, hfj]⟩
    rw [hfa, hfb]
    simp

end IMO2020P3

/--
There are $4n$ pebbles of weights $1, 2, 3, \ldots, 4n$. Each pebble is colored in one of $n$ colors and there are four pebbles of each color. Show that we can arrange the pebbles into two piles so that the following two conditions are both satisfied: 1) The total weights of both piles are the same. 2) Each pile contains two pebbles of each color.
-/
theorem imo_2020_p3 (n : ℕ) (PebbleSet : Finset (Pebble n)) (hP : PebbleSet.card = 4 * n)
    (h_weight : ∀ p ∈ PebbleSet, p.weight ∈ Finset.Icc 1 (4 * n))
    (h_ne_weight : ∀ p ∈ PebbleSet, ∀ q ∈ PebbleSet, p ≠ q → p.weight ≠ q.weight)
    (h_color : ∀ i, (PebbleSet.filter (fun p => p.color = i)).card = 4) :
    ∃ (P1 P2 : Finset (Pebble n)), P1 ∪ P2 = PebbleSet ∧ P1 ∩ P2 = ∅ ∧
    ∑ p ∈ P1, p.weight = ∑ p ∈ P2, p.weight ∧ (∀ i, (P1.filter (fun p => p.color = i)).card = 2) ∧
    (∀ i, (P2.filter (fun p => p.color = i)).card = 2) := by
  classical
  open Finset IMO2020P3 in
  have hw_inj : Set.InjOn Pebble.weight (PebbleSet : Set (Pebble n)) := by
    intro p hp q hq hpq
    by_contra hne
    exact h_ne_weight p hp q hq hne hpq
  have himg_eq : PebbleSet.image Pebble.weight = Finset.Icc 1 (4 * n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact h_weight p hp
    · rw [Finset.card_image_of_injOn hw_inj, hP, Nat.card_Icc]
      omega
  have hex_w : ∀ w ∈ Finset.Icc 1 (4 * n), ∃ p ∈ PebbleSet, p.weight = w := by
    intro w hw
    rw [← himg_eq] at hw
    exact Finset.mem_image.mp hw
  have hp_ex : ∀ k : Fin (2 * n), ∃ p ∈ PebbleSet, p.weight = k.val + 1 := by
    intro k
    exact hex_w (k.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hq_ex : ∀ k : Fin (2 * n), ∃ p ∈ PebbleSet, p.weight = 4 * n - k.val := by
    intro k
    exact hex_w (4 * n - k.val) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  choose p_of hp_mem hp_wt using hp_ex
  choose q_of hq_mem hq_wt using hq_ex
  have hp_inj : Function.Injective p_of := by
    intro k1 k2 h
    have hw := congrArg Pebble.weight h
    rw [hp_wt, hp_wt] at hw
    exact Fin.ext (by omega)
  have hq_inj : Function.Injective q_of := by
    intro k1 k2 h
    have hw := congrArg Pebble.weight h
    rw [hq_wt, hq_wt] at hw
    exact Fin.ext (by omega)
  have hpq_ne : ∀ k1 k2 : Fin (2 * n), p_of k1 ≠ q_of k2 := by
    intro k1 k2 h
    have hw := congrArg Pebble.weight h
    rw [hp_wt, hq_wt] at hw
    omega
  have hpq_disj : ∀ A B : Finset (Fin (2 * n)), Disjoint (A.image p_of) (B.image q_of) := by
    intro A B
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨k2, _, heq⟩ := Finset.mem_image.mp hp2
    exact hpq_ne k1 k2 heq.symm
  have hcover : Finset.univ.image p_of ∪ Finset.univ.image q_of = PebbleSet := by
    ext p
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact hp_mem k
      · exact hq_mem k
    · intro hp
      have hbw := Finset.mem_Icc.mp (h_weight p hp)
      by_cases hle : p.weight ≤ 2 * n
      · left
        let k : Fin (2 * n) := ⟨p.weight - 1, by omega⟩
        refine ⟨k, hw_inj (hp_mem k) hp ?_⟩
        rw [hp_wt]
        dsimp [k]
        omega
      · right
        let k : Fin (2 * n) := ⟨4 * n - p.weight, by omega⟩
        refine ⟨k, hw_inj (hq_mem k) hp ?_⟩
        rw [hq_wt]
        dsimp [k]
        omega
  let a : Fin (2 * n) → Fin n := fun k => (p_of k).color
  let b : Fin (2 * n) → Fin n := fun k => (q_of k).color
  have hfilter_union : ∀ S : Finset (Fin (2 * n)), ∀ i : Fin n,
      ((S.image p_of ∪ S.image q_of).filter (fun p => p.color = i)).card = vdeg a b S i := by
    intro S i
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      ((hpq_disj S S).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have h1 : ((S.image p_of).filter (fun p => p.color = i)).card =
        (S.filter (fun k => a k = i)).card := by
      have hEq : (S.image p_of).filter (fun p => p.color = i) =
          (S.filter (fun k => a k = i)).image p_of := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, a]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hc⟩; exact ⟨k, ⟨hk, hc⟩, rfl⟩
        · rintro ⟨k, ⟨hk, hc⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hc⟩
      rw [hEq, Finset.card_image_of_injective _ hp_inj]
    have h2 : ((S.image q_of).filter (fun p => p.color = i)).card =
        (S.filter (fun k => b k = i)).card := by
      have hEq : (S.image q_of).filter (fun p => p.color = i) =
          (S.filter (fun k => b k = i)).image q_of := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, b]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hc⟩; exact ⟨k, ⟨hk, hc⟩, rfl⟩
        · rintro ⟨k, ⟨hk, hc⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hc⟩
      rw [hEq, Finset.card_image_of_injective _ hq_inj]
    rw [h1, h2]
    rfl
  have hdeg : ∀ i : Fin n, vdeg a b Finset.univ i = 4 := by
    intro i
    rw [← hfilter_union Finset.univ i, hcover]
    exact h_color i
  obtain ⟨S, hScard, hSdeg⟩ := four_regular_factor a b hdeg
  let P1 : Finset (Pebble n) := S.image p_of ∪ S.image q_of
  let P2 : Finset (Pebble n) := Sᶜ.image p_of ∪ Sᶜ.image q_of
  have hP12_union : P1 ∪ P2 = PebbleSet := by
    rw [← hcover]
    ext p
    simp only [P1, P2, Finset.mem_union, Finset.mem_image, Finset.mem_compl, Finset.mem_univ,
      true_and]
    constructor
    · rintro ((⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) | (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩))
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · by_cases hk : k ∈ S
        · exact Or.inl (Or.inl ⟨k, hk, rfl⟩)
        · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
      · by_cases hk : k ∈ S
        · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
        · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
  have hP12_disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P1, P2, Finset.mem_union, Finset.mem_image, Finset.mem_compl] at hp1 hp2
    rcases hp1 with ⟨k1, hk1, rfl⟩ | ⟨k1, hk1, rfl⟩ <;>
      rcases hp2 with ⟨k2, hk2, heq⟩ | ⟨k2, hk2, heq⟩
    · exact hk2 (hp_inj heq ▸ hk1)
    · exact hpq_ne k1 k2 heq.symm
    · exact hpq_ne k2 k1 heq
    · exact hk2 (hq_inj heq ▸ hk1)
  have hsum_set : ∀ T : Finset (Fin (2 * n)),
      ∑ p ∈ T.image p_of ∪ T.image q_of, p.weight = T.card * (4 * n + 1) := by
    intro T
    rw [Finset.sum_union (hpq_disj T T)]
    rw [Finset.sum_image (fun x _ y _ h => hp_inj h)]
    rw [Finset.sum_image (fun x _ y _ h => hq_inj h)]
    rw [← Finset.sum_add_distrib]
    have hcongr : ∑ k ∈ T, ((p_of k).weight + (q_of k).weight) = ∑ _k ∈ T, (4 * n + 1) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hp_wt k, hq_wt k]
      omega
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hSccard : Sᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
    omega
  refine ⟨P1, P2, hP12_union, Finset.disjoint_iff_inter_eq_empty.mp hP12_disj, ?_, ?_, ?_⟩
  · rw [hsum_set S, hsum_set Sᶜ, hScard, hSccard]
  · intro i
    rw [hfilter_union S i]
    exact hSdeg i
  · intro i
    have htot := h_color i
    rw [← hP12_union, Finset.filter_union,
      Finset.card_union_of_disjoint (hP12_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))] at htot
    have h1 : (P1.filter (fun p => p.color = i)).card = 2 := by
      rw [hfilter_union S i]; exact hSdeg i
    omega
