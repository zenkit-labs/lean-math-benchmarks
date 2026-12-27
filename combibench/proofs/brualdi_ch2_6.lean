import Mathlib

abbrev brualdi_ch2_6_solution : ℕ := 94830

private def validDigits : Finset ℕ := {0, 1, 3, 4, 5, 6, 8, 9}

private lemma mem_validDigits {d : ℕ} : d ∈ validDigits ↔ d < 10 ∧ d ≠ 2 ∧ d ≠ 7 := by
  simp only [validDigits, Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma card_validDigits_ne_zero :
    Fintype.card {x : validDigits // (x : ℕ) ≠ 0} = 7 := by
  decide

private lemma card_validDigits_ne_one (a : validDigits) :
    Fintype.card {x : validDigits // x ≠ a} = 7 := by
  revert a
  decide

private lemma card_validDigits_ne_two (a b : validDigits) (hab : a ≠ b) :
    Fintype.card {x : validDigits // x ≠ a ∧ x ≠ b} = 6 := by
  revert a b hab
  decide

private lemma card_top2_valid :
    Fintype.card {p : validDigits × validDigits //
      p.1 ≠ p.2 ∧ ((p.2 : ℕ) ≥ 6 ∨ ((p.2 : ℕ) = 5 ∧ (p.1 : ℕ) ≥ 4))} = 25 := by
  decide

private lemma card_emb_last_ne_zero (m : ℕ) :
    Fintype.card {f : Fin (m + 1) ↪ validDigits // (f (Fin.last m) : ℕ) ≠ 0} =
      7 * Nat.descFactorial 7 m := by
  classical
  let e : {f : Fin (m + 1) ↪ validDigits // (f (Fin.last m) : ℕ) ≠ 0} ≃
      (a : {x : validDigits // (x : ℕ) ≠ 0}) × (Fin m ↪ {x : validDigits // x ≠ a.1}) :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨⟨f (Fin.last m), hf⟩,
         ⟨fun i => ⟨f i.castSucc, fun h => Fin.castSucc_ne_last i (f.injective h)⟩,
          fun i j h => Fin.castSucc_injective m (f.injective (congrArg Subtype.val h))⟩⟩
      invFun := fun ⟨a, g⟩ =>
        ⟨⟨Fin.lastCases a.1 (fun i => (g i).1), by
            intro i j
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
              simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
              exact absurd h.symm (g j').2
            · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
              · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
                exact absurd h (g i').2
              · simp only [Fin.lastCases_castSucc] at h
                exact congrArg Fin.castSucc (g.injective (Subtype.ext h))⟩,
         by simpa using a.2⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        ext i
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
      right_inv := fun ⟨a, g⟩ => by
        dsimp only
        refine Sigma.ext (Subtype.ext (by simp)) ?_
        have aux : ∀ (b : {x : validDigits // (x : ℕ) ≠ 0}) (_ : b = a)
            (f : Fin m ↪ {x : validDigits // x ≠ b.1}),
            (∀ i, (f i).1 = (g i).1) → HEq f g := by
          rintro _ rfl f hf
          exact heq_of_eq (Function.Embedding.ext fun i => Subtype.ext (hf i))
        exact aux _ (Subtype.ext (by simp)) _ (fun i => by simp) }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hterm : ∀ a : {x : validDigits // (x : ℕ) ≠ 0},
      Fintype.card (Fin m ↪ {x : validDigits // x ≠ a.1}) = Nat.descFactorial 7 m := by
    intro a
    rw [Fintype.card_embedding_eq, Fintype.card_fin, card_validDigits_ne_one a.1]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_validDigits_ne_zero, smul_eq_mul]

private lemma card_emb_four :
    Fintype.card {f : Fin 4 ↪ validDigits //
      (f 3 : ℕ) ≥ 6 ∨ ((f 3 : ℕ) = 5 ∧ (f 2 : ℕ) ≥ 4)} = 750 := by
  classical
  let P := {p : validDigits × validDigits //
      p.1 ≠ p.2 ∧ ((p.2 : ℕ) ≥ 6 ∨ ((p.2 : ℕ) = 5 ∧ (p.1 : ℕ) ≥ 4))}
  let e : {f : Fin 4 ↪ validDigits //
      (f 3 : ℕ) ≥ 6 ∨ ((f 3 : ℕ) = 5 ∧ (f 2 : ℕ) ≥ 4)} ≃
      (p : P) × (Fin 2 ↪ {x : validDigits // x ≠ p.1.1 ∧ x ≠ p.1.2}) :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨⟨(f 2, f 3), ⟨fun h => by have := f.injective h; omega, hf⟩⟩,
         ⟨fun i => ⟨f ⟨i.1, by omega⟩,
            ⟨fun h => by have := f.injective h; fin_cases i <;> simp at this,
             fun h => by have := f.injective h; fin_cases i <;> simp at this⟩⟩,
          fun i j h => by
            have hij := f.injective (congrArg Subtype.val h)
            exact Fin.ext (by simpa using congrArg Fin.val hij)⟩⟩
      invFun := fun ⟨⟨⟨a, b⟩, hab, hcond⟩, g⟩ =>
        ⟨⟨fun i => match i with
            | ⟨0, _⟩ => (g 0).1
            | ⟨1, _⟩ => (g 1).1
            | ⟨2, _⟩ => a
            | ⟨3, _⟩ => b,
          by
            intro i j h
            fin_cases i <;> fin_cases j <;> simp at h ⊢
            · exact absurd (g.injective (Subtype.ext h)) (by decide)
            · exact absurd h (g 0).2.1
            · exact absurd h (g 0).2.2
            · exact absurd (g.injective (Subtype.ext h)) (by decide)
            · exact absurd h (g 1).2.1
            · exact absurd h (g 1).2.2
            · exact absurd h.symm (g 0).2.1
            · exact absurd h.symm (g 1).2.1
            · exact absurd h hab
            · exact absurd h.symm (g 0).2.2
            · exact absurd h.symm (g 1).2.2
            · exact absurd h.symm hab⟩,
         hcond⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        ext i
        fin_cases i <;> rfl
      right_inv := fun ⟨⟨⟨a, b⟩, hab, hcond⟩, g⟩ => by
        refine Sigma.ext ?_ ?_
        · rfl
        · apply heq_of_eq
          ext i
          fin_cases i <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hterm : ∀ p : P,
      Fintype.card (Fin 2 ↪ {x : validDigits // x ≠ p.1.1 ∧ x ≠ p.1.2}) = 30 := by
    intro ⟨⟨a, b⟩, hab, _⟩
    rw [Fintype.card_embedding_eq, Fintype.card_fin, card_validDigits_ne_two a b hab]
    decide
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_top2_valid, smul_eq_mul]

private lemma digits_len_bounds {n : ℕ}
    (hgt : n > 5400) (hnodup : (Nat.digits 10 n).Nodup)
    (h2 : 2 ∉ Nat.digits 10 n) (h7 : 7 ∉ Nat.digits 10 n) :
    (Nat.digits 10 n).length ∈ Finset.Icc 4 8 := by
  rw [Finset.mem_Icc]
  constructor
  · by_contra hlt
    push_neg at hlt
    have hle : (Nat.digits 10 n).length ≤ 3 := by omega
    have hlt10 : n < 10 ^ 3 := (Nat.digits_length_le_iff (by norm_num : 1 < 10) n).mp hle
    omega
  · have hsub : (Nat.digits 10 n).toFinset ⊆ validDigits := by
      intro d hd
      rw [List.mem_toFinset] at hd
      rw [mem_validDigits]
      refine ⟨Nat.digits_lt_base (by norm_num) hd, ?_, ?_⟩
      · rintro rfl; exact h2 hd
      · rintro rfl; exact h7 hd
    calc (Nat.digits 10 n).length
        = (Nat.digits 10 n).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ validDigits.card := Finset.card_le_card hsub
      _ = 8 := by decide

private lemma digits_ofDigits_ofFn {m : ℕ} (f : Fin (m + 1) ↪ validDigits)
    (hf : (f (Fin.last m) : ℕ) ≠ 0) :
    Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (fun i : Fin (m + 1) => (f i : ℕ)))) =
      List.ofFn (fun i : Fin (m + 1) => (f i : ℕ)) := by
  refine Nat.digits_ofDigits 10 (by norm_num) _ ?_ ?_
  · intro d hd
    rw [List.mem_ofFn] at hd
    obtain ⟨i, rfl⟩ := hd
    exact (mem_validDigits.mp (f i).2).1
  · intro hne
    rw [List.getLast_eq_getElem]
    simp only [List.getElem_ofFn, List.length_ofFn, Nat.add_sub_cancel]
    exact hf

private lemma ofFn_digits_eq {k n : ℕ} (hlen : (Nat.digits 10 n).length = k) :
    List.ofFn (fun i : Fin k => (Nat.digits 10 n)[i.1]'(by omega)) = Nat.digits 10 n := by
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
  simp only [List.getElem_ofFn]

private lemma card_filter_len_ge_five (s : Finset ℕ)
    (hs : ∀ n, n ∈ s ↔ n > 5400 ∧ (Nat.digits 10 n).Nodup ∧ 2 ∉ (Nat.digits 10 n) ∧ 7 ∉ (Nat.digits 10 n))
    (m : ℕ) (hm : 4 ≤ m) :
    (s.filter (fun n => (Nat.digits 10 n).length = m + 1)).card = 7 * Nat.descFactorial 7 m := by
  classical
  let T := s.filter (fun n => (Nat.digits 10 n).length = m + 1)
  have hcard : T.card = Fintype.card T := (Fintype.card_coe T).symm
  rw [hcard, ← card_emb_last_ne_zero m]
  refine Fintype.card_congr
    { toFun := fun x =>
        ⟨⟨fun i =>
            ⟨(Nat.digits 10 x.1)[i.1]'(by have := (Finset.mem_filter.mp x.2).2; omega), by
              have hns := (Finset.mem_filter.mp x.2).1
              have hlen := (Finset.mem_filter.mp x.2).2
              obtain ⟨_, _, h2, h7⟩ := (hs x.1).mp hns
              have hd : (Nat.digits 10 x.1)[i.1]'(by omega) ∈ Nat.digits 10 x.1 :=
                List.getElem_mem _
              rw [mem_validDigits]
              exact ⟨Nat.digits_lt_base (by norm_num) hd, fun h => h2 (h ▸ hd), fun h => h7 (h ▸ hd)⟩⟩,
          by
            intro i j hij
            have hns := (Finset.mem_filter.mp x.2).1
            have hlen := (Finset.mem_filter.mp x.2).2
            obtain ⟨_, hnodup, _, _⟩ := (hs x.1).mp hns
            have hval : (Nat.digits 10 x.1)[i.1]'(by omega) =
                (Nat.digits 10 x.1)[j.1]'(by omega) := congrArg Subtype.val hij
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hval)⟩,
         by
            have hns := (Finset.mem_filter.mp x.2).1
            have hlen := (Finset.mem_filter.mp x.2).2
            obtain ⟨hgt, _, _, _⟩ := (hs x.1).mp hns
            have hne : Nat.digits 10 x.1 ≠ [] := by
              intro hnil; rw [hnil] at hlen; simp at hlen
            have hlast : (Nat.digits 10 x.1)[(Fin.last m).1]'(by omega) =
                (Nat.digits 10 x.1).getLast hne := by
              rw [List.getLast_eq_getElem]
              congr 1
              simp [Fin.last, hlen]
            change (Nat.digits 10 x.1)[(Fin.last m).1]'(by omega) ≠ 0
            rw [hlast]
            exact Nat.getLast_digit_ne_zero 10 (by omega)⟩
      invFun := fun y =>
        ⟨Nat.ofDigits 10 (List.ofFn (fun i : Fin (m + 1) => (y.1 i : ℕ))), by
          have hdig := digits_ofDigits_ofFn y.1 y.2
          have hlen : (Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (fun i : Fin (m + 1) => (y.1 i : ℕ))))).length = m + 1 := by
            rw [hdig, List.length_ofFn]
          have hgt : Nat.ofDigits 10 (List.ofFn (fun i : Fin (m + 1) => (y.1 i : ℕ))) > 5400 := by
            by_contra hle
            push_neg at hle
            have hlt10 : Nat.ofDigits 10 (List.ofFn (fun i : Fin (m + 1) => (y.1 i : ℕ))) < 10 ^ 4 := by omega
            have hlen4 : (Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (fun i : Fin (m + 1) => (y.1 i : ℕ))))).length ≤ 4 :=
              (Nat.digits_length_le_iff (by norm_num : 1 < 10) _).mpr hlt10
            omega
          have hnodup : (Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (fun i : Fin (m + 1) => (y.1 i : ℕ))))).Nodup := by
            rw [hdig]
            exact List.nodup_ofFn.mpr (Subtype.val_injective.comp y.1.injective)
          have h2 : 2 ∉ Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (fun i : Fin (m + 1) => (y.1 i : ℕ)))) := by
            rw [hdig, List.mem_ofFn]
            rintro ⟨i, hi⟩
            exact (mem_validDigits.mp (y.1 i).2).2.1 hi
          have h7 : 7 ∉ Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (fun i : Fin (m + 1) => (y.1 i : ℕ)))) := by
            rw [hdig, List.mem_ofFn]
            rintro ⟨i, hi⟩
            exact (mem_validDigits.mp (y.1 i).2).2.2 hi
          exact Finset.mem_filter.mpr ⟨(hs _).mpr ⟨hgt, hnodup, h2, h7⟩, hlen⟩⟩
      left_inv := fun ⟨n, hn⟩ => by
        apply Subtype.ext
        have hlen : (Nat.digits 10 n).length = m + 1 := (Finset.mem_filter.mp hn).2
        change Nat.ofDigits 10 (List.ofFn (fun i : Fin (m + 1) => (Nat.digits 10 n)[i.1]'(by omega))) = n
        rw [ofFn_digits_eq hlen, Nat.ofDigits_digits]
      right_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        ext i
        have hdig := digits_ofDigits_ofFn f hf
        change (Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (fun j : Fin (m + 1) => (f j : ℕ)))))[i.1]'_ = (f i : ℕ)
        simp only [hdig, List.getElem_ofFn] }

private lemma ofDigits_four_gt_iff (f : Fin 4 ↪ validDigits) :
    Nat.ofDigits 10 (List.ofFn (fun i : Fin 4 => (f i : ℕ))) > 5400 ∧ (f 3 : ℕ) ≠ 0 ↔
      (f 3 : ℕ) ≥ 6 ∨ ((f 3 : ℕ) = 5 ∧ (f 2 : ℕ) ≥ 4) := by
  have hof : List.ofFn (fun i : Fin 4 => (f i : ℕ)) =
      [(f 0 : ℕ), (f 1 : ℕ), (f 2 : ℕ), (f 3 : ℕ)] := by
    simp [List.ofFn_succ]
  rw [hof]
  simp only [Nat.ofDigits, Nat.cast_id, mul_zero, add_zero]
  have h0 : (f 0 : ℕ) < 10 := (mem_validDigits.mp (f 0).2).1
  have h1 : (f 1 : ℕ) < 10 := (mem_validDigits.mp (f 1).2).1
  have h2 : (f 2 : ℕ) < 10 := (mem_validDigits.mp (f 2).2).1
  have h3 : (f 3 : ℕ) < 10 := (mem_validDigits.mp (f 3).2).1
  have h01 : (f 0 : ℕ) ≠ (f 1 : ℕ) := by
    intro h
    have := f.injective (Subtype.ext h)
    exact absurd this (by decide)
  omega

private lemma card_filter_len_four (s : Finset ℕ)
    (hs : ∀ n, n ∈ s ↔ n > 5400 ∧ (Nat.digits 10 n).Nodup ∧ 2 ∉ (Nat.digits 10 n) ∧ 7 ∉ (Nat.digits 10 n)) :
    (s.filter (fun n => (Nat.digits 10 n).length = 4)).card = 750 := by
  classical
  let T := s.filter (fun n => (Nat.digits 10 n).length = 4)
  have hcard : T.card = Fintype.card T := (Fintype.card_coe T).symm
  rw [hcard, ← card_emb_four]
  refine Fintype.card_congr
    { toFun := fun x =>
        ⟨⟨fun i =>
            ⟨(Nat.digits 10 x.1)[i.1]'(by have := (Finset.mem_filter.mp x.2).2; omega), by
              have hns := (Finset.mem_filter.mp x.2).1
              have hlen := (Finset.mem_filter.mp x.2).2
              obtain ⟨_, _, h2, h7⟩ := (hs x.1).mp hns
              have hd : (Nat.digits 10 x.1)[i.1]'(by omega) ∈ Nat.digits 10 x.1 :=
                List.getElem_mem _
              rw [mem_validDigits]
              exact ⟨Nat.digits_lt_base (by norm_num) hd, fun h => h2 (h ▸ hd), fun h => h7 (h ▸ hd)⟩⟩,
          by
            intro i j hij
            have hns := (Finset.mem_filter.mp x.2).1
            have hlen := (Finset.mem_filter.mp x.2).2
            obtain ⟨_, hnodup, _, _⟩ := (hs x.1).mp hns
            have hval : (Nat.digits 10 x.1)[i.1]'(by omega) =
                (Nat.digits 10 x.1)[j.1]'(by omega) := congrArg Subtype.val hij
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hval)⟩,
         by
            have hns := (Finset.mem_filter.mp x.2).1
            have hlen := (Finset.mem_filter.mp x.2).2
            obtain ⟨hgt, hnodup, h2, h7⟩ := (hs x.1).mp hns
            rw [← ofDigits_four_gt_iff]
            have hofFn : List.ofFn (fun i : Fin 4 => (Nat.digits 10 x.1)[i.1]'(by omega)) =
                Nat.digits 10 x.1 := ofFn_digits_eq hlen
            change Nat.ofDigits 10 (List.ofFn (fun i : Fin 4 => (Nat.digits 10 x.1)[i.1]'(by omega))) > 5400 ∧
              (Nat.digits 10 x.1)[3]'(by omega) ≠ 0
            rw [hofFn, Nat.ofDigits_digits]
            refine ⟨hgt, ?_⟩
            have hne : Nat.digits 10 x.1 ≠ [] := by
              intro hnil; rw [hnil] at hlen; simp at hlen
            have hlast : (Nat.digits 10 x.1)[3]'(by omega) = (Nat.digits 10 x.1).getLast hne := by
              rw [List.getLast_eq_getElem]
              congr 1
              omega
            rw [hlast]
            exact Nat.getLast_digit_ne_zero 10 (by omega)⟩
      invFun := fun y =>
        ⟨Nat.ofDigits 10 (List.ofFn (fun i : Fin 4 => (y.1 i : ℕ))), by
          obtain ⟨hgt, h3ne⟩ := (ofDigits_four_gt_iff y.1).mpr y.2
          have hdig := digits_ofDigits_ofFn y.1 h3ne
          have hlen : (Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (fun i : Fin 4 => (y.1 i : ℕ))))).length = 4 := by
            rw [hdig, List.length_ofFn]
          have hnodup : (Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (fun i : Fin 4 => (y.1 i : ℕ))))).Nodup := by
            rw [hdig]
            exact List.nodup_ofFn.mpr (Subtype.val_injective.comp y.1.injective)
          have h2 : 2 ∉ Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (fun i : Fin 4 => (y.1 i : ℕ)))) := by
            rw [hdig, List.mem_ofFn]
            rintro ⟨i, hi⟩
            exact (mem_validDigits.mp (y.1 i).2).2.1 hi
          have h7 : 7 ∉ Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (fun i : Fin 4 => (y.1 i : ℕ)))) := by
            rw [hdig, List.mem_ofFn]
            rintro ⟨i, hi⟩
            exact (mem_validDigits.mp (y.1 i).2).2.2 hi
          exact Finset.mem_filter.mpr ⟨(hs _).mpr ⟨hgt, hnodup, h2, h7⟩, hlen⟩⟩
      left_inv := fun ⟨n, hn⟩ => by
        apply Subtype.ext
        have hlen : (Nat.digits 10 n).length = 4 := (Finset.mem_filter.mp hn).2
        change Nat.ofDigits 10 (List.ofFn (fun i : Fin 4 => (Nat.digits 10 n)[i.1]'(by omega))) = n
        rw [ofFn_digits_eq hlen, Nat.ofDigits_digits]
      right_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        ext i
        obtain ⟨_, h3ne⟩ := (ofDigits_four_gt_iff f).mpr hf
        have hdig := digits_ofDigits_ofFn f h3ne
        change (Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (fun j : Fin 4 => (f j : ℕ)))))[i.1]'_ = (f i : ℕ)
        simp only [hdig, List.getElem_ofFn] }

/--
How many integers greater than 5400 have both of the following properties? (a) The digits are distinct. (b) The digits 2 and 7 do not occur.
-/
theorem brualdi_ch2_6 (s : Finset ℕ)
    (hs : ∀ n, n ∈ s ↔ n > 5400 ∧ (Nat.digits 10 n).Nodup ∧ 2 ∉ (Nat.digits 10 n) ∧ 7 ∉ (Nat.digits 10 n)) :
    s.card = brualdi_ch2_6_solution := by
  have hpart : s = (Finset.Icc 4 8).biUnion (fun k => s.filter (fun n => (Nat.digits 10 n).length = k)) := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hn
      obtain ⟨hgt, hnodup, h2, h7⟩ := (hs n).mp hn
      exact ⟨(Nat.digits 10 n).length, digits_len_bounds hgt hnodup h2 h7, hn, rfl⟩
    · rintro ⟨_, _, hn, _⟩
      exact hn
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 4 8 : Set ℕ)
      (fun k => s.filter (fun n => (Nat.digits 10 n).length = k)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [Finset.mem_filter] at hn₁ hn₂
    exact hne (hn₁.2.symm.trans hn₂.2)
  rw [hpart, Finset.card_biUnion hdisj]
  have hIcc : Finset.Icc 4 8 = ({4, 5, 6, 7, 8} : Finset ℕ) := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  rw [card_filter_len_four s hs,
      card_filter_len_ge_five s hs 4 (by omega),
      card_filter_len_ge_five s hs 5 (by omega),
      card_filter_len_ge_five s hs 6 (by omega),
      card_filter_len_ge_five s hs 7 (by omega)]
  decide
