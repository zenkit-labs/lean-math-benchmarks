import Mathlib

abbrev sortedList (n : ℕ) := (List.range (2 * n))|>.map
  (fun i ↦ if i < n then 0 else 1)

-- Returns the indices of the first and last elements of the longest chain containing the kth coin
def checkList (k : ℕ) : List ℕ → ℕ × ℕ := fun L ↦ Id.run do
  let mut i0 := k - 1
  let mut i1 := k - 1
  for i in [k : L.length] do
    if L[i]! = L[k-1]! then
      i1 := i1 + 1
    else break
  for j in [1 : k] do
    if L[k-1-j]! = L[k-1]! then
      i0 := i0 - 1
    else break
  return (i0, i1)

abbrev action (k : ℕ) : List ℕ → List ℕ := fun L ↦
  (List.range ((checkList k L).2 - (checkList k L).1 + 1)).map (fun _ ↦ L[k-1]!) ++
  (List.range (checkList k L).1).map (fun i ↦ L[i]!) ++
  (List.range (L.length - (checkList k L).2 - 1)).map (fun i ↦ L[i + (checkList k L).2 + 1]!)

abbrev pown (k m : ℕ) : List ℕ → List ℕ := fun L ↦ Id.run do
  let mut L' := L
  for _ in [0 : m] do
    L' := action k L'
  return L'

abbrev checkLeft (n : ℕ) : List ℕ → Bool := fun L ↦ Id.run do
  for i in [0 : n] do
    if L[i]! ≠ L[0]! then
      return false
    else continue
  return true

def initial (n : ℕ) : Finset (List ℕ) := (List.replicate n 0 ++ List.replicate n 1).permutations.toFinset

abbrev imo_2022_p1_solution : ℕ → Set (ℕ × ℕ) :=
  fun n => {p : ℕ × ℕ | n = p.1 ∧ n ≤ p.2 ∧ 2 * p.2 ≤ 3 * n + 1}

section Helpers

-- 1. Bridge Id.run do loops to pure mathematical specs

private lemma forIn'_pown_aux (k : ℕ) :
    ∀ (l : List ℕ) (L : List ℕ),
      (forIn' (m := Id) l L (fun _ _ acc => pure (ForInStep.yield (action k acc)))).run =
        (action k)^[l.length] L
  | [], L => rfl
  | _ :: xs, L => by
    simp only [List.forIn'_cons, List.length_cons, Function.iterate_succ_apply]
    exact forIn'_pown_aux k xs (action k L)

private lemma pown_eq_iterate (k m : ℕ) (L : List ℕ) :
    pown k m L = (action k)^[m] L := by
  unfold pown
  change (forIn' (m := Id) [0 : m] L (fun _ _ acc => pure (ForInStep.yield (action k acc)))).run = _
  rw [Std.Range.forIn'_eq_forIn'_range']
  rw [forIn'_pown_aux]
  simp [Std.Range.size]

private lemma forIn_checkLeft_aux (L : List ℕ) :
    ∀ (l : List ℕ),
      (forIn (m := Id) l (⟨none, PUnit.unit⟩ : MProd (Option Bool) PUnit)
        (fun i r =>
          have _ := r.snd
          if L[i]! ≠ L[0]! then pure (ForInStep.done ⟨some false, PUnit.unit⟩)
          else pure (ForInStep.yield ⟨none, PUnit.unit⟩))).run.fst =
        if ∀ i ∈ l, L[i]! = L[0]! then none else some false
  | [] => by simp
  | x :: xs => by
    simp only [List.forIn_cons, List.mem_cons, forall_eq_or_imp]
    by_cases h : L[x]! = L[0]!
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, true_and, pure_bind]
      exact forIn_checkLeft_aux L xs
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, false_and]
      rfl

private lemma checkLeft_eq_true_iff (n : ℕ) (L : List ℕ) :
    checkLeft n L = true ↔ ∀ i < n, L[i]! = L[0]! := by
  have h1 : checkLeft n L =
      match (forIn (m := Id) [0 : n] (⟨none, PUnit.unit⟩ : MProd (Option Bool) PUnit)
        (fun i r =>
          have _ := r.snd
          if L[i]! ≠ L[0]! then pure (ForInStep.done ⟨some false, PUnit.unit⟩)
          else pure (ForInStep.yield ⟨none, PUnit.unit⟩))).run.fst with
      | none => true
      | some a => a := rfl
  rw [h1, Std.Range.forIn_eq_forIn_range', forIn_checkLeft_aux]
  have hmem : ∀ i, i ∈ List.range' 0 ([0 : n]).size 1 ↔ i < n := by
    intro i
    simp [Std.Range.size]
  split_ifs with hall
  · simp only [true_iff]
    intro i hi
    exact hall i ((hmem i).mpr hi)
  · simp only [false_iff]
    intro h
    exact hall (fun i hi => h i ((hmem i).mp hi))

private lemma forIn'_right_aux (L : List ℕ) (c : ℕ) :
    ∀ (m a acc : ℕ),
      let r := (forIn' (m := Id) (List.range' a m 1) acc
        (fun i _ s => if L[i]! = c then pure (ForInStep.yield (s + 1))
          else pure (ForInStep.done s))).run
      acc ≤ r ∧ r ≤ acc + m ∧
      (∀ t < r - acc, L[a + t]! = c) ∧
      (r < acc + m → L[a + (r - acc)]! ≠ c)
  | 0, a, acc => by
    simp only [List.range'_zero, List.forIn'_nil, Id.run_pure]
    refine ⟨le_rfl, le_rfl, fun t ht => by omega, fun h => by omega⟩
  | m + 1, a, acc => by
    simp only [List.range'_succ, List.forIn'_cons]
    by_cases h : L[a]! = c
    · simp only [h, ↓reduceIte, pure_bind]
      have ih := forIn'_right_aux L c m (a + 1) (acc + 1)
      dsimp only at ih ⊢
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro t ht
        rcases t with _ | t
        · simpa using h
        · have := ih.2.2.1 t (by omega)
          convert this using 2; omega
      · intro hlt
        have := ih.2.2.2 (by omega)
        convert this using 2; omega
    · simp only [h, ↓reduceIte]
      change acc ≤ acc ∧ acc ≤ acc + (m + 1) ∧
        (∀ t < acc - acc, L[a + t]! = c) ∧ (acc < acc + (m + 1) → L[a + (acc - acc)]! ≠ c)
      refine ⟨le_rfl, by omega, fun t ht => by omega, fun _ => by simpa using h⟩

private lemma forIn'_left_aux (L : List ℕ) (c k : ℕ) :
    ∀ (m a acc : ℕ), m ≤ acc →
      let r := (forIn' (m := Id) (List.range' a m 1) acc
        (fun j _ s => if L[k - 1 - j]! = c then pure (ForInStep.yield (s - 1))
          else pure (ForInStep.done s))).run
      acc - m ≤ r ∧ r ≤ acc ∧
      (∀ t < acc - r, L[k - 1 - (a + t)]! = c) ∧
      (acc - m < r → L[k - 1 - (a + (acc - r))]! ≠ c)
  | 0, a, acc, _ => by
    simp only [List.range'_zero, List.forIn'_nil, Id.run_pure]
    refine ⟨by omega, le_rfl, fun t ht => by omega, fun h => by omega⟩
  | m + 1, a, acc, hma => by
    simp only [List.range'_succ, List.forIn'_cons]
    by_cases h : L[k - 1 - a]! = c
    · simp only [h, ↓reduceIte, pure_bind]
      have ih := forIn'_left_aux L c k m (a + 1) (acc - 1) (by omega)
      dsimp only at ih ⊢
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro t ht
        rcases t with _ | t
        · simpa using h
        · have := ih.2.2.1 t (by omega)
          convert this using 2; omega
      · intro hlt
        have := ih.2.2.2 (by omega)
        convert this using 2; omega
    · simp only [h, ↓reduceIte]
      change acc - (m + 1) ≤ acc ∧ acc ≤ acc ∧
        (∀ t < acc - acc, L[k - 1 - (a + t)]! = c) ∧
        (acc - (m + 1) < acc → L[k - 1 - (a + (acc - acc))]! ≠ c)
      refine ⟨by omega, le_rfl, fun t ht => by omega, fun _ => by simpa using h⟩

private lemma checkList_spec {k : ℕ} {L : List ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ L.length) :
    let i0 := (checkList k L).1
    let i1 := (checkList k L).2
    i0 ≤ k - 1 ∧ k - 1 ≤ i1 ∧ i1 < L.length ∧
    (∀ i, i0 ≤ i → i ≤ i1 → L[i]! = L[k - 1]!) ∧
    (0 < i0 → L[i0 - 1]! ≠ L[k - 1]!) ∧
    (i1 + 1 < L.length → L[i1 + 1]! ≠ L[k - 1]!) := by
  have hsr : ([k : L.length]).size = L.length - k := by simp [Std.Range.size]
  have hsl : ([1 : k]).size = k - 1 := by simp [Std.Range.size]
  have hdef : checkList k L =
      ((forIn' (m := Id) [1 : k] (k - 1)
          (fun j _ s => if L[k - 1 - j]! = L[k - 1]! then pure (ForInStep.yield (s - 1))
            else pure (ForInStep.done s))).run,
       (forIn' (m := Id) [k : L.length] (k - 1)
          (fun i _ s => if L[i]! = L[k - 1]! then pure (ForInStep.yield (s + 1))
            else pure (ForInStep.done s))).run) := rfl
  rw [hdef]
  dsimp only
  have heq_r : (forIn' (m := Id) [k : L.length] (k - 1)
      (fun i _ s => if L[i]! = L[k - 1]! then pure (ForInStep.yield (s + 1))
        else pure (ForInStep.done s))).run =
      (forIn' (m := Id) (List.range' k (L.length - k) 1) (k - 1)
      (fun i _ s => if L[i]! = L[k - 1]! then pure (ForInStep.yield (s + 1))
        else pure (ForInStep.done s))).run := by
    rw [Std.Range.forIn'_eq_forIn'_range']
    change (forIn' (m := Id) (List.range' k ([k : L.length]).size 1) (k - 1)
      (fun i _ s => if L[i]! = L[k - 1]! then pure (ForInStep.yield (s + 1))
        else pure (ForInStep.done s))).run = _
    rw [hsr]
  have heq_l : (forIn' (m := Id) [1 : k] (k - 1)
      (fun j _ s => if L[k - 1 - j]! = L[k - 1]! then pure (ForInStep.yield (s - 1))
        else pure (ForInStep.done s))).run =
      (forIn' (m := Id) (List.range' 1 (k - 1) 1) (k - 1)
      (fun j _ s => if L[k - 1 - j]! = L[k - 1]! then pure (ForInStep.yield (s - 1))
        else pure (ForInStep.done s))).run := by
    rw [Std.Range.forIn'_eq_forIn'_range']
    change (forIn' (m := Id) (List.range' 1 ([1 : k]).size 1) (k - 1)
      (fun j _ s => if L[k - 1 - j]! = L[k - 1]! then pure (ForInStep.yield (s - 1))
        else pure (ForInStep.done s))).run = _
    rw [hsl]
  rw [heq_r, heq_l]
  have hr := forIn'_right_aux L L[k - 1]! (L.length - k) k (k - 1)
  have hl := forIn'_left_aux L L[k - 1]! k (k - 1) 1 (k - 1) le_rfl
  dsimp only at hr hl
  refine ⟨hl.2.1, hr.1, by omega, ?_, ?_, ?_⟩
  · intro i hi0 hi1
    rcases lt_trichotomy i (k - 1) with hlt | rfl | hgt
    · have := hl.2.2.1 (k - 1 - i - 1) (by omega)
      convert this using 2; omega
    · rfl
    · have := hr.2.2.1 (i - k) (by omega)
      convert this using 2; omega
  · intro hpos
    have := hl.2.2.2 (by omega)
    convert this using 2; omega
  · intro hlt
    have := hr.2.2.2 (by omega)
    convert this using 2; omega

private lemma checkList_eq_iff {k i0 i1 : ℕ} {L : List ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ L.length)
    (h1 : i0 ≤ k - 1) (h2 : k - 1 ≤ i1) (h3 : i1 < L.length)
    (h4 : ∀ i, i0 ≤ i → i ≤ i1 → L[i]! = L[k - 1]!)
    (h5 : 0 < i0 → L[i0 - 1]! ≠ L[k - 1]!)
    (h6 : i1 + 1 < L.length → L[i1 + 1]! ≠ L[k - 1]!) :
    checkList k L = (i0, i1) := by
  have hs := checkList_spec hk1 hk2
  rcases hcl : checkList k L with ⟨j0, j1⟩
  rw [hcl] at hs
  dsimp only at hs
  have hj0 : j0 = i0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h5 (by omega) (hs.2.2.2.1 (i0 - 1) (by omega) (by omega))
    · exact hs.2.2.2.2.1 (by omega) (h4 (j0 - 1) (by omega) (by omega))
  have hj1 : j1 = i1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hs.2.2.2.2.2 (by omega) (h4 (j1 + 1) (by omega) (by omega))
    · exact h6 (by omega) (hs.2.2.2.1 (i1 + 1) (by omega) (by omega))
  simp [hj0, hj1]

private lemma range_map_getElem!_eq_take (L : List ℕ) (m : ℕ) (hm : m ≤ L.length) :
    (List.range m).map (fun i => L[i]!) = L.take m := by
  apply List.ext_getElem
  · simp [hm]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    have hi : i < L.length := by simp at hi1; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp

private lemma range_map_getElem!_eq_drop (L : List ℕ) (m : ℕ) (hm : m ≤ L.length) :
    (List.range (L.length - m)).map (fun i => L[i + m]!) = L.drop m := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
    have hi : i + m < L.length := by simp at hi1; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp [add_comm]

private lemma action_eq_append {k : ℕ} {L : List ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ L.length) :
    let i0 := (checkList k L).1
    let i1 := (checkList k L).2
    action k L =
      List.replicate (i1 - i0 + 1) L[k - 1]! ++ L.take i0 ++ L.drop (i1 + 1) := by
  have hs := checkList_spec hk1 hk2
  rcases hcl : checkList k L with ⟨i0, i1⟩
  rw [hcl] at hs
  dsimp only at hs ⊢
  unfold action
  rw [hcl]
  dsimp only
  rw [List.map_const', List.length_range,
      range_map_getElem!_eq_take L i0 (by omega),
      show L.length - i1 - 1 = L.length - (i1 + 1) by omega]
  simp_rw [add_assoc]
  rw [range_map_getElem!_eq_drop L (i1 + 1) (by omega)]

private lemma list_decomp_chain {k : ℕ} {L : List ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ L.length) :
    let i0 := (checkList k L).1
    let i1 := (checkList k L).2
    L = L.take i0 ++ List.replicate (i1 - i0 + 1) L[k - 1]! ++ L.drop (i1 + 1) := by
  have hs := checkList_spec hk1 hk2
  rcases hcl : checkList k L with ⟨i0, i1⟩
  rw [hcl] at hs
  dsimp only at hs ⊢
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have h1 : (L.take i0).length = i0 := by simp; omega
    have h2 : (List.replicate (i1 - i0 + 1) L[k - 1]!).length = i1 - i0 + 1 := by simp
    by_cases hlt1 : i < i0
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      simp
    · by_cases hlt2 : i ≤ i1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_replicate]
        have := hs.2.2.2.1 i (by omega) hlt2
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi1] at this
        simpa using this
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_drop]
        congr 1
        simp; omega

private lemma action_perm {k : ℕ} {L : List ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ L.length) :
    (action k L).Perm L := by
  have ha := action_eq_append hk1 hk2
  have hd := list_decomp_chain hk1 hk2
  rcases hcl : checkList k L with ⟨i0, i1⟩
  rw [hcl] at ha hd
  dsimp only at ha hd
  rw [ha]
  conv_rhs => rw [hd]
  exact (List.perm_append_comm.append_right _)

private lemma mem_initial_iff {n : ℕ} {L : List ℕ} :
    L ∈ initial n ↔ L.Perm (List.replicate n 0 ++ List.replicate n 1) := by
  simp [initial, List.mem_permutations]

private lemma initial_props {n : ℕ} {L : List ℕ} (hL : L ∈ initial n) :
    L.length = 2 * n ∧ L.count 0 = n ∧ L.count 1 = n ∧ ∀ x ∈ L, x = 0 ∨ x = 1 := by
  rw [mem_initial_iff] at hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL.length_eq]; simp; omega
  · rw [hL.count_eq]; simp [List.count_replicate]
  · rw [hL.count_eq]; simp [List.count_replicate]
  · intro x hx
    have := hL.subset hx
    simp only [List.mem_append, List.mem_replicate] at this
    rcases this with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

private lemma action_mem_initial {n k : ℕ} {L : List ℕ}
    (hL : L ∈ initial n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n) :
    action k L ∈ initial n := by
  have hlen := (initial_props hL).1
  rw [mem_initial_iff] at hL ⊢
  exact (action_perm hk1 (by omega)).trans hL

-- 2. Counterexample for 1 ≤ k < n

private lemma bad_of_lt_n {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k < n) :
    ¬ ∀ I ∈ initial n, ∃ m : ℕ, checkLeft n (pown k m I) = true := by
  intro hall
  let I : List ℕ := List.replicate (n - 1) 0 ++ List.replicate n 1 ++ [0]
  have hI_mem : I ∈ initial n := by
    rw [mem_initial_iff]
    have h1 : List.replicate (n - 1) 0 ++ [0] = List.replicate n 0 := by
      rw [show [0] = List.replicate 1 0 from rfl, ← List.replicate_add]
      congr 1; omega
    have hperm : I.Perm (List.replicate n 0 ++ List.replicate n 1) := by
      have h2 : (List.replicate (n - 1) 0 ++ (List.replicate n 1 ++ [0])).Perm
          (List.replicate (n - 1) 0 ++ ([0] ++ List.replicate n 1)) :=
        List.Perm.append_left _ List.perm_append_comm
      rw [← List.append_assoc, ← List.append_assoc, h1] at h2
      exact h2
    exact hperm
  have hlen : I.length = 2 * n := (initial_props hI_mem).1
  have hget : ∀ i < 2 * n, I[i]! = if i < n - 1 then 0 else if i < 2 * n - 1 then 1 else 0 := by
    intro i hi
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some, I]
    by_cases h1 : i < n - 1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp [h1]
    · by_cases h2 : i < 2 * n - 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [h1, h2]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [h1, h2]
  have hcl : checkList k I = (0, n - 2) := by
    apply checkList_eq_iff hk1 (by omega) (by omega) (by omega) (by omega)
    · intro i _ hi1
      rw [hget i (by omega), hget (k - 1) (by omega)]
      simp [show i < n - 1 by omega, show k - 1 < n - 1 by omega]
    · intro h; omega
    · intro _
      rw [hget (n - 2 + 1) (by omega), hget (k - 1) (by omega)]
      have : ¬ (n - 2 + 1 < n - 1) := by omega
      have : n - 2 + 1 < 2 * n - 1 := by omega
      have : k - 1 < n - 1 := by omega
      simp_all
  have hfix : action k I = I := by
    have ha := action_eq_append (L := I) hk1 (by omega)
    have hd := list_decomp_chain (L := I) hk1 (by omega)
    rw [hcl] at ha hd
    dsimp only at ha hd
    rw [ha]
    conv_rhs => rw [hd]
    simp
  have hiter : ∀ m, pown k m I = I := by
    intro m
    rw [pown_eq_iterate]
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
  rcases hall I hI_mem with ⟨m, hm⟩
  rw [hiter m, checkLeft_eq_true_iff] at hm
  have h0 := hm (n - 1) (by omega)
  rw [hget (n - 1) (by omega), hget 0 (by omega)] at h0
  have : ¬ (n - 1 < n - 1) := by omega
  have : n - 1 < 2 * n - 1 := by omega
  have : 0 < n - 1 := by omega
  simp_all

-- 3. Counterexample (4-cycle) for 2 * k > 3 * n + 1

private lemma action_tail_block {k : ℕ} {U : List ℕ} {v m : ℕ}
    (hU : 0 < U.length) (hm : 0 < m)
    (hlast : U[U.length - 1]! ≠ v)
    (hk1 : U.length < k) (hk2 : k ≤ U.length + m) :
    action k (U ++ List.replicate m v) = List.replicate m v ++ U := by
  let L := U ++ List.replicate m v
  have hlen : L.length = U.length + m := by simp [L]
  have hget : ∀ i < U.length + m, L[i]! = if i < U.length then U[i]! else v := by
    intro i hi
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some, L]
    by_cases h : i < U.length
    · rw [List.getElem_append_left h]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
      simp [h]
    · rw [List.getElem_append_right (by omega)]
      simp [h]
  have hcl : checkList k L = (U.length, U.length + m - 1) := by
    apply checkList_eq_iff (L := L) (by omega) (by rw [hlen]; omega) (by omega) (by omega) (by rw [hlen]; omega)
    · intro i hi0 hi1
      rw [hget i (by omega), hget (k - 1) (by omega)]
      simp [show ¬ i < U.length by omega, show ¬ k - 1 < U.length by omega]
    · intro _
      rw [hget (U.length - 1) (by omega), hget (k - 1) (by omega)]
      simp only [show U.length - 1 < U.length by omega, ↓reduceIte,
        show ¬ k - 1 < U.length by omega]
      exact hlast
    · intro h; rw [hlen] at h; omega
  have hk1' : 1 ≤ k := by omega
  have hk2' : k ≤ L.length := by rw [hlen]; omega
  have ha := action_eq_append (k := k) (L := L) hk1' hk2'
  rw [hcl] at ha
  dsimp only at ha
  rw [ha]
  have hval : L[k - 1]! = v := by
    rw [hget (k - 1) (by omega)]
    simp [show ¬ k - 1 < U.length by omega]
  rw [hval]
  have h1 : U.length + m - 1 - U.length + 1 = m := by omega
  have h2 : L.take U.length = U := by simp [L]
  have h3 : L.drop (U.length + m - 1 + 1) = [] := by
    apply List.drop_eq_nil_of_le
    simp [L]; omega
  rw [h1, h2, h3, List.append_nil]

private lemma bad_of_gt_three_halves {n k : ℕ} (hn : 0 < n) (hk2 : k ≤ 2 * n)
    (hgt : 3 * n + 1 < 2 * k) :
    ¬ ∀ I ∈ initial n, ∃ m : ℕ, checkLeft n (pown k m I) = true := by
  intro hall
  let c := 2 * n - k + 1
  let b := n - c
  have hc1 : 1 ≤ c := by omega
  have hcb : c ≤ b := by omega
  have hbc : b + c = n := by omega
  let S0 := List.replicate b 0 ++ List.replicate b 1 ++ List.replicate c 0 ++ List.replicate c 1
  let S1 := List.replicate c 1 ++ List.replicate b 0 ++ List.replicate b 1 ++ List.replicate c 0
  let S2 := List.replicate c 0 ++ List.replicate c 1 ++ List.replicate b 0 ++ List.replicate b 1
  let S3 := List.replicate b 1 ++ List.replicate c 0 ++ List.replicate c 1 ++ List.replicate b 0
  have hS0_mem : S0 ∈ initial n := by
    rw [mem_initial_iff]
    have h0 : List.replicate b 0 ++ List.replicate c 0 = List.replicate n 0 := by
      rw [← List.replicate_add, hbc]
    have h1 : List.replicate b 1 ++ List.replicate c 1 = List.replicate n 1 := by
      rw [← List.replicate_add, hbc]
    have hp : ((List.replicate b 0 ++ List.replicate b 1 ++ List.replicate c 0) ++ List.replicate c 1).Perm
        ((List.replicate b 0 ++ List.replicate c 0) ++ (List.replicate b 1 ++ List.replicate c 1)) := by
      have h2 := (List.Perm.append_left (List.replicate b 0)
        (List.perm_append_comm (l₁ := List.replicate b 1) (l₂ := List.replicate c 0))).append_right
        (List.replicate c 1)
      have hl : (List.replicate b 0 ++ List.replicate b 1 ++ List.replicate c 0) ++ List.replicate c 1 =
          List.replicate b 0 ++ (List.replicate b 1 ++ List.replicate c 0) ++ List.replicate c 1 := by
        simp only [List.append_assoc]
      have hr : (List.replicate b 0 ++ List.replicate c 0) ++ (List.replicate b 1 ++ List.replicate c 1) =
          List.replicate b 0 ++ (List.replicate c 0 ++ List.replicate b 1) ++ List.replicate c 1 := by
        simp only [List.append_assoc]
      rw [hl, hr]
      exact h2
    rwa [h0, h1] at hp
  have hget_last : ∀ (X : List ℕ) (m v : ℕ), 0 < m →
      (X ++ List.replicate m v)[(X ++ List.replicate m v).length - 1]! = v := by
    intro X m v hm
    have hlt : (X ++ List.replicate m v).length - 1 < (X ++ List.replicate m v).length := by simp; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp only [Option.getD_some]
    rw [List.getElem_append_right (by simp; omega)]
    simp
  have hstep0 : action k S0 = S1 := by
    have := action_tail_block (k := k)
      (U := List.replicate b 0 ++ List.replicate b 1 ++ List.replicate c 0)
      (v := 1) (m := c) (by simp; omega) (by omega)
      (by rw [hget_last _ _ _ (by omega)]; decide)
      (by simp; omega) (by simp; omega)
    simpa [S0, S1, List.append_assoc] using this
  have hstep1 : action k S1 = S2 := by
    have := action_tail_block (k := k)
      (U := List.replicate c 1 ++ List.replicate b 0 ++ List.replicate b 1)
      (v := 0) (m := c) (by simp; omega) (by omega)
      (by rw [hget_last _ _ _ (by omega)]; decide)
      (by simp; omega) (by simp; omega)
    simpa [S1, S2, List.append_assoc] using this
  have hstep2 : action k S2 = S3 := by
    have := action_tail_block (k := k)
      (U := List.replicate c 0 ++ List.replicate c 1 ++ List.replicate b 0)
      (v := 1) (m := b) (by simp; omega) (by omega)
      (by rw [hget_last _ _ _ (by omega)]; decide)
      (by simp; omega) (by simp; omega)
    simpa [S2, S3, List.append_assoc] using this
  have hstep3 : action k S3 = S0 := by
    have := action_tail_block (k := k)
      (U := List.replicate b 1 ++ List.replicate c 0 ++ List.replicate c 1)
      (v := 0) (m := b) (by simp; omega) (by omega)
      (by rw [hget_last _ _ _ (by omega)]; decide)
      (by simp; omega) (by simp; omega)
    simpa [S3, S0, List.append_assoc] using this
  have hcycle : ∀ m, pown k m S0 = S0 ∨ pown k m S0 = S1 ∨ pown k m S0 = S2 ∨ pown k m S0 = S3 := by
    intro m
    rw [pown_eq_iterate]
    induction m with
    | zero => left; rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h | h
      · right; left; rw [h, hstep0]
      · right; right; left; rw [h, hstep1]
      · right; right; right; rw [h, hstep2]
      · left; rw [h, hstep3]
  have hnot_left : ∀ (p q u v : ℕ) (R : List ℕ), 0 < p → 0 < q → p < n → u ≠ v →
      checkLeft n (List.replicate p u ++ List.replicate q v ++ R) ≠ true := by
    intro p q u v R hp hq hpn huv hchk
    rw [checkLeft_eq_true_iff] at hchk
    have hp_eq := hchk p hpn
    have h0_lt : 0 < (List.replicate p u ++ List.replicate q v ++ R).length := by simp; omega
    have hp_lt : p < (List.replicate p u ++ List.replicate q v ++ R).length := by simp; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt,
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h0_lt] at hp_eq
    simp only [Option.getD_some] at hp_eq
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)] at hp_eq
    simp only [List.getElem_replicate] at hp_eq
    exact huv hp_eq.symm
  rcases hall S0 hS0_mem with ⟨m, hm⟩
  rcases hcycle m with h | h | h | h <;> rw [h] at hm
  · exact hnot_left b b 0 1 (List.replicate c 0 ++ List.replicate c 1) (by omega) (by omega) (by omega) (by decide)
      (by simpa [S0, List.append_assoc] using hm)
  · exact hnot_left c b 1 0 (List.replicate b 1 ++ List.replicate c 0) (by omega) (by omega) (by omega) (by decide)
      (by simpa [S1, List.append_assoc] using hm)
  · exact hnot_left c c 0 1 (List.replicate b 0 ++ List.replicate b 1) (by omega) (by omega) (by omega) (by decide)
      (by simpa [S2, List.append_assoc] using hm)
  · exact hnot_left b c 1 0 (List.replicate c 1 ++ List.replicate b 0) (by omega) (by omega) (by omega) (by decide)
      (by simpa [S3, List.append_assoc] using hm)

-- 4. Sufficiency for n ≤ k ∧ 2 * k ≤ 3 * n + 1 via transition-count monovariant

private def numTrans : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => (if a ≠ b then 1 else 0) + numTrans (b :: xs)

private lemma numTrans_replicate (m c : ℕ) : numTrans (List.replicate m c) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | m
    · rfl
    · simp only [List.replicate_succ, numTrans, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact ih

private lemma numTrans_append {X Y : List ℕ} (hX : X ≠ []) (hY : Y ≠ []) :
    numTrans (X ++ Y) = numTrans X + numTrans Y + (if X.getLast hX ≠ Y.head hY then 1 else 0) := by
  induction X with
  | nil => exact absurd rfl hX
  | cons a xs ih =>
    rcases xs with _ | ⟨b, xs'⟩
    · rcases Y with _ | ⟨y, ys⟩
      · exact absurd rfl hY
      · simp [numTrans]; omega
    · have hne : b :: xs' ≠ [] := List.cons_ne_nil _ _
      simp only [List.cons_append, numTrans, List.getLast_cons hne]
      rw [← List.cons_append, ih hne]
      omega

private lemma numTrans_parity_binary :
    ∀ (X : List ℕ) (hX : X ≠ []), (∀ x ∈ X, x = 0 ∨ x = 1) →
      (numTrans X % 2 = 0 ↔ X.head hX = X.getLast hX)
  | [], hX, _ => absurd rfl hX
  | [a], _, _ => by simp [numTrans]
  | a :: b :: xs, _, hbin => by
    have hne : b :: xs ≠ [] := List.cons_ne_nil _ _
    have ih := numTrans_parity_binary (b :: xs) hne (fun x hx => hbin x (List.mem_cons_of_mem _ hx))
    have ha := hbin a (List.mem_cons_self ..)
    have hb := hbin b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hl := hbin ((b :: xs).getLast hne) (List.mem_cons_of_mem _ (List.getLast_mem hne))
    simp only [numTrans, List.head_cons, List.getLast_cons hne]
    simp only [List.head_cons] at ih
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hl with hlast | hlast <;>
      rw [hlast] at ih ⊢ <;> simp at ih ⊢ <;> omega

private lemma all_eq_of_numTrans_zero :
    ∀ (X : List ℕ) (hX : X ≠ []), numTrans X = 0 → ∀ x ∈ X, x = X.head hX
  | [], hX, _, _, _ => absurd rfl hX
  | [a], _, _, x, hx => by simp at hx; subst hx; rfl
  | a :: b :: xs, _, h0, x, hx => by
    simp only [numTrans] at h0
    have hab : a = b := by by_contra h; simp [h] at h0
    have ht : numTrans (b :: xs) = 0 := by omega
    subst hab
    rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · exact all_eq_of_numTrans_zero (a :: xs) (List.cons_ne_nil _ _) ht x hx'

private lemma numTrans_pos_of_initial {n : ℕ} (hn : 0 < n) {L : List ℕ} (hL : L ∈ initial n) :
    0 < numTrans L := by
  have hp := initial_props hL
  have hne : L ≠ [] := by intro h; rw [h] at hp; simp at hp; omega
  by_contra h0
  have htz : numTrans L = 0 := by omega
  have hall := all_eq_of_numTrans_zero L hne htz
  have h0in : 0 ∈ L := List.count_pos_iff.mp (by omega)
  have h1in : 1 ∈ L := List.count_pos_iff.mp (by omega)
  have e0 := hall 0 h0in
  have e1 := hall 1 h1in
  omega

private lemma checkLeft_of_numTrans_eq_one {n : ℕ} {L : List ℕ}
    (hL : L ∈ initial n) (ht : numTrans L = 1) : checkLeft n L = true := by
  have hp := initial_props hL
  have haux : ∀ (X : List ℕ), numTrans X = 1 →
      ∃ (p q u v : ℕ), 0 < p ∧ 0 < q ∧ u ≠ v ∧
        X = List.replicate p u ++ List.replicate q v := by
    intro X
    induction X with
    | nil => simp [numTrans]
    | cons a xs ih =>
      rcases xs with _ | ⟨b, xs'⟩
      · simp [numTrans]
      · intro h1
        simp only [numTrans] at h1
        by_cases hab : a = b
        · subst hab
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at h1
          rcases ih h1 with ⟨p, q, u, v, hp', hq', huv, heq⟩
          have hua : a = u := by
            have := congr_arg List.head? heq
            rcases p with _ | p
            · omega
            · rw [List.replicate_succ, List.cons_append] at this
              simpa using this
          subst hua
          refine ⟨p + 1, q, a, v, by omega, hq', huv, ?_⟩
          rw [List.replicate_succ, List.cons_append, ← heq]
        · simp only [hab, ne_eq, not_false_eq_true, ↓reduceIte] at h1
          have ht0 : numTrans (b :: xs') = 0 := by omega
          have hall := all_eq_of_numTrans_zero (b :: xs') (List.cons_ne_nil _ _) ht0
          have hrep : b :: xs' = List.replicate (b :: xs').length b := by
            apply List.eq_replicate_iff.mpr
            exact ⟨rfl, fun x hx => hall x hx⟩
          refine ⟨1, (b :: xs').length, a, b, by omega, by simp, hab, ?_⟩
          rw [List.replicate_one, List.singleton_append, ← hrep]
  rcases haux L ht with ⟨p, q, u, v, hp', hq', huv, heq⟩
  have hcnt : L.count u = p := by
    rw [heq, List.count_append, List.count_replicate_self, List.count_replicate]
    simp [Ne.symm huv]
  have hu_mem : u ∈ L := by rw [heq]; simp; left; omega
  have hp_eq_n : p = n := by
    rcases hp.2.2.2 u hu_mem with rfl | rfl <;> omega
  rw [checkLeft_eq_true_iff]
  intro i hi
  have hi_lt : i < L.length := by omega
  have h0_lt : 0 < L.length := by omega
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h0_lt]
  simp only [Option.getD_some]
  subst heq
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
  simp

private lemma numTrans_step_analysis {n k : ℕ} {L : List ℕ}
    (hL : L ∈ initial n) (hkn : n ≤ k) (hk2 : k ≤ 2 * n)
    (hnot : checkLeft n L ≠ true) :
    numTrans (action k L) < numTrans L ∨
    (∃ (A B : List ℕ) (hA : A ≠ []) (hB : B ≠ []),
      L = A ++ B ∧
      action k L = B ++ A ∧
      2 * n - k + 1 ≤ B.length ∧
      numTrans B = 0 ∧
      numTrans L = numTrans A + 1 ∧
      numTrans (action k L) = numTrans L ∧
      A.head hA ≠ B.head hB ∧
      A.getLast hA ≠ B.head hB ∧
      B.getLast hB = B.head hB) := by
  have hp := initial_props hL
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hnot (by rw [checkLeft_eq_true_iff]; intro i hi; omega)
  have hk1 : 1 ≤ k := by omega
  have hspec := checkList_spec hk1 (by omega : k ≤ L.length)
  have ha := action_eq_append hk1 (by omega : k ≤ L.length)
  have hd := list_decomp_chain hk1 (by omega : k ≤ L.length)
  rcases hcl : checkList k L with ⟨i0, i1⟩
  rw [hcl] at hspec ha hd
  dsimp only at hspec ha hd
  have hi0_pos : 0 < i0 := by
    by_contra h0
    have hi0z : i0 = 0 := by omega
    apply hnot
    rw [checkLeft_eq_true_iff]
    intro i hi
    have h1 := hspec.2.2.2.1 i (by omega) (by omega)
    have h2 := hspec.2.2.2.1 0 (by omega) (by omega)
    rw [h1, h2]
  set A := L.take i0
  set B := List.replicate (i1 - i0 + 1) L[k - 1]!
  set C := L.drop (i1 + 1)
  have hA_ne : A ≠ [] := by
    intro h
    have h1 : A.length = 0 := by rw [h]; rfl
    have h2 : A.length = min i0 L.length := List.length_take
    have hLlen : L.length = 2 * n := hp.1
    omega
  have hB_ne : B ≠ [] := by
    intro h; have := congr_arg List.length h; simp [B] at this
  have hB_trans : numTrans B = 0 := numTrans_replicate _ _
  have hB_head : B.head hB_ne = L[k - 1]! := by
    rw [List.head_eq_getElem]
    simp [B]
  have hB_last : B.getLast hB_ne = L[k - 1]! := by
    have := all_eq_of_numTrans_zero B hB_ne hB_trans (B.getLast hB_ne) (List.getLast_mem hB_ne)
    rw [this, hB_head]
  have hA_last : A.getLast hA_ne ≠ L[k - 1]! := by
    have hne := hspec.2.2.2.2.1 hi0_pos
    have hLlen : L.length = 2 * n := hp.1
    have hlenA : A.length = i0 := by
      have : A.length = min i0 L.length := List.length_take
      omega
    have hi0_lt : i0 - 1 < L.length := by omega
    have hgl : A.getLast hA_ne = L[i0 - 1]! := by
      rw [List.getLast_eq_getElem, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem hi0_lt]
      simp only [Option.getD_some]
      have htk : A[A.length - 1]'(by omega) = L[A.length - 1]'(by omega) := List.getElem_take
      rw [htk]
      congr 1
      omega
    rwa [hgl]
  by_cases hC_empty : C = []
  · -- C is empty: L = A ++ B, action k L = B ++ A
    have hL_eq : L = A ++ B := by rw [hd, hC_empty, List.append_nil]
    have hact_eq : action k L = B ++ A := by rw [ha, hC_empty, List.append_nil]
    have htransL : numTrans L = numTrans A + 1 := by
      rw [hL_eq, numTrans_append hA_ne hB_ne, hB_trans, hB_head, if_pos hA_last]
    by_cases hAh : A.head hA_ne = L[k - 1]!
    · left
      rw [hact_eq, numTrans_append hB_ne hA_ne, hB_trans, hB_last, if_neg (by rw [hAh]; simp)]
      omega
    · right
      have hi1_eq : i1 = 2 * n - 1 := by
        have hlenC : C.length = 0 := by rw [hC_empty]; rfl
        simp only [C, List.length_drop, hp.1] at hlenC
        omega
      have htransAct : numTrans (action k L) = numTrans L := by
        rw [hact_eq, numTrans_append hB_ne hA_ne, hB_trans, hB_last, if_pos (Ne.symm hAh)]
        omega
      refine ⟨A, B, hA_ne, hB_ne, hL_eq, hact_eq, ?_, hB_trans, htransL, htransAct,
        by rwa [hB_head], by rwa [hB_head], by rw [hB_last, hB_head]⟩
      simp only [B, List.length_replicate]
      omega
  · -- C is non-empty: A.getLast and C.head are both ≠ L[k-1]!, so they are equal!
    left
    have hi1_lt : i1 + 1 < L.length := by
      by_contra h
      apply hC_empty
      exact List.drop_eq_nil_of_le (by omega)
    have hC_head : C.head hC_empty ≠ L[k - 1]! := by
      have hne := hspec.2.2.2.2.2 hi1_lt
      have hhd : C.head hC_empty = L[i1 + 1]! := by
        rw [List.head_eq_getElem, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem hi1_lt]
        simp only [Option.getD_some, C, List.getElem_drop, add_zero]
      rwa [hhd]
    have hA_last_bin : A.getLast hA_ne = 0 ∨ A.getLast hA_ne = 1 := by
      apply hp.2.2.2
      have hmem : A.getLast hA_ne ∈ A := List.getLast_mem hA_ne
      rw [hd]
      exact List.mem_append_left _ (List.mem_append_left _ hmem)
    have hC_head_bin : C.head hC_empty = 0 ∨ C.head hC_empty = 1 := by
      apply hp.2.2.2
      have hmem : C.head hC_empty ∈ C := List.head_mem hC_empty
      rw [hd]
      exact List.mem_append_right _ hmem
    have hc_bin : L[k - 1]! = 0 ∨ L[k - 1]! = 1 := by
      apply hp.2.2.2
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem (by omega)
    have hAC_eq : A.getLast hA_ne = C.head hC_empty := by
      rcases hc_bin with hc | hc <;> rcases hA_last_bin with ha' | ha' <;>
        rcases hC_head_bin with hc' | hc' <;> omega
    have hAB_ne : A ++ B ≠ [] := List.append_ne_nil_of_left_ne_nil hA_ne B
    have hAB_last : (A ++ B).getLast hAB_ne = B.getLast hB_ne := List.getLast_append_of_ne_nil hAB_ne hB_ne
    have htransL : numTrans L = numTrans A + numTrans C + 2 := by
      rw [hd, numTrans_append hAB_ne hC_empty, numTrans_append hA_ne hB_ne, hB_trans,
          hAB_last, hB_head, hB_last, if_pos hA_last, if_pos (Ne.symm hC_head)]
      omega
    have hAC_ne : A ++ C ≠ [] := List.append_ne_nil_of_left_ne_nil hA_ne C
    have htransAct : numTrans (action k L) ≤ numTrans A + numTrans C + 1 := by
      rw [ha, List.append_assoc, numTrans_append hB_ne hAC_ne, numTrans_append hA_ne hC_empty,
          hB_trans, if_neg (by rw [hAC_eq]; simp)]
      split_ifs <;> omega
    omega

private lemma suffix_le_of_boundary {U V A B : List ℕ}
    (hU : U ≠ []) (hV : V ≠ []) (hB : B ≠ [])
    (heq : U ++ V = A ++ B) (hB0 : numTrans B = 0)
    (hbd : U.getLast hU ≠ V.head hV) :
    B.length ≤ V.length := by
  by_contra hgt
  push_neg at hgt
  have hlen : U.length + V.length = A.length + B.length := by
    have := congr_arg List.length heq; simpa using this
  have hU_pos : 0 < U.length := List.length_pos_iff.mpr hU
  have hV_pos : 0 < V.length := List.length_pos_iff.mpr hV
  have hi1 : A.length ≤ U.length - 1 := by omega
  have hi2 : U.length < (A ++ B).length := by simp; omega
  have hget1 : (U ++ V)[U.length - 1]'(by simp; omega) = U.getLast hU := by
    rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
  have hget2 : (U ++ V)[U.length]'(by simp; omega) = V.head hV := by
    rw [List.getElem_append_right le_rfl, List.head_eq_getElem]
    congr 1
    exact Nat.sub_self U.length
  have hB1 : (A ++ B)[U.length - 1]'(by rw [← heq]; simp; omega) = B.head hB := by
    rw [List.getElem_append_right hi1]
    exact all_eq_of_numTrans_zero B hB hB0 _ (List.getElem_mem _)
  have hB2 : (A ++ B)[U.length]'(by rw [← heq]; simp; omega) = B.head hB := by
    rw [List.getElem_append_right (by omega)]
    exact all_eq_of_numTrans_zero B hB hB0 _ (List.getElem_mem _)
  have he1 : (U ++ V)[U.length - 1]'(by simp; omega) =
      (A ++ B)[U.length - 1]'(by rw [← heq]; simp; omega) := by congr 1
  have he2 : (U ++ V)[U.length]'(by simp; omega) =
      (A ++ B)[U.length]'(by rw [← heq]; simp; omega) := by congr 1
  rw [hget1, hB1] at he1
  rw [hget2, hB2] at he2
  exact hbd (he1.trans he2.symm)

private lemma numTrans_drop_le : ∀ (X : List ℕ) (m : ℕ), numTrans (X.drop m) ≤ numTrans X
  | [], _ => by simp [numTrans]
  | [_], m => by rcases m with _ | m <;> simp [numTrans]
  | a :: b :: xs, 0 => le_rfl
  | a :: b :: xs, m + 1 => by
    simp only [List.drop_succ_cons, numTrans]
    have := numTrans_drop_le (b :: xs) m
    omega

private lemma suffix_lt_of_numTrans_pos {U V A B : List ℕ}
    (heq : U ++ V = A ++ B) (hB0 : numTrans B = 0) (hV_pos : 0 < numTrans V) :
    B.length < V.length := by
  by_contra hle
  push_neg at hle
  have hlen : U.length + V.length = A.length + B.length := by
    have := congr_arg List.length heq; simpa using this
  have hV_eq : V = B.drop (U.length - A.length) := by
    have h1 : (U ++ V).drop U.length = (A ++ B).drop U.length := congr_arg (List.drop U.length) heq
    rw [List.drop_left, List.drop_append] at h1
    have h2 : A.drop U.length = [] := List.drop_eq_nil_of_le (by omega)
    rw [h2, List.nil_append] at h1
    exact h1
  have := numTrans_drop_le B (U.length - A.length)
  rw [← hV_eq, hB0] at this
  omega

private lemma split_of_suffix_lt {U V A B : List ℕ}
    (heq : U ++ V = A ++ B) (hlt : B.length < V.length) :
    ∃ A' : List ℕ, A' ≠ [] ∧ V = A' ++ B ∧ A = U ++ A' := by
  have hlen : U.length + V.length = A.length + B.length := by
    have := congr_arg List.length heq; simpa using this
  refine ⟨V.take (V.length - B.length), ?_, ?_, ?_⟩
  · intro h
    have := congr_arg List.length h
    simp at this
    omega
  · have hdrop : V.drop (V.length - B.length) = B := by
      have h1 : (U ++ V).drop A.length = (A ++ B).drop A.length := congr_arg (List.drop A.length) heq
      rw [List.drop_left, List.drop_append] at h1
      have h2 : U.drop A.length = [] := List.drop_eq_nil_of_le (by omega)
      rw [h2, List.nil_append, show A.length - U.length = V.length - B.length by omega] at h1
      exact h1
    conv_lhs => rw [← List.take_append_drop (V.length - B.length) V]
    rw [hdrop]
  · have h1 : (U ++ V).take A.length = (A ++ B).take A.length := congr_arg (List.take A.length) heq
    rw [List.take_left, List.take_append] at h1
    have h2 : U.take A.length = U := List.take_of_length_le (by omega)
    rw [h2, show A.length - U.length = V.length - B.length by omega] at h1
    exact h1.symm

private lemma good_reaches_checkLeft {n k : ℕ} (hn : 0 < n) (hkn : n ≤ k)
    (hk2 : 2 * k ≤ 3 * n + 1) :
    ∀ I ∈ initial n, ∃ m : ℕ, checkLeft n (pown k m I) = true := by
  have hk_le : k ≤ 2 * n := by omega
  intro I hI
  induction ht : numTrans I using Nat.strong_induction_on generalizing I with
  | _ t ih =>
    by_cases h0 : checkLeft n I = true
    · exact ⟨0, by rwa [pown_eq_iterate]⟩
    · have ht_pos : 0 < t := ht ▸ numTrans_pos_of_initial hn hI
      by_cases ht1 : t = 1
      · exact absurd (checkLeft_of_numTrans_eq_one hI (ht.trans ht1)) h0
      · -- Check step 0
        rcases numTrans_step_analysis hI hkn hk_le h0 with hdec0 |
          ⟨A0, B0, hA0_ne, hB0_ne, hL0, hact0, hB0_len, hB0_tr, htr0, htr0_eq, hA0_hd, hA0_last, hB0_gl⟩
        · have h1_mem := action_mem_initial hI (by omega) hk_le
          rcases ih (numTrans (action k I)) (by omega) (action k I) h1_mem rfl with ⟨m, hm⟩
          refine ⟨m + 1, ?_⟩
          rw [pown_eq_iterate, Function.iterate_succ_apply]
          rwa [← pown_eq_iterate]
        · -- Step 0 stayed at same numTrans: L0 = A0 ++ B0, L1 = B0 ++ A0
          have hA0_bin : ∀ x ∈ A0, x = 0 ∨ x = 1 := fun x hx =>
            (initial_props hI).2.2.2 x (by rw [hL0]; exact List.mem_append_left _ hx)
          have hB0_bin : B0.head hB0_ne = 0 ∨ B0.head hB0_ne = 1 :=
            (initial_props hI).2.2.2 _ (by rw [hL0]; exact List.mem_append_right _ (List.head_mem hB0_ne))
          have hA0_hd_eq_last : A0.head hA0_ne = A0.getLast hA0_ne := by
            have h1 := hA0_bin _ (List.head_mem hA0_ne)
            have h2 := hA0_bin _ (List.getLast_mem hA0_ne)
            rcases hB0_bin with hb | hb <;> rcases h1 with ha1 | ha1 <;> rcases h2 with ha2 | ha2 <;> omega
          have hA0_even : numTrans A0 % 2 = 0 := (numTrans_parity_binary A0 hA0_ne hA0_bin).mpr hA0_hd_eq_last
          have hA0_tr_ge2 : 2 ≤ numTrans A0 := by omega
          set L1 := action k I
          have hL1_mem := action_mem_initial hI (by omega) hk_le
          have hL1_tr : numTrans L1 = t := by rw [htr0_eq, ht]
          by_cases h1 : checkLeft n L1 = true
          · exact ⟨1, by rw [pown_eq_iterate, Function.iterate_one]; exact h1⟩
          · -- Check step 1
            rcases numTrans_step_analysis hL1_mem hkn hk_le h1 with hdec1 |
              ⟨A1, B1, hA1_ne, hB1_ne, hL1, hact1, hB1_len, hB1_tr, _, htr1_eq, _, _, _⟩
            · have h2_mem := action_mem_initial hL1_mem (by omega) hk_le
              rcases ih (numTrans (action k L1)) (by rw [← hL1_tr]; exact hdec1) (action k L1) h2_mem rfl with ⟨m, hm⟩
              refine ⟨m + 2, ?_⟩
              rw [pown_eq_iterate, show m + 2 = (m + 1) + 1 by omega,
                  Function.iterate_succ_apply, Function.iterate_succ_apply]
              rwa [← pown_eq_iterate]
            · -- Split A0 = A1' ++ B1
              have hB1_lt : B1.length < A0.length :=
                suffix_lt_of_numTrans_pos (hact0.symm.trans hL1) hB1_tr (by omega)
              rcases split_of_suffix_lt (hact0.symm.trans hL1) hB1_lt with
                ⟨A1', hA1'_ne, hA0_eq, hA1_eq⟩
              have hA1'_tr : 1 ≤ numTrans A1' := by
                have := numTrans_append hA1'_ne hB1_ne
                rw [← hA0_eq, hB1_tr] at this
                split_ifs at this <;> omega
              set L2 := action k L1
              have hL2_mem := action_mem_initial hL1_mem (by omega) hk_le
              have hL2_tr : numTrans L2 = t := by rw [htr1_eq, hL1_tr]
              by_cases h2 : checkLeft n L2 = true
              · exact ⟨2, by rw [pown_eq_iterate, show (2 : ℕ) = 1 + 1 from rfl,
                  Function.iterate_succ_apply, Function.iterate_one]; exact h2⟩
              · -- Check step 2
                rcases numTrans_step_analysis hL2_mem hkn hk_le h2 with hdec2 |
                  ⟨A2, B2, hA2_ne, hB2_ne, hL2, hact2, hB2_len, hB2_tr, _, htr2_eq, _, _, _⟩
                · have h3_mem := action_mem_initial hL2_mem (by omega) hk_le
                  rcases ih (numTrans (action k L2)) (by rw [← hL2_tr]; exact hdec2) (action k L2) h3_mem rfl with ⟨m, hm⟩
                  refine ⟨m + 3, ?_⟩
                  rw [pown_eq_iterate, show m + 3 = ((m + 1) + 1) + 1 by omega,
                      Function.iterate_succ_apply, Function.iterate_succ_apply,
                      Function.iterate_succ_apply]
                  rwa [← pown_eq_iterate]
                · -- Split A1' = A2' ++ B2
                  have hL2_eq : L2 = (B1 ++ B0) ++ A1' := by
                    rw [hact1, hA1_eq, List.append_assoc]
                  have hB2_lt : B2.length < A1'.length :=
                    suffix_lt_of_numTrans_pos (hL2_eq.symm.trans hL2) hB2_tr (by omega)
                  rcases split_of_suffix_lt (hL2_eq.symm.trans hL2) hB2_lt with
                    ⟨A2', hA2'_ne, hA1'_eq, hA2_eq⟩
                  set L3 := action k L2
                  have hL3_mem := action_mem_initial hL2_mem (by omega) hk_le
                  have hL3_tr : numTrans L3 = t := by rw [htr2_eq, hL2_tr]
                  by_cases h3 : checkLeft n L3 = true
                  · exact ⟨3, by rw [pown_eq_iterate, show (3 : ℕ) = (1 + 1) + 1 from rfl,
                      Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_one]; exact h3⟩
                  · -- Check step 3
                    rcases numTrans_step_analysis hL3_mem hkn hk_le h3 with hdec3 |
                      ⟨A3, B3, hA3_ne, hB3_ne, hL3, _, hB3_len, hB3_tr, _, _, _, _, _⟩
                    · have h4_mem := action_mem_initial hL3_mem (by omega) hk_le
                      rcases ih (numTrans (action k L3)) (by rw [← hL3_tr]; exact hdec3) (action k L3) h4_mem rfl with ⟨m, hm⟩
                      refine ⟨m + 4, ?_⟩
                      rw [pown_eq_iterate, show m + 4 = (((m + 1) + 1) + 1) + 1 by omega,
                          Function.iterate_succ_apply, Function.iterate_succ_apply,
                          Function.iterate_succ_apply, Function.iterate_succ_apply]
                      rwa [← pown_eq_iterate]
                    · -- Contradiction: |B3| ≤ |A2'|, so |B0| + |B1| + |B2| + |B3| ≤ 2 * n
                      exfalso
                      have hL3_eq : L3 = (B2 ++ B1 ++ B0) ++ A2' := by
                        rw [hact2, hA2_eq]; simp [List.append_assoc]
                      have hU_ne : B2 ++ B1 ++ B0 ≠ [] :=
                        List.append_ne_nil_of_right_ne_nil _ hB0_ne
                      have hU_last : (B2 ++ B1 ++ B0).getLast hU_ne = B0.head hB0_ne := by
                        rw [List.getLast_append_of_ne_nil hU_ne hB0_ne, hB0_gl]
                      have hA2'_head : A2'.head hA2'_ne = A0.head hA0_ne := by
                        have h1 : A0 = A2' ++ (B2 ++ B1) := by
                          rw [hA0_eq, hA1'_eq, List.append_assoc]
                        have hhd : (A2' ++ (B2 ++ B1)).head (List.append_ne_nil_of_left_ne_nil hA2'_ne _) =
                            A2'.head hA2'_ne := List.head_append_of_ne_nil hA2'_ne
                        have hhd' : A0.head hA0_ne = (A2' ++ (B2 ++ B1)).head (List.append_ne_nil_of_left_ne_nil hA2'_ne _) := by
                          congr 1
                        exact (hhd'.trans hhd).symm
                      have hB3_le : B3.length ≤ A2'.length :=
                        suffix_le_of_boundary hU_ne hA2'_ne hB3_ne (hL3_eq.symm.trans hL3) hB3_tr
                          (by rw [hU_last, hA2'_head]; exact Ne.symm hA0_hd)
                      have hsum_len : A2'.length + B2.length + B1.length + B0.length = 2 * n := by
                        have hlenI := (initial_props hI).1
                        have hlenL0 := congr_arg List.length hL0
                        have hlenA0 := congr_arg List.length hA0_eq
                        have hlenA1' := congr_arg List.length hA1'_eq
                        simp only [List.length_append] at hlenL0 hlenA0 hlenA1'
                        linarith
                      have h4 : 4 * (2 * n - k + 1) ≤ 2 * n := by linarith
                      have h5 : 4 * (2 * n - k + 1) + 4 * k = 8 * n + 4 := by
                        have : 2 * n - k + k = 2 * n := Nat.sub_add_cancel hk_le
                        linarith
                      linarith

end Helpers

 /--
 The Bank of Oslo issues two types of coin: aluminium (denoted A) and bronze (denoted B). Marianne has $n$ aluminium coins and $n$ bronze coins, arranged in a row in some arbitrary initial order. A chain is any subsequence of consecutive coins of the same type. Given a fixed positive integer $k\le 2n$, Marianne repeatedly performs the following operation: she identifies the longest chain containing the $k^{th}$ coin from the left, and moves all coins in that chain to the left end of the row. For example, if $n = 4$ and $k = 4$, the process starting from the ordering AABBBABA would be $AABBBABA \rightarrow BBBAAABA \rightarrow AAABBBBA \rightarrow BBBBAAAA \rightarrow BBBBAAAA \rightarrow \ldots$. Find all pairs $(n, k)$ with $1 \le k \le 2n$ such that for every initial ordering, at some moment during the process, the leftmost $n$ coins will all be of the same type.
 -/
 theorem imo_2022_p1 (n : ℕ) (hn : n > 0) :
    {(n', k) | n = n' ∧ k ≥ 1 ∧ k ≤ 2 * n ∧ (∀ I ∈ initial n, ∃ m : ℕ, checkLeft n' (pown k m I))} =
    imo_2022_p1_solution n := by
  ext ⟨n', k⟩
  simp only [Set.mem_setOf_eq, imo_2022_p1_solution]
  constructor
  · rintro ⟨rfl, hk1, hk2, hall⟩
    refine ⟨rfl, ?_, ?_⟩
    · by_contra hlt
      exact bad_of_lt_n hn hk1 (by omega) hall
    · by_contra hgt
      exact bad_of_gt_three_halves hn hk2 (by omega) hall
  · rintro ⟨rfl, hkn, hk3⟩
    exact ⟨rfl, by omega, by omega, good_reaches_checkLeft hn hkn hk3⟩
