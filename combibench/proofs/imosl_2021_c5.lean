import Mathlib

def leftNeighbors {n : ℕ+} (people : Fin (2*n+1) → ZMod 2) (k : ℕ+) (i : Fin (2*n+1)) : Fin k → ZMod 2 :=
  fun j ↦ people <| (finRotate (2*n+1))^[j.1 + 1] i

def rightNeighbors {n : ℕ+} (people : Fin (2*n+1) → ZMod 2) (k : ℕ+) (i : Fin (2*n+1)) : Fin k → ZMod 2 :=
  fun j ↦ people <| (finRotate (2*n+1)).symm^[j.1 + 1] i

private lemma count_ofFn_eq_card_filter {m : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin m → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter (fun j : Fin m => f j = a)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => f i.succ)]
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    by_cases h : f 0 = a
    · simp [h, add_comm]
    · simp [h]

private lemma finRotate_val (N : ℕ) (hN : 0 < N) (i : Fin N) :
    ((finRotate N) i).1 = (i.1 + 1) % N := by
  cases N with
  | zero => omega
  | succ M =>
    by_cases hi : i.1 < M
    · have h1 := finRotate_of_lt (n := M) hi
      change ((finRotate (M + 1)) ⟨i.1, i.2⟩).1 = (i.1 + 1) % (M + 1)
      rw [h1]
      simp only
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · have hi' : i = ⟨M, by omega⟩ := Fin.ext (show i.1 = M by have := i.2; omega)
      rw [hi', finRotate_last']
      simp

private lemma finRotate_iterate_val (N : ℕ) (hN : 0 < N) (m : ℕ) (i : Fin N) :
    ((finRotate N)^[m] i).1 = (i.1 + m) % N := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    exact (Nat.mod_eq_of_lt i.2).symm
  | succ m ih =>
    rw [Function.iterate_succ_apply', finRotate_val N hN, ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma equiv_symm_iterate_apply {α : Type*} (e : Equiv.Perm α) (m : ℕ) (x : α) :
    e.symm^[m] (e^[m] x) = x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.symm_apply_apply]

private lemma finRotate_symm_iterate_eq (N : ℕ) (hN : 0 < N) (d : ℕ) (a b : Fin N)
    (hab : (b.1 + d) % N = a.1) :
    (finRotate N).symm^[d] a = b := by
  have h1 : (finRotate N)^[d] b = a := by
    apply Fin.ext
    rw [finRotate_iterate_val N hN d b, hab]
  rw [← h1]
  exact equiv_symm_iterate_apply (finRotate N) d b

private lemma line_excess_bound (k L : ℕ) (G : Finset ℕ)
    (hG_sub : ∀ x ∈ G, x < L)
    (hG_cond : ∀ g ∈ G,
      (G.filter (fun h => h < g ∧ g - h ≤ k)).card +
      (G.filter (fun x => g < x ∧ x - g ≤ k)).card < k) :
    2 * G.card ≤ L + k := by
  set m := G.card
  let g : Fin m ↪o ℕ := G.orderEmbOfFin rfl
  have hg_mem : ∀ i : Fin m, g i ∈ G := fun i => G.orderEmbOfFin_mem rfl i
  have hstep : ∀ t (ht : t ≤ m), ∃ b : Fin t → ℕ,
      Function.Injective b ∧
      ∀ i : Fin t, b i ∉ G ∧ g ⟨i.1, lt_of_lt_of_le i.2 ht⟩ < b i ∧
        b i ≤ g ⟨i.1, lt_of_lt_of_le i.2 ht⟩ + k := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ t ih =>
      intro ht
      obtain ⟨b, hb_inj, hb_prop⟩ := ih (Nat.le_of_succ_le ht)
      set gt := g ⟨t, ht⟩
      set W := Finset.Icc (gt + 1) (gt + k)
      set S_used := Finset.univ.image b
      have hex : ∃ x ∈ W, x ∉ G ∧ x ∉ S_used := by
        by_contra hno
        push_neg at hno
        have hW_sub : W ⊆ (W ∩ G) ∪ (W ∩ S_used) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_inter]
          by_cases hxG : x ∈ G
          · exact Or.inl ⟨hx, hxG⟩
          · exact Or.inr ⟨hx, hno x hx hxG⟩
        have hW_card : W.card = k := by
          simp [W, Nat.card_Icc]
        have h1 : (W ∩ G).card ≤ (G.filter (fun x => gt < x ∧ x - gt ≤ k)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_inter, W, Finset.mem_Icc, Finset.mem_filter] at hx ⊢
          exact ⟨hx.2, by omega, by omega⟩
        have h2 : (W ∩ S_used).card ≤ (G.filter (fun h => h < gt ∧ gt - h ≤ k)).card := by
          have hsub1 : W ∩ S_used ⊆ (Finset.univ.filter (fun j : Fin t => b j ∈ W)).image b := by
            intro x hx
            simp only [Finset.mem_inter, S_used, Finset.mem_image, Finset.mem_univ, true_and] at hx
            obtain ⟨hxW, j, rfl⟩ := hx
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxW⟩, rfl⟩
          have hc1 : (W ∩ S_used).card ≤ (Finset.univ.filter (fun j : Fin t => b j ∈ W)).card :=
            le_trans (Finset.card_le_card hsub1) Finset.card_image_le
          let φ : Fin t → ℕ := fun j => g ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le ht)⟩
          have hφ_inj : Function.Injective φ := by
            intro j₁ j₂ hjeq
            have hfin := g.injective hjeq
            exact Fin.ext (by simpa [Fin.ext_iff] using hfin)
          have hsub2 : (Finset.univ.filter (fun j : Fin t => b j ∈ W)).image φ ⊆
              G.filter (fun h => h < gt ∧ gt - h ≤ k) := by
            intro y hy
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
            have hbjW : b j ∈ W := (Finset.mem_filter.mp hj).2
            simp only [W, Finset.mem_Icc] at hbjW
            have hbj_le : b j ≤ φ j + k := (hb_prop j).2.2
            have hφ_lt : φ j < gt := g.strictMono (by show (⟨j.1, _⟩ : Fin m) < ⟨t, ht⟩; exact j.2)
            exact Finset.mem_filter.mpr ⟨hg_mem _, hφ_lt, by omega⟩
          have hc2 : (Finset.univ.filter (fun j : Fin t => b j ∈ W)).card ≤
              (G.filter (fun h => h < gt ∧ gt - h ≤ k)).card := by
            rw [← Finset.card_image_of_injective _ hφ_inj]
            exact Finset.card_le_card hsub2
          exact le_trans hc1 hc2
        have hle : k ≤ (G.filter (fun x => gt < x ∧ x - gt ≤ k)).card +
            (G.filter (fun h => h < gt ∧ gt - h ≤ k)).card := by
          calc k = W.card := hW_card.symm
            _ ≤ ((W ∩ G) ∪ (W ∩ S_used)).card := Finset.card_le_card hW_sub
            _ ≤ (W ∩ G).card + (W ∩ S_used).card := Finset.card_union_le _ _
            _ ≤ _ := add_le_add h1 h2
        have hlt := hG_cond gt (hg_mem ⟨t, ht⟩)
        omega
      obtain ⟨x, hxW, hxG, hxS⟩ := hex
      simp only [W, Finset.mem_Icc] at hxW
      let b' : Fin (t + 1) → ℕ := fun i =>
        if hi : i.1 < t then b ⟨i.1, hi⟩ else x
      refine ⟨b', ?_, ?_⟩
      · intro i₁ i₂ heq
        by_cases h1 : i₁.1 < t <;> by_cases h2 : i₂.1 < t
        · simp only [b', h1, h2, ↓reduceDIte] at heq
          have := hb_inj heq
          exact Fin.ext (by simpa [Fin.ext_iff] using this)
        · simp only [b', h1, h2, ↓reduceDIte] at heq
          exfalso
          exact hxS (Finset.mem_image.mpr ⟨⟨i₁.1, h1⟩, Finset.mem_univ _, heq⟩)
        · simp only [b', h1, h2, ↓reduceDIte] at heq
          exfalso
          exact hxS (Finset.mem_image.mpr ⟨⟨i₂.1, h2⟩, Finset.mem_univ _, heq.symm⟩)
        · exact Fin.ext (by omega)
      · intro i
        by_cases hi : i.1 < t
        · simp only [b', hi, ↓reduceDIte]
          exact hb_prop ⟨i.1, hi⟩
        · have hit : i.1 = t := by omega
          simp only [b', hi, ↓reduceDIte]
          have hgi : g ⟨i.1, lt_of_lt_of_le i.2 ht⟩ = gt := by
            congr 1; exact Fin.ext hit
          rw [hgi]
          exact ⟨hxG, by omega, by omega⟩
  obtain ⟨b, hb_inj, hb_prop⟩ := hstep m le_rfl
  have hsub_compl : Finset.univ.image b ⊆ (Finset.range (L + k)) \ G := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    have hp := hb_prop i
    have hgi_eq : g ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩ = g i := rfl
    rw [hgi_eq] at hp
    have hgi_lt : g i < L := hG_sub (g i) (hg_mem i)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hp.1⟩
  have hcard_img : (Finset.univ.image b).card = m := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin]
  have hG_sub_range : G ⊆ Finset.range (L + k) := by
    intro x hx
    exact Finset.mem_range.mpr (by have := hG_sub x hx; omega)
  have hcard_sdiff : ((Finset.range (L + k)) \ G).card = L + k - m := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hG_sub_range, Finset.card_range]
  have hle : m ≤ L + k - m := by
    have h := Finset.card_le_card hsub_compl
    rw [hcard_img, hcard_sdiff] at h
    exact h
  have hm_le : m ≤ L + k := by
    have := Finset.card_le_card hG_sub_range
    simpa [Finset.card_range] using this
  omega

private lemma periodic_filter_card {N : ℕ} (hN : 0 < N) (f : Fin N → ZMod 2) (M : ℕ) :
    ((Finset.range (M * N)).filter (fun t => f ⟨t % N, Nat.mod_lt _ hN⟩ = 1)).card =
      M * (Finset.univ.filter (fun i : Fin N => f i = 1)).card := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul]
    set S₁ := Finset.range (M * N)
    set S₂ := (Finset.range N).image (fun r => M * N + r)
    have hunion : Finset.range (M * N + N) = S₁ ∪ S₂ := by
      ext t
      simp only [Finset.mem_range, Finset.mem_union, S₁, S₂, Finset.mem_image]
      constructor
      · intro ht
        by_cases hlt : t < M * N
        · exact Or.inl hlt
        · exact Or.inr ⟨t - M * N, by omega, by omega⟩
      · rintro (ht | ⟨r, hr, rfl⟩) <;> omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [S₁, Finset.mem_range] at ht1
      simp only [S₂, Finset.mem_image, Finset.mem_range] at ht2
      obtain ⟨r, _, rfl⟩ := ht2
      omega
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    rw [ih]
    have hS2 : (S₂.filter (fun t => f ⟨t % N, Nat.mod_lt _ hN⟩ = 1)).card =
        (Finset.univ.filter (fun i : Fin N => f i = 1)).card := by
      have hmap : (Finset.univ.filter (fun i : Fin N => f i = 1)).image (fun i : Fin N => M * N + i.1) =
          S₂.filter (fun t => f ⟨t % N, Nat.mod_lt _ hN⟩ = 1) := by
        ext t
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S₂, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩
          refine ⟨⟨i.1, i.2, rfl⟩, ?_⟩
          have hmod : (M * N + i.1) % N = i.1 := by
            rw [mul_comm M N, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
          convert hi using 2
          exact Fin.ext hmod
        · rintro ⟨⟨r, hr, rfl⟩, hft⟩
          refine ⟨⟨r, hr⟩, ?_, rfl⟩
          have hmod : (M * N + r) % N = r := by
            rw [mul_comm M N, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          convert hft using 2
          exact Fin.ext hmod.symm
      rw [← hmap, Finset.card_image_of_injective]
      intro i₁ i₂ h
      dsimp only at h
      exact Fin.ext (by omega)
    rw [hS2, add_mul, one_mul]

/--
Let $n$ and $k$ be two integers with $n > k \geqslant 1$. There are $2n+1$ students standing in a circle. Each student $S$ has $2k$ neighbours - namely, the $k$ students closest to $S$ on the right, and the $k$ students closest to $S$ on the left. Suppose that $n+1$ of the students are girls, and the other $n$ are boys. Prove that there is a girl with at least $k$ girls among her neighbours.
-/
theorem imosl_2021_c5 (n k : ℕ+) (h : k < n) (people : Fin (2*n+1) → ZMod 2)
    (num_boys : (List.ofFn people).count 0 = n) (num_girls : (List.ofFn people).count 1 = n+1):
    ∃ (i : Fin (2*n+1)), people i = 1 ∧ ((List.ofFn (leftNeighbors people k i)).count 1 +
      (List.ofFn (rightNeighbors people k i)).count 1 >= k) := by
  by_contra hcon
  push_neg at hcon
  let N : ℕ := 2 * (n : ℕ) + 1
  have hN : 0 < N := by omega
  have hkn : (k : ℕ) < (n : ℕ) := h
  let M : ℕ := (k : ℕ) + 1
  let L : ℕ := M * N
  let G : Finset ℕ := (Finset.range L).filter (fun t => people ⟨t % N, Nat.mod_lt _ hN⟩ = 1)
  have hG_sub : ∀ x ∈ G, x < L := fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have hG_card : G.card = M * ((n : ℕ) + 1) := by
    rw [periodic_filter_card hN people M]
    have hcnt := count_ofFn_eq_card_filter people 1
    rw [num_girls] at hcnt
    rw [← hcnt]
  have hG_cond : ∀ g ∈ G,
      (G.filter (fun h => h < g ∧ g - h ≤ (k : ℕ))).card +
      (G.filter (fun x => g < x ∧ x - g ≤ (k : ℕ))).card < (k : ℕ) := by
    intro g hg
    have hg_p : people ⟨g % N, Nat.mod_lt _ hN⟩ = 1 := (Finset.mem_filter.mp hg).2
    set gi : Fin (2 * n + 1) := ⟨g % N, Nat.mod_lt _ hN⟩
    have hlt_k := hcon gi hg_p
    rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter] at hlt_k
    have hright_le : (G.filter (fun x => g < x ∧ x - g ≤ (k : ℕ))).card ≤
        (Finset.univ.filter (fun j : Fin k => leftNeighbors people k gi j = 1)).card := by
      let φ : ℕ → Fin k := fun x =>
        if hx : g < x ∧ x - g ≤ (k : ℕ) then ⟨x - g - 1, by omega⟩ else ⟨0, k.pos⟩
      have hsub : (G.filter (fun x => g < x ∧ x - g ≤ (k : ℕ))).image φ ⊆
          Finset.univ.filter (fun j : Fin k => leftNeighbors people k gi j = 1) := by
        intro j hj
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hxG, hxg, hxd⟩ := Finset.mem_filter.mp hx
        have hxp : people ⟨x % N, Nat.mod_lt _ hN⟩ = 1 := (Finset.mem_filter.mp hxG).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, leftNeighbors, φ, hxg, hxd, and_self, ↓reduceDIte]
        have hrot : (finRotate (2 * n + 1))^[x - g - 1 + 1] gi = ⟨x % N, Nat.mod_lt _ hN⟩ := by
          apply Fin.ext
          rw [finRotate_iterate_val N hN]
          show (g % N + (x - g - 1 + 1)) % N = x % N
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [hrot]
        exact hxp
      have hinj : Set.InjOn φ (G.filter (fun x => g < x ∧ x - g ≤ (k : ℕ))) := by
        intro x₁ hx₁ x₂ hx₂ heq
        obtain ⟨_, hx1g, hx1d⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨_, hx2g, hx2d⟩ := Finset.mem_filter.mp hx₂
        simp only [φ, hx1g, hx1d, hx2g, hx2d, and_self, ↓reduceDIte] at heq
        have hv := congrArg Fin.val heq
        simp only at hv
        omega
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hleft_le : (G.filter (fun h => h < g ∧ g - h ≤ (k : ℕ))).card ≤
        (Finset.univ.filter (fun j : Fin k => rightNeighbors people k gi j = 1)).card := by
      let ψ : ℕ → Fin k := fun h =>
        if hh : h < g ∧ g - h ≤ (k : ℕ) then ⟨g - h - 1, by omega⟩ else ⟨0, k.pos⟩
      have hsub : (G.filter (fun h => h < g ∧ g - h ≤ (k : ℕ))).image ψ ⊆
          Finset.univ.filter (fun j : Fin k => rightNeighbors people k gi j = 1) := by
        intro j hj
        obtain ⟨h', hh', rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hhG, hhg, hhd⟩ := Finset.mem_filter.mp hh'
        have hhp : people ⟨h' % N, Nat.mod_lt _ hN⟩ = 1 := (Finset.mem_filter.mp hhG).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rightNeighbors, ψ, hhg, hhd, and_self, ↓reduceDIte]
        have hrot : (finRotate (2 * n + 1)).symm^[g - h' - 1 + 1] gi = ⟨h' % N, Nat.mod_lt _ hN⟩ := by
          apply finRotate_symm_iterate_eq N hN
          show (h' % N + (g - h' - 1 + 1)) % N = g % N
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [hrot]
        exact hhp
      have hinj : Set.InjOn ψ (G.filter (fun h => h < g ∧ g - h ≤ (k : ℕ))) := by
        intro h₁ hh₁ h₂ hh₂ heq
        obtain ⟨_, hh1g, hh1d⟩ := Finset.mem_filter.mp hh₁
        obtain ⟨_, hh2g, hh2d⟩ := Finset.mem_filter.mp hh₂
        simp only [ψ, hh1g, hh1d, hh2g, hh2d, and_self, ↓reduceDIte] at heq
        have hv := congrArg Fin.val heq
        simp only at hv
        omega
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    omega
  have hbound := line_excess_bound (k : ℕ) L G hG_sub hG_cond
  rw [hG_card] at hbound
  -- 2 * ((k + 1) * (n + 1)) ≤ (k + 1) * (2 * n + 1) + k, contradiction!
  have h1 : 2 * (M * ((n : ℕ) + 1)) = M * (2 * (n : ℕ) + 1) + M := by ring
  have h2 : L = M * (2 * (n : ℕ) + 1) := rfl
  omega
