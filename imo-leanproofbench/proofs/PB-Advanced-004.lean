import Mathlib

/-
For a positive integer $n$, a convex $18n+2$-gon $P$ is divided into $18n$ triangles by drawing $18n-1$ diagonals. Prove that we can choose two of these diagonals such that the three parts of $P$ divided by these two diagonals each contain at least $3n$ and at most $9n$ triangles.
-/

section PBAdvanced004Helpers

open Classical

private lemma path_length_eq_dist {V : Type*} {g : SimpleGraph V}
    (hT : g.IsTree) {a b : V} (p : g.Walk a b) (hp : p.IsPath) :
    p.length = g.dist a b := by
  obtain ⟨q, hq⟩ := hT.isConnected.exists_walk_length_eq_dist a b
  have huniq : (⟨p, hp⟩ : g.Path a b) = ⟨q.bypass, q.bypass_isPath⟩ :=
    hT.IsAcyclic.path_unique ⟨p, hp⟩ ⟨q.bypass, q.bypass_isPath⟩
  have hpeq : p = q.bypass := congrArg Subtype.val huniq
  have hle1 : p.length ≤ q.length := by
    rw [hpeq]
    exact SimpleGraph.Walk.length_bypass_le q
  have hle2 : g.dist a b ≤ p.length := g.dist_le p
  omega

private lemma reachable_deleteEdges_of_walk {V : Type*} {g : SimpleGraph V} {s : Set (Sym2 V)}
    {a b : V} (p : g.Walk a b) (hp : ∀ e ∈ p.edges, e ∉ s) :
    (g.deleteEdges s).Reachable a b := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy rest ih =>
    have h1 : s(x, y) ∉ s := hp _ (by simp)
    have h2 : ∀ e ∈ rest.edges, e ∉ s := fun e he => hp e (by simp [he])
    have hadj : (g.deleteEdges s).Adj x y := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hxy, h1⟩
    exact hadj.reachable.trans (ih h2)

private lemma not_mem_edges_of_not_mem_support {V : Type*} {g : SimpleGraph V}
    {a b x y : V} (p : g.Walk a b) (hx : x ∉ p.support) :
    s(x, y) ∉ p.edges := by
  induction p with
  | nil => simp
  | @cons u v w huv rest ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hx
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨?_, ih hx.2⟩
    intro heq
    have hmem : x ∈ s(u, v) := by rw [← heq]; simp
    simp only [Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · exact hx.1 rfl
    · exact hx.2 (by cases rest <;> simp)

private lemma dist_le_length_of_mem_support {V : Type*} {g : SimpleGraph V}
    {a b u : V} (p : g.Walk a b) (hu : u ∈ p.support) :
    g.dist u b ≤ p.length := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    subst hu
    simp
  | @cons x y z hxy rest ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hrest
    · exact g.dist_le (SimpleGraph.Walk.cons hxy rest)
    · exact (ih hrest).trans (Nat.le_succ _)

private lemma reachable_of_mem_support {V : Type*} {g : SimpleGraph V}
    {a b u : V} (p : g.Walk a b) (hu : u ∈ p.support) :
    g.Reachable a u := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    subst hu
    exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy rest ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hrest
    · exact SimpleGraph.Reachable.refl _
    · exact hxy.reachable.trans (ih hrest)

private lemma not_reachable_deleteEdge_of_adj {V : Type*} {g : SimpleGraph V}
    (hT : g.IsTree) {u v : V} (huv : g.Adj u v) :
    ¬ (g.deleteEdges {s(u, v)}).Reachable u v := by
  have hb : g.IsBridge s(u, v) := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.IsAcyclic huv
  exact (SimpleGraph.isBridge_iff.mp hb).2

private lemma reachable_deleteEdge_iff_dist {V : Type*} {g : SimpleGraph V}
    (hT : g.IsTree) {u v w : V} (huv : g.Adj u v) :
    (g.deleteEdges {s(u, v)}).Reachable v w ↔ g.dist v w < g.dist u w := by
  constructor
  · intro hr
    obtain ⟨p', hp'⟩ := hr.exists_isPath
    let p : g.Walk v w := p'.mapLe (g.deleteEdges_le _)
    have hsupp : p.support = p'.support := by simp [p]
    have hp : p.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, hsupp]
      exact hp'.support_nodup
    have hu_not : u ∉ p.support := by
      intro hu
      rw [hsupp] at hu
      have hvu := reachable_of_mem_support p' hu
      exact not_reachable_deleteEdge_of_adj hT huv hvu.symm
    have hcons : (SimpleGraph.Walk.cons huv p).IsPath :=
      SimpleGraph.Walk.IsPath.cons hp hu_not
    have h1 := path_length_eq_dist hT p hp
    have h2 := path_length_eq_dist hT (SimpleGraph.Walk.cons huv p) hcons
    simp only [SimpleGraph.Walk.length_cons] at h2
    omega
  · intro hlt
    obtain ⟨p, hp⟩ := (hT.isConnected v w).exists_isPath
    have hlen : p.length = g.dist v w := path_length_eq_dist hT p hp
    have hu_not : u ∉ p.support := by
      intro hu
      have hle := dist_le_length_of_mem_support p hu
      omega
    have hne : s(u, v) ∉ p.edges := not_mem_edges_of_not_mem_support p hu_not
    exact reachable_deleteEdges_of_walk p (by
      intro e he hmem
      simp only [Set.mem_singleton_iff] at hmem
      exact hne (hmem ▸ he))

private lemma dist_adj_dichotomy {V : Type*} {g : SimpleGraph V}
    (hT : g.IsTree) {u v w : V} (huv : g.Adj u v) :
    (g.dist v w < g.dist u w ∧ g.dist u w = g.dist v w + 1) ∨
    (g.dist u w < g.dist v w ∧ g.dist v w = g.dist u w + 1) := by
  have hne : g.dist u w ≠ g.dist v w := by
    have h := hT.dist_ne_of_adj w huv
    have hwu : g.dist w u = g.dist u w := g.dist_comm
    have hwv : g.dist w v = g.dist v w := g.dist_comm
    omega
  have h1 : g.dist u w ≤ g.dist u v + g.dist v w := hT.isConnected.dist_triangle
  have h2 : g.dist v w ≤ g.dist v u + g.dist u w := hT.isConnected.dist_triangle
  have hduv : g.dist u v ≤ 1 := by
    simpa using g.dist_le (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)
  have hdvu : g.dist v u ≤ 1 := by
    rw [g.dist_comm]
    exact hduv
  omega

private lemma deleteEdge_components_dichotomy {V : Type*} {g : SimpleGraph V}
    (hT : g.IsTree) {u v : V} (huv : g.Adj u v) (w : V) :
    let g' := g.deleteEdges {s(u, v)}
    g'.connectedComponentMk w = g'.connectedComponentMk u ∨
    g'.connectedComponentMk w = g'.connectedComponentMk v := by
  intro g'
  rcases dist_adj_dichotomy hT huv (w := w) with ⟨hlt, _⟩ | ⟨hlt, _⟩
  · right
    exact SimpleGraph.ConnectedComponent.sound ((reachable_deleteEdge_iff_dist hT huv).mpr hlt).symm
  · left
    have hvu : (g.deleteEdges {s(v, u)}).Reachable u w :=
      (reachable_deleteEdge_iff_dist hT huv.symm).mpr hlt
    rw [Sym2.eq_swap] at hvu
    exact SimpleGraph.ConnectedComponent.sound hvu.symm

private lemma card_branch_eq_filter {V : Type*} [Fintype V] {g : SimpleGraph V}
    (hT : g.IsTree) {u v : V} (huv : g.Adj u v) :
    Nat.card ((g.deleteEdges {s(u, v)}).connectedComponentMk v) =
      (Finset.univ.filter (fun w : V => g.dist v w < g.dist u w)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (g.deleteEdges {s(u, v)}).connectedComponentMk w =
    (g.deleteEdges {s(u, v)}).connectedComponentMk v ↔ g.dist v w < g.dist u w
  rw [SimpleGraph.ConnectedComponent.eq]
  exact ⟨fun h => (reachable_deleteEdge_iff_dist hT huv).mp h.symm,
         fun h => ((reachable_deleteEdge_iff_dist hT huv).mpr h).symm⟩

private lemma card_two_sides_sum {V : Type*} [Fintype V] {g : SimpleGraph V}
    (hT : g.IsTree) {u v : V} (huv : g.Adj u v) :
    Nat.card ((g.deleteEdges {s(u, v)}).connectedComponentMk u) +
    Nat.card ((g.deleteEdges {s(u, v)}).connectedComponentMk v) = Fintype.card V := by
  have hv := card_branch_eq_filter hT huv
  have hu : Nat.card ((g.deleteEdges {s(u, v)}).connectedComponentMk u) =
      (Finset.univ.filter (fun w : V => ¬ (g.dist v w < g.dist u w))).card := by
    have h1 := card_branch_eq_filter hT huv.symm
    rw [Sym2.eq_swap] at h1
    rw [h1]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases dist_adj_dichotomy hT huv (w := w) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rw [hu, hv, add_comm]
  exact Finset.card_filter_add_card_filter_not (fun w : V => g.dist v w < g.dist u w)

private lemma centroid_exists {V : Type*} [Fintype V] {g : SimpleGraph V}
    (hT : g.IsTree) :
    ∃ c : V, ∀ v : V, g.Adj c v →
      2 * Nat.card ((g.deleteEdges {s(c, v)}).connectedComponentMk v) ≤ Fintype.card V := by
  haveI : Nonempty V := hT.isConnected.nonempty
  let Φ : V → ℕ := fun x => ∑ w : V, g.dist x w
  obtain ⟨c, _, hcmin⟩ := Finset.exists_min_image Finset.univ Φ Finset.univ_nonempty
  refine ⟨c, fun v hcv => ?_⟩
  let S : Finset V := Finset.univ.filter (fun w : V => g.dist v w < g.dist c w)
  let T : Finset V := Finset.univ.filter (fun w : V => ¬ (g.dist v w < g.dist c w))
  have hST : S.card + T.card = Fintype.card V :=
    Finset.card_filter_add_card_filter_not (fun w : V => g.dist v w < g.dist c w)
  have hS : ∑ w ∈ S, g.dist c w = (∑ w ∈ S, g.dist v w) + S.card := by
    have hpt : ∀ w ∈ S, g.dist c w = g.dist v w + 1 := by
      intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases dist_adj_dichotomy hT hcv (w := w) with ⟨_, heq⟩ | ⟨hlt, _⟩
      · exact heq
      · omega
    calc ∑ w ∈ S, g.dist c w
        = ∑ w ∈ S, (g.dist v w + 1) := Finset.sum_congr rfl hpt
      _ = (∑ w ∈ S, g.dist v w) + ∑ _w ∈ S, 1 := Finset.sum_add_distrib
      _ = (∑ w ∈ S, g.dist v w) + S.card := by simp
  have hTsum : ∑ w ∈ T, g.dist v w = (∑ w ∈ T, g.dist c w) + T.card := by
    have hpt : ∀ w ∈ T, g.dist v w = g.dist c w + 1 := by
      intro w hw
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases dist_adj_dichotomy hT hcv (w := w) with ⟨hlt, _⟩ | ⟨_, heq⟩
      · omega
      · exact heq
    calc ∑ w ∈ T, g.dist v w
        = ∑ w ∈ T, (g.dist c w + 1) := Finset.sum_congr rfl hpt
      _ = (∑ w ∈ T, g.dist c w) + ∑ _w ∈ T, 1 := Finset.sum_add_distrib
      _ = (∑ w ∈ T, g.dist c w) + T.card := by simp
  have hΦc : Φ c = (∑ w ∈ S, g.dist c w) + ∑ w ∈ T, g.dist c w :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : V => g.dist v w < g.dist c w)
      (fun w => g.dist c w)).symm
  have hΦv : Φ v = (∑ w ∈ S, g.dist v w) + ∑ w ∈ T, g.dist v w :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : V => g.dist v w < g.dist c w)
      (fun w => g.dist v w)).symm
  have hle : Φ c ≤ Φ v := hcmin v (Finset.mem_univ v)
  rw [card_branch_eq_filter hT hcv]
  change 2 * S.card ≤ Fintype.card V
  omega

private lemma sum_branch_sizes_eq {V : Type*} [Fintype V] {g : SimpleGraph V}
    (hT : g.IsTree) (c : V) :
    ∑ v ∈ g.neighborFinset c,
      (Finset.univ.filter (fun w : V => g.dist v w < g.dist c w)).card =
      Fintype.card V - 1 := by
  let S : V → Finset V := fun v => Finset.univ.filter (fun w : V => g.dist v w < g.dist c w)
  have hdisj : Set.PairwiseDisjoint (g.neighborFinset c : Set V) S := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (S v₁) (S v₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv₁ hv₂
    obtain ⟨p₁, hp₁⟩ := (hT.isConnected v₁ w).exists_isPath
    obtain ⟨p₂, hp₂⟩ := (hT.isConnected v₂ w).exists_isPath
    have hl₁ := path_length_eq_dist hT p₁ hp₁
    have hl₂ := path_length_eq_dist hT p₂ hp₂
    have hc₁ : c ∉ p₁.support := fun hc => by
      have := dist_le_length_of_mem_support p₁ hc; omega
    have hc₂ : c ∉ p₂.support := fun hc => by
      have := dist_le_length_of_mem_support p₂ hc; omega
    have hq₁ : (SimpleGraph.Walk.cons hv₁ p₁).IsPath := SimpleGraph.Walk.IsPath.cons hp₁ hc₁
    have hq₂ : (SimpleGraph.Walk.cons hv₂ p₂).IsPath := SimpleGraph.Walk.IsPath.cons hp₂ hc₂
    have heq := congrArg Subtype.val
      (hT.IsAcyclic.path_unique ⟨SimpleGraph.Walk.cons hv₁ p₁, hq₁⟩
        ⟨SimpleGraph.Walk.cons hv₂ p₂, hq₂⟩)
    cases heq
    exact hne rfl
  have hunion : (g.neighborFinset c).biUnion S = Finset.univ.erase c := by
    ext w
    simp only [Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, S, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨v, _, hlt⟩ hwc
      subst hwc
      simp at hlt
    · intro hne
      obtain ⟨p, hp⟩ := (hT.isConnected c w).exists_isPath
      cases p with
      | nil => exact absurd rfl hne
      | @cons _ v _ hcv rest =>
        have hrest : rest.IsPath := hp.of_cons
        have hl1 := path_length_eq_dist hT (SimpleGraph.Walk.cons hcv rest) hp
        have hl2 := path_length_eq_dist hT rest hrest
        simp only [SimpleGraph.Walk.length_cons] at hl1
        exact ⟨v, hcv, by omega⟩
  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ]

private lemma exists_balanced_edge {V : Type*} [Fintype V] {g : SimpleGraph V}
    (hT : g.IsTree)
    (hdeg : ∀ x : V, Nat.card (g.neighborSet x) ≤ 3)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ u v : V, g.Adj u v ∧
      2 * Nat.card ((g.deleteEdges {s(u, v)}).connectedComponentMk v) ≤ Fintype.card V ∧
      Fintype.card V - 1 ≤ 3 * Nat.card ((g.deleteEdges {s(u, v)}).connectedComponentMk v) := by
  obtain ⟨c, hc⟩ := centroid_exists hT
  let f : V → ℕ := fun v => (Finset.univ.filter (fun w : V => g.dist v w < g.dist c w)).card
  have hsum : ∑ v ∈ g.neighborFinset c, f v = Fintype.card V - 1 := sum_branch_sizes_eq hT c
  have hne : (g.neighborFinset c).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum
    omega
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image (g.neighborFinset c) f hne
  have hcv : g.Adj c v := (SimpleGraph.mem_neighborFinset g c v).mp hv_mem
  have hsum_le : ∑ x ∈ g.neighborFinset c, f x ≤ (g.neighborFinset c).card * f v := by
    calc ∑ x ∈ g.neighborFinset c, f x
        ≤ ∑ _x ∈ g.neighborFinset c, f v := Finset.sum_le_sum (fun x hx => hv_max x hx)
      _ = (g.neighborFinset c).card * f v := by simp
  have hdeg_c : (g.neighborFinset c).card ≤ 3 := by
    have h1 : Nat.card (g.neighborSet c) = (g.neighborFinset c).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext x
      simp [SimpleGraph.mem_neighborFinset]
    have h2 := hdeg c
    omega
  have hfv : f v = Nat.card ((g.deleteEdges {s(c, v)}).connectedComponentMk v) :=
    (card_branch_eq_filter hT hcv).symm
  refine ⟨c, v, hcv, hc v hcv, ?_⟩
  rw [← hfv]
  have : (g.neighborFinset c).card * f v ≤ 3 * f v := Nat.mul_le_mul_right (f v) hdeg_c
  omega

private lemma reachable_induce_deleteEdge {V : Type*} {g : SimpleGraph V}
    {e₁ : Sym2 V} (C : (g.deleteEdges {e₁}).ConnectedComponent)
    {u₂ v₂ : C} {a b : C}
    (hr : (g.deleteEdges {e₁, s(u₂.1, v₂.1)}).Reachable a.1 b.1) :
    (C.toSimpleGraph.deleteEdges {s(u₂, v₂)}).Reachable a b := by
  obtain ⟨p⟩ := hr
  have haux : ∀ {x y : V} (q : (g.deleteEdges {e₁, s(u₂.1, v₂.1)}).Walk x y)
      (hx : x ∈ C.supp) (hy : y ∈ C.supp),
      (C.toSimpleGraph.deleteEdges {s(u₂, v₂)}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y q
    induction q with
    | nil =>
      intro hx hy
      exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy rest ih =>
      intro hx hz
      rw [SimpleGraph.deleteEdges_adj] at hxy
      have hne1 : s(x, y) ≠ e₁ := fun h => hxy.2 (by simp [h])
      have hne2 : s(x, y) ≠ s(u₂.1, v₂.1) := fun h => hxy.2 (by simp [h])
      have hadj1 : (g.deleteEdges {e₁}).Adj x y := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hxy.1, by simp [hne1]⟩
      have hy : y ∈ C.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
        rw [← hx]
        exact SimpleGraph.ConnectedComponent.sound hadj1.reachable.symm
      have hadj2 : (C.toSimpleGraph.deleteEdges {s(u₂, v₂)}).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hadj1, ?_⟩
        intro hmem
        simp only [Set.mem_singleton_iff] at hmem
        apply hne2
        have := congrArg (Sym2.map Subtype.val) hmem
        simpa using this
      exact hadj2.reachable.trans (ih hy hz)
  exact haux p a.2 b.2

private lemma reachable_of_induce_deleteEdge {V : Type*} {g : SimpleGraph V}
    {e₁ : Sym2 V} (C : (g.deleteEdges {e₁}).ConnectedComponent)
    {u₂ v₂ : C} {a b : C}
    (hr : (C.toSimpleGraph.deleteEdges {s(u₂, v₂)}).Reachable a b) :
    (g.deleteEdges {e₁, s(u₂.1, v₂.1)}).Reachable a.1 b.1 := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy rest ih =>
    rw [SimpleGraph.deleteEdges_adj] at hxy
    have hadj1 : (g.deleteEdges {e₁}).Adj x.1 y.1 := hxy.1
    rw [SimpleGraph.deleteEdges_adj] at hadj1
    have hne2 : s(x.1, y.1) ≠ s(u₂.1, v₂.1) := by
      intro heq
      apply hxy.2
      simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
      · right; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    have hadj : (g.deleteEdges {e₁, s(u₂.1, v₂.1)}).Adj x.1 y.1 := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hadj1.1, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by simpa using hadj1.2, hne2⟩
    exact hadj.reachable.trans ih

end PBAdvanced004Helpers

theorem PBAdvanced004 (n : ℕ) (n_pos : n > 0)
    /-
    We will represent a triangulation with a tree of triangles. This captures enough
    data for the problem statement, even if it doesn't tell the order of the triangles.
    -/
    (Tri : Type) -- all the triangles
    [finTri : Fintype Tri]
    (g : SimpleGraph Tri) -- the adjacency of triangles
    (is_tree : g.IsTree)
    -- every triangle can be adjacent with at most three other triangles
    (degree_bound : ∀ tri : Tri, Nat.card (g.neighborSet tri) ≤ 3)
    -- There are 18n triangles in the triangulation
    (num_triangles : Fintype.card Tri = 18*n) :
    -- We can choose two of the diagonals
    ∃ cut ⊆ g.edgeSet, cut.ncard = 2 ∧
    -- such that every component
    ∀ comp : (g.deleteEdges cut).ConnectedComponent,
    -- contain at least $3n$ and at most $9n$ triangles
    3*n ≤ Nat.card comp ∧ Nat.card comp ≤ 9*n
    := by
  classical
  have hcard1 : 2 ≤ Fintype.card Tri := by omega
  obtain ⟨u₁, v₁, hadj₁, hle₁, hge₁⟩ := exists_balanced_edge is_tree degree_bound hcard1
  let e₁ : Sym2 Tri := s(u₁, v₁)
  let g₁ := g.deleteEdges {e₁}
  let C₁ : g₁.ConnectedComponent := g₁.connectedComponentMk v₁
  let C₂ : g₁.ConnectedComponent := g₁.connectedComponentMk u₁
  rw [num_triangles] at hle₁ hge₁
  change 2 * Nat.card C₁ ≤ 18 * n at hle₁
  change 18 * n - 1 ≤ 3 * Nat.card C₁ at hge₁
  have hsum₁ : Nat.card C₂ + Nat.card C₁ = 18 * n := by
    rw [← num_triangles]
    exact card_two_sides_sum is_tree hadj₁
  have hC₁_lo : 6 * n ≤ Nat.card C₁ := by omega
  have hC₁_hi : Nat.card C₁ ≤ 9 * n := by omega
  have hC₂_lo : 9 * n ≤ Nat.card C₂ := by omega
  have hC₂_hi : Nat.card C₂ ≤ 12 * n := by omega
  have hC₁_ne_C₂ : C₁ ≠ C₂ := by
    intro heq
    have hr : g₁.Reachable u₁ v₁ := (SimpleGraph.ConnectedComponent.exact heq).symm
    exact not_reachable_deleteEdge_of_adj is_tree hadj₁ hr
  -- Induced tree on C₂
  let h₂ : SimpleGraph C₂ := C₂.toSimpleGraph
  have h₂_tree : h₂.IsTree :=
    (is_tree.IsAcyclic.anti (g.deleteEdges_le _)).isTree_connectedComponent C₂
  have h₂_deg : ∀ x : C₂, Nat.card (h₂.neighborSet x) ≤ 3 := by
    intro x
    let f : h₂.neighborSet x → g.neighborSet x.1 := fun y =>
      ⟨y.1.1, (g.deleteEdges_le {e₁}) y.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : g.neighborSet x.1 => z.1) hab
    calc Nat.card (h₂.neighborSet x)
        ≤ Nat.card (g.neighborSet x.1) := Nat.card_le_card_of_injective f hf
      _ ≤ 3 := degree_bound x.1
  have hcard₂ : Fintype.card C₂ = Nat.card C₂ := (Nat.card_eq_fintype_card).symm
  have hcard₂_ge : 2 ≤ Fintype.card C₂ := by omega
  obtain ⟨u₂, v₂, hadj₂, hle₂, hge₂⟩ := exists_balanced_edge h₂_tree h₂_deg hcard₂_ge
  let e₂ : Sym2 Tri := s(u₂.1, v₂.1)
  have hadj₂_g₁ : g₁.Adj u₂.1 v₂.1 := hadj₂
  have hadj₂_g : g.Adj u₂.1 v₂.1 := (SimpleGraph.deleteEdges_adj.mp hadj₂_g₁).1
  have he₁_ne_e₂ : e₁ ≠ e₂ := by
    intro heq
    exact (SimpleGraph.deleteEdges_adj.mp hadj₂_g₁).2 (by simp [e₂, heq])
  let cut : Set (Sym2 Tri) := {e₁, e₂}
  refine ⟨cut, ?_, ?_, ?_⟩
  · intro e he
    simp only [cut, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact hadj₁
    · exact hadj₂_g
  · exact Set.ncard_pair he₁_ne_e₂
  · intro comp
    let g₂ := g.deleteEdges cut
    induction comp using SimpleGraph.ConnectedComponent.ind with
    | _ w =>
      change 3 * n ≤ Nat.card (g₂.connectedComponentMk w) ∧
        Nat.card (g₂.connectedComponentMk w) ≤ 9 * n
      rcases deleteEdge_components_dichotomy is_tree hadj₁ w with hwC₂ | hwC₁
      · -- w ∈ C₂
        change g₁.connectedComponentMk w = C₂ at hwC₂
        let w' : C₂ := ⟨w, hwC₂⟩
        let h₂' := h₂.deleteEdges {s(u₂, v₂)}
        let D : h₂'.ConnectedComponent := h₂'.connectedComponentMk w'
        have hcard_eq : Nat.card (g₂.connectedComponentMk w) = Nat.card D := by
          refine Nat.card_congr ?_
          refine
            { toFun := fun x =>
                have hr : g₂.Reachable w x.1 :=
                  (SimpleGraph.ConnectedComponent.exact x.2).symm
                have hxC₂ : g₁.connectedComponentMk x.1 = C₂ := by
                  rw [← hwC₂]
                  exact SimpleGraph.ConnectedComponent.sound
                    ((hr.mono (SimpleGraph.deleteEdges_anti (by simp [cut]))).symm)
                ⟨⟨x.1, hxC₂⟩, SimpleGraph.ConnectedComponent.sound
                    (reachable_induce_deleteEdge C₂ hr).symm⟩
              invFun := fun y =>
                ⟨y.1.1, by
                  have hr : h₂'.Reachable w' y.1 :=
                    (SimpleGraph.ConnectedComponent.exact y.2).symm
                  exact SimpleGraph.ConnectedComponent.sound
                    (reachable_of_induce_deleteEdge C₂ hr).symm⟩
              left_inv := fun x => by ext; rfl
              right_inv := fun y => by ext; rfl }
        rw [hcard_eq]
        have hsum₂ :
            Nat.card (h₂'.connectedComponentMk u₂) + Nat.card (h₂'.connectedComponentMk v₂) =
              Fintype.card C₂ := card_two_sides_sum h₂_tree hadj₂
        have hle₂' : 2 * Nat.card (h₂'.connectedComponentMk v₂) ≤ Fintype.card C₂ := hle₂
        have hge₂' : Fintype.card C₂ - 1 ≤ 3 * Nat.card (h₂'.connectedComponentMk v₂) := hge₂
        rcases deleteEdge_components_dichotomy h₂_tree hadj₂ w' with hD | hD
        · change D = h₂'.connectedComponentMk u₂ at hD
          rw [hD]
          omega
        · change D = h₂'.connectedComponentMk v₂ at hD
          rw [hD]
          omega
      · -- w ∈ C₁: its component in g₂ equals C₁
        change g₁.connectedComponentMk w = C₁ at hwC₁
        have hsupp_eq : (g₂.connectedComponentMk w).supp = C₁.supp := by
          ext x
          simp only [SimpleGraph.ConnectedComponent.mem_supp_iff]
          constructor
          · intro hx
            have hr : g₂.Reachable w x := (SimpleGraph.ConnectedComponent.exact hx).symm
            have hr1 : g₁.Reachable w x :=
              hr.mono (SimpleGraph.deleteEdges_anti (by simp [cut]))
            rw [← hwC₁]
            exact SimpleGraph.ConnectedComponent.sound hr1.symm
          · intro hx
            have hr1 : g₁.Reachable w x := by
              rw [← hwC₁] at hx
              exact (SimpleGraph.ConnectedComponent.exact hx).symm
            obtain ⟨p⟩ := hr1
            have hno : ∀ e ∈ p.edges, e ∉ ({e₂} : Set (Sym2 Tri)) := by
              intro e he hmem
              simp only [Set.mem_singleton_iff] at hmem
              have hu_not : u₂.1 ∉ p.support := by
                intro hu_mem
                have hwu : g₁.Reachable w u₂.1 := reachable_of_mem_support p hu_mem
                have hC1u : g₁.connectedComponentMk u₂.1 = C₁ := by
                  rw [← hwC₁]
                  exact SimpleGraph.ConnectedComponent.sound hwu.symm
                have hC2u : g₁.connectedComponentMk u₂.1 = C₂ := u₂.2
                exact hC₁_ne_C₂ (hC1u.symm.trans hC2u)
              exact not_mem_edges_of_not_mem_support p hu_not (hmem ▸ he)
            have hr2 : (g₁.deleteEdges {e₂}).Reachable w x := reachable_deleteEdges_of_walk p hno
            have hg₂_eq : g₁.deleteEdges {e₂} = g₂ := by
              simp only [g₁, g₂, cut, SimpleGraph.deleteEdges_deleteEdges, Set.singleton_union]
            rw [hg₂_eq] at hr2
            exact SimpleGraph.ConnectedComponent.sound hr2.symm
        have hcard_eq : Nat.card (g₂.connectedComponentMk w) = Nat.card C₁ := by
          rw [show (g₂.connectedComponentMk w : Type) = (g₂.connectedComponentMk w).supp from rfl,
              show (C₁ : Type) = C₁.supp from rfl, hsupp_eq]
        rw [hcard_eq]
        omega
