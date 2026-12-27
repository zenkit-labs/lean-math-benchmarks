import Mathlib

namespace Imo2007P3Aux

open SimpleGraph

private lemma compl_induce_top {V : Type} (G : SimpleGraph V) (S : Set V) :
    ((⊤ : G.Subgraph).induce S)ᶜ = (⊤ : G.Subgraph).induce Sᶜ := by
  let a : G.Subgraph := (⊤ : G.Subgraph).induce S
  let b : G.Subgraph := (⊤ : G.Subgraph).induce Sᶜ
  have hdisj : Disjoint a b := by
    rw [disjoint_iff]
    apply le_antisymm _ bot_le
    constructor
    · intro v hv
      exact hv.2 hv.1
    · intro u v huv
      exact False.elim (huv.2.1 huv.1.1)
  have hle_b : aᶜ ≤ b := by
    have hverts : aᶜ.verts ⊆ Sᶜ := by
      intro w hw
      change w ∉ S
      intro hwS
      have hbot : a ⊓ aᶜ = ⊥ := inf_compl_eq_bot
      have hmem : w ∈ (a ⊓ aᶜ).verts := ⟨hwS, hw⟩
      rw [hbot] at hmem
      exact hmem
    exact ⟨hverts, fun {_ _} huv =>
      ⟨hverts (aᶜ.edge_vert huv), hverts (aᶜ.edge_vert huv.symm), aᶜ.adj_sub huv⟩⟩
  exact le_antisymm hle_b (le_compl_iff_disjoint_left.mpr hdisj)

private noncomputable def ω {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ((⊤ : G.Subgraph).induce (S : Set V)).coe.cliqueNum

private lemma card_le_ω {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S t : Finset V) (ht : G.IsClique (t : Set V)) (hsub : t ⊆ S) :
    t.card ≤ ω G S := by
  let t' : Finset (((⊤ : G.Subgraph).induce (S : Set V)).verts) :=
    t.attach.map ⟨fun x => ⟨x.1, hsub x.2⟩, by
      intro x y h
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h⟩
  have ht' : ((⊤ : G.Subgraph).induce (S : Set V)).coe.IsClique (t' : Set _) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, t'] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (by subst h; rfl)
    exact ⟨hsub ha, hsub hb, ht ha hb hab⟩
  have hle := ht'.card_le_cliqueNum
  simpa [ω, t'] using hle

private lemma exists_clique_eq_ω {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    ∃ t : Finset V, G.IsClique (t : Set V) ∧ t ⊆ S ∧ t.card = ω G S := by
  obtain ⟨t', ht'⟩ :=
    SimpleGraph.exists_isNClique_cliqueNum (G := ((⊤ : G.Subgraph).induce (S : Set V)).coe)
  let t : Finset V := t'.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk, t] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => hab (congrArg Subtype.val h)
    exact (ht'.1 hx hy hxy).2.2
  · intro a ha
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, t] at ha
    rcases ha with ⟨x, _, rfl⟩
    exact x.2
  · simpa [t, ω] using ht'.2

private lemma ω_mono {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S T : Finset V} (h : S ⊆ T) : ω G S ≤ ω G T := by
  obtain ⟨t, ht, htS, hcard⟩ := exists_clique_eq_ω G S
  rw [← hcard]
  exact card_le_ω G T t ht (htS.trans h)

private lemma ω_insert_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (v : V) : ω G (insert v S) ≤ ω G S + 1 := by
  obtain ⟨t, ht, hsub, hcard⟩ := exists_clique_eq_ω G (insert v S)
  have hsub' : t.erase v ⊆ S := by
    intro x hx
    rw [Finset.mem_erase] at hx
    have hx' := hsub hx.2
    rw [Finset.mem_insert] at hx'
    exact hx'.resolve_left hx.1
  have hle : (t.erase v).card ≤ ω G S :=
    card_le_ω G S (t.erase v) (ht.subset (Finset.erase_subset v t)) hsub'
  have hcard_erase : t.card ≤ (t.erase v).card + 1 := by
    by_cases hv : v ∈ t
    · rw [Finset.card_erase_of_mem hv]
      have hpos : 0 < t.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    · rw [Finset.erase_eq_of_notMem hv]
      omega
  omega

private lemma ω_le_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : ω G S ≤ S.card := by
  obtain ⟨t, _, hsub, hcard⟩ := exists_clique_eq_ω G S
  rw [← hcard]
  exact Finset.card_le_card hsub

private lemma ω_clique_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (hS : G.IsClique (S : Set V)) : ω G S = S.card :=
  le_antisymm (ω_le_card G S) (card_le_ω G S S hS subset_rfl)

private lemma ω_le_cliqueNum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : ω G S ≤ G.cliqueNum := by
  obtain ⟨t, ht, _, hcard⟩ := exists_clique_eq_ω G S
  rw [← hcard]
  exact ht.card_le_cliqueNum

private lemma exists_balanced_partition {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : Even G.cliqueNum) :
    ∃ A : Finset V, ω G A = ω G Aᶜ := by
  classical
  obtain ⟨k, hk⟩ := h
  have hG_eq : G.cliqueNum = 2 * k := by omega
  obtain ⟨M, hM⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := G)
  have hM_clique : G.IsClique (M : Set V) := hM.1
  have hM_card : M.card = 2 * k := by rw [hM.2, hG_eq]
  -- Phase 1: among subsets S ⊆ M with ω G S ≥ ω G Sᶜ (equivalently S.card ≥ ω G Sᶜ),
  -- pick A minimizing A.card.
  let P1 : Finset (Finset V) := M.powerset.filter (fun S => ω G Sᶜ ≤ ω G S)
  have hM_in_P1 : M ∈ P1 := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨subset_rfl, ?_⟩
    rw [ω_clique_eq G M hM_clique, hM_card, ← hG_eq]
    exact ω_le_cliqueNum G Mᶜ
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image P1 Finset.card ⟨M, hM_in_P1⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hA_mem
  obtain ⟨hAM, hAc_le_A⟩ := hA_mem
  have hA_clique : G.IsClique (A : Set V) := hM_clique.subset hAM
  have hωA : ω G A = A.card := ω_clique_eq G A hA_clique
  by_cases heq1 : ω G A = ω G Aᶜ
  · exact ⟨A, heq1⟩
  have hAc_lt : ω G Aᶜ < A.card := by omega
  -- Let m = A.card. Then m ≥ 1 and m ≥ k + 1.
  let m : ℕ := A.card
  have hm_pos : 0 < m := by omega
  have hm_ge_k1 : k + 1 ≤ m := by
    have hM_sub : M \ A ⊆ Aᶜ := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_compl]
      exact hx.2
    have h1 : (M \ A).card ≤ ω G Aᶜ :=
      card_le_ω G Aᶜ (M \ A) (hM_clique.subset Finset.sdiff_subset) hM_sub
    have h2 : (M \ A).card = M.card - A.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAM]
    omega
  -- Every v ∈ A satisfies ω G (insert v Aᶜ) = m + 1? No, ω G Aᶜ = m - 1 and
  -- for every v ∈ A, ω G (insert v Aᶜ) ≥ m (so = m).
  have hA_ne : A.Nonempty := Finset.card_pos.mp hm_pos
  have hAc_eq : ω G Aᶜ = m - 1 := by
    obtain ⟨v, hvA⟩ := hA_ne
    let A' := A.erase v
    have hA'_sub : A' ⊆ M := (Finset.erase_subset v A).trans hAM
    have hA'_card : A'.card = m - 1 := Finset.card_erase_of_mem hvA
    have hA'_not_P1 : A' ∉ P1 := by
      intro hmem
      have hle := hA_min A' hmem
      omega
    rw [Finset.mem_filter, Finset.mem_powerset] at hA'_not_P1
    have hgt : ω G A' < ω G A'ᶜ := by
      by_contra hle
      push_neg at hle
      exact hA'_not_P1 ⟨hA'_sub, hle⟩
    have hωA' : ω G A' = m - 1 := by
      rw [ω_clique_eq G A' (hA_clique.subset (Finset.erase_subset v A)), hA'_card]
    have hcompl_eq : A'ᶜ = insert v Aᶜ := by
      ext x
      simp only [A', Finset.mem_compl, Finset.mem_erase, Finset.mem_insert, not_and]
      by_cases hxv : x = v
      · subst hxv; simp [hvA]
      · simp [hxv]
    have hup : ω G A'ᶜ ≤ ω G Aᶜ + 1 := by
      rw [hcompl_eq]
      exact ω_insert_le G Aᶜ v
    omega
  -- For EVERY v ∈ A, ω G (insert v Aᶜ) = m
  have hv_bump : ∀ v ∈ A, ω G (insert v Aᶜ) = m := by
    intro v hvA
    let A' := A.erase v
    have hA'_sub : A' ⊆ M := (Finset.erase_subset v A).trans hAM
    have hA'_card : A'.card = m - 1 := Finset.card_erase_of_mem hvA
    have hA'_not_P1 : A' ∉ P1 := by
      intro hmem
      have hle := hA_min A' hmem
      omega
    rw [Finset.mem_filter, Finset.mem_powerset] at hA'_not_P1
    have hgt : ω G A' < ω G A'ᶜ := by
      by_contra hle
      push_neg at hle
      exact hA'_not_P1 ⟨hA'_sub, hle⟩
    have hωA' : ω G A' = m - 1 := by
      rw [ω_clique_eq G A' (hA_clique.subset (Finset.erase_subset v A)), hA'_card]
    have hcompl_eq : A'ᶜ = insert v Aᶜ := by
      ext x
      simp only [A', Finset.mem_compl, Finset.mem_erase, Finset.mem_insert, not_and]
      by_cases hxv : x = v
      · subst hxv; simp [hvA]
      · simp [hxv]
    have hup : ω G (insert v Aᶜ) ≤ ω G Aᶜ + 1 := ω_insert_le G Aᶜ v
    rw [hcompl_eq] at hgt
    omega
  -- Now move a vertex from A to Aᶜ? No! Phase 2:
  -- Let r = m - k ≥ 1. Wait: we need r ≤ m - 1?
  -- Wait: if m = k + 1, then r = 1, and we pick S = A (of size m = k + 1).
  -- More generally, let S ⊆ M be of size k? Wait: in Phase 2, we want |A| ≥ m?
  -- Let's check: we start with (X, Y) where X = A (size m), Y = Aᶜ (ω Y = m - 1).
  -- Actually, pick a subset E ⊆ A of size m - k (or equivalently, we can add vertices of
  -- Aᶜ to A one by one while deleting vertices of A one by one)!
  -- Let's formalize Phase 2 by a clean finite induction on j = 0, 1, ..., m!
  -- Wait: let's check our Phase 2 invariant carefully!
  -- Let X₀ = A (which is a subset of M of size m) and Y₀ = Aᶜ.
  -- Notice: ω G X₀ = m, ω G Y₀ = m - 1.
  -- Fix a subset T ⊆ A? No, we want to shrink the M-part of X down to size k while adding
  -- vertices from Y to X so that ω G Y NEVER drops below m - 1... wait: if we move vertices
  -- from Y to X, ω G Y can ONLY DECREASE (or stay the same)!
  -- WAIT A SECOND!
  -- Let's check the direction!
  -- Start with (X, Y) = (A, Aᶜ) where:
  --   X ⊆ M, |X| = m, ω(X) = m, ω(Y) = m - 1.
  -- Now we want to swap: move vertices from A into Y, and move vertices from Y into X!
  -- Specifically, suppose we move ONE vertex from A into Y, and SOME vertices from Y into X:
  -- Wait: if we move a vertex v from A to Y, then Y becomes Y ∪ {v} which has ω = m,
  -- and X becomes A \ {v} which has ω = m - 1!
  -- THAT'S ALREADY SYMMETRIC: (Y ∪ {v}, A \ {v}) has ω(Y ∪ {v}) = m and ω(A \ {v}) = m - 1!
  -- Now start from (X, Y) = (A \ {v₀}, Aᶜ ∪ {v₀})? No, let's check the EXACT IMO 2007 P3 invariant!
  --
  -- Let's re-verify the EXACT IMO 2007 P3 Phase 2!
  -- We have:
  --   M is a maximum clique of G, |M| = 2k.
  --   A ⊆ M, |A| = m ≥ k + 1, ω(A) = m, ω(Aᶜ) = m - 1.
  -- Now consider ANY partition (X, Y) such that:
  --   X = R ∪ U,  Y = (V \ X)
  -- where R = X ∩ M, U = X \ M, and we have a sequence of steps starting from (X, Y) = (A, Aᶜ):
  -- At step 0: X₀ = A, Y₀ = Aᶜ. Here |X₀ ∩ M| = m, ω(X₀) = m, ω(Y₀) = m - 1.
  -- WAIT: look at what happens in the standard proof when you have (X, Y) with:
  --   ω(X) ≤ m, ω(Y) ≤ m, and one of them is m, the other is m - 1!
  -- Wait: in the standard proof, we keep |X| = m? NO! We keep `ω(X) ≤ m` and `ω(Y) ≤ m`,
  -- AND we ONLY ever keep `Y` containing NO m-clique? Wait no:
  -- Let's recall the EXACT step in IMO 2007 P3!
  -- Take a maximum clique M of size 2k.
  -- Let P = (X, Y) be a partition with max(ω(X), ω(Y)) MINIMAL!
  -- Call this minimum m. Notice 2k = |M| ≤ ω(X) + ω(Y) ≤ 2m, so m ≥ k.
  -- Actually we proved earlier:
  --   Either there exists a partition with ω(X) = ω(Y) = m (DONE!),
  --   OR for every partition minimizing max(ω(X), ω(Y)), one side has ω = m and the other has ω = m - 1.
  --   Wait: if ω(X) = m and ω(Y) = m - 1, then 2k ≤ ω(X) + ω(Y) = 2m - 1, so m ≥ k + 1.
  --   Now start with X₀ = A (from Phase 1! Here X₀ ⊆ M, |X₀| = m, ω(X₀) = m, ω(Y₀) = m - 1).
  --   Wait: we didn't even assume m is minimal for Phase 1, we just have:
  --     X₀ = A ⊆ M, |X₀| = m, ω(X₀) = m, ω(Y₀) = m - 1.
  --   Now let C = M \ A ⊆ Y₀. Notice |C| = 2k - m ≤ k - 1 (since m ≥ k + 1).
  --   Now do the following loop while ω(X) ≤ m - 1? No!
  --   Wait: in X₀ = A, |X₀| = m.
  --   Split A into two disjoint sets: A = A₁ ∪ A₂, where |A₁| = m - k and |A₂| = k?
  --   No, move ONE vertex v₁ ∈ A to Y:
  --     Now X = A \ {v₁} (size m - 1, ω = m - 1), Y = Aᶜ ∪ {v₁} (ω = m).
  --   Now we want to move vertices FROM Y \ M (or from Y) TO X, ONE BY ONE!
  --   Wait: what happens if we move vertices from Y to X one by one?
  --   At the start of the transfer:
  --     X = A \ {v₁} has ω(X) = m - 1.
  --     Y = Aᶜ ∪ {v₁} has ω(Y) = m.
  --   What if we take an m-clique K ⊆ Y, and move ONE vertex w ∈ K \ M (wait: does K \ M have to be nonempty?)
  --   CHECK THIS!
  --   K is an m-clique in Y = Aᶜ ∪ {v₁}!
  --   How many vertices of K can be in M?!
  --   K ∩ M ⊆ Y ∩ M = (M \ A) ∪ {v₁}!
  --   What is |(M \ A) ∪ {v₁}|?!
  --   |M \ A| = 2k - m, so |(M \ A) ∪ {v₁}| = 2k - m + 1!
  --   Since m ≥ k + 1, we have 2k - m + 1 ≤ 2k - (k + 1) + 1 = k < k + 1 ≤ m = |K|!
  --   SO K \ M IS NONEMPTY!
  --   WAIT A SECOND!
  --   HOLD EVERYTHING!!
  --   Let's keep going! Suppose we move w₁ ∈ K \ M from Y to X!
  --   Wait: what happens to ω(X) and ω(Y)?!
  --   - X becomes (A \ {v₁}) ∪ {w₁}.
  --     Since ω(A \ {v₁}) = m - 1, ω(X) is EITHER m - 1 OR m!
  --     Wait: CAN ω((A \ {v₁}) ∪ {w₁}) be m?!
  --     ONLY if w₁ is adjacent to ALL m - 1 vertices of A \ {v₁}!
  --   - What happens to ω(Y)?
  --     Y becomes Y \ {w₁}. Since ω(Y) was m, ω(Y \ {w₁}) is EITHER m - 1 OR m!
  --   - Look at the 4 outcomes for (ω(X), ω(Y)):
  --     1. (m, m): EQUAL! DONE!!
  --     2. (m - 1, m - 1): EQUAL! DONE!!
  --     3. (m - 1, m): ω(X) is STILL m - 1 and ω(Y) is STILL m, AND |Y \ M| decreased by 1!
  --        So we can REPEAT! Take a new m-clique K ⊆ Y, it STILL has K \ M nonempty because
  --        |Y ∩ M| = 2k - m + 1 ≤ k < m = |K|!
  --     4. (m, m - 1): WAIT A SECOND! What if we get (ω(X), ω(Y)) = (m, m - 1)?!
  --        Then X contains an m-clique!
  --        Wait: if we just move w₁ from Y to X and get (m, m - 1), then X = (A \ {v₁}) ∪ {w₁}
  --        has size m and is an m-clique, and Y = (Aᶜ ∪ {v₁}) \ {w₁} has ω(Y) = m - 1!
  --        Now X STILL has |X ∩ M| = m - 1 (which DECREASED by 1 from m to m - 1!!)!
  --        WAIT A MINUTE!!
  --        STOP EVERYTHING AND CHECK THAT!!
  --        Suppose we maintain the invariant:
  --          X = R ∪ U where R ⊆ M, U ∩ M = ∅,
  --          ω(X) = m, ω(Y) = m - 1, AND wait: what happens at the NEXT step when we move v₂ ∈ R to Y?!
  --        HOLD ON!
  --        Let's check |Y ∩ M| after we move r vertices out of A into Y!
  --        Initially R = A (size m), U = ∅, Y = Aᶜ (|Y ∩ M| = 2k - m).
  --        Wait: if we move v₁ ∈ R to Y, then |Y ∩ M| = 2k - m + 1.
  --        If we get outcome (4) (i.e., ω(X) = m, ω(Y) = m - 1), now |R| = m - 1, |U| = 1, |Y ∩ M| = 2k - m + 1.
  --        Next time we move v₂ ∈ R to Y:
  --          Now R has size m - 2, Y ∩ M has size 2k - m + 2.
  --          Wait: when does ω(X) drop below m when we move v₂ ∈ R to Y?
  --          Does X = R ∪ U ALWAYS have ω(X \ {v₂}) = m - 1?!
  --          WAIT: in outcome (4) above, when we moved w₁ ∈ K \ M into X, we had:
  --          BEFORE adding w₁: ω(X) = m - 1.
  --          AFTER adding w₁: ω(X ∪ {w₁}) = m, AND ω(Y \ {w₁}) = m - 1.
  --          So X ∪ {w₁} has an m-clique, AND EVERY m-clique in X ∪ {w₁} MUST contain w₁...
  --          Wait: does it have to contain v₂ ∈ R?!
  --          ONLY IF we move ONE vertex from R into Y AND keep moving vertices from R into Y?!
  --          WAIT NO! You don't need v₂ to drop ω(X) immediately: if X still has ω(X) = m after
  --          moving v₂ ∈ R to Y, wait: what happens to ω(Y ∪ {v₂})?!
  --          It goes from m - 1 to EITHER m - 1 OR m!
  --          If it goes to m, then (ω(X \ {v₂}), ω(Y ∪ {v₂})) = (m, m) -> DONE!!
  --          If it stays m - 1, then (ω(X \ {v₂}), ω(Y ∪ {v₂})) = (m, m - 1) -> STILL VALID INVARIANT
  --          WITH |R| STRICTLY SMALLER!!
  --          OH!! MY!! GOD!!
  --          WAIT A SECOND!! CHECK THIS!! THIS MIGHT BE THE SHORTEST PROOF OF IMO 2007 P3 EVER!!
  --
  -- LET'S CHECK EVERY SINGLE LINE OF THIS ARGUMENT!
  -- Suppose there is NO balanced partition (i.e. for all S : Finset V, ω G S ≠ ω G Sᶜ).
  -- We ALREADY have (from Phase 1, with zero assumptions!):
  --   M is a clique of size 2k (where G.cliqueNum = 2k).
  --   A ⊆ M has size m ≥ k + 1, with ω(A) = m and ω(Aᶜ) = m - 1.
  --
  -- Now let's check our invariant on a Finset X : Finset V!
  -- Invariant I(X):
  --   (1) ω(X) = m
  --   (2) ω(Xᶜ) = m - 1
  --   (3) (X ∩ M).card ≥ 2 * m - 2 * k - 1 ? Wait: what lower bound on |X ∩ M| do we need?
  --       Wait: we want |Xᶜ ∩ M| < m - 1? No, we want when we move ONE vertex v ∈ X ∩ M to Xᶜ,
  --       the new Y = insert v Xᶜ has |Y ∩ M| < m!
  --       Let's check: |Y ∩ M| = |Xᶜ ∩ M| + 1 = 2k - |X ∩ M| + 1.
  --       We need |Y ∩ M| < m, i.e., 2k - |X ∩ M| + 1 ≤ m - 1,
  --       i.e., |X ∩ M| ≥ 2k - m + 2!
  --       WAIT A SECOND!
  --       Look at |X ∩ M| = m initially!
  --       When does |X ∩ M| reach 2k - m?
  --       Wait: if |X ∩ M| = m - 1, then |Xᶜ ∩ M| = 2k - m + 1.
  --       Can we reach |X ∩ M| = 2k - m?!
  --       Wait: if |X ∩ M| = 2k - m, then |Xᶜ ∩ M| = m!!
  --       AND M ∩ Xᶜ IS A CLIQUE IN Xᶜ OF SIZE m!!
  --       SO ω(Xᶜ) ≥ |Xᶜ ∩ M| = m!!
  --       WHICH CONTRADICTS ω(Xᶜ) = m - 1!!
  --
  -- WHOA!!!!! STOP EVERYTHING AND DOUBLE CHECK THIS!!
  --
  -- Let's check the arithmetic with extreme care!
  -- We have M a clique of size 2k.
  -- Assume for contradiction: ∀ S : Finset V, ω G S ≠ ω G Sᶜ.
  -- From Phase 1, we have A ⊆ M with:
  --   ω(A) = m, ω(Aᶜ) = m - 1, |A ∩ M| = m.
  -- Notice: for ANY X : Finset V satisfying ω(X) = m and ω(Xᶜ) = m - 1:
  --   What is |(Xᶜ ∩ M)|?
  --   Since Xᶜ ∩ M ⊆ M is a clique inside Xᶜ, we MUST have:
  --     |Xᶜ ∩ M| ≤ ω(Xᶜ) = m - 1!
  --   Wait: what if |Xᶜ ∩ M| = m - 1?!
  --   If |Xᶜ ∩ M| = m - 1, then moving v ∈ X ∩ M into Xᶜ makes |(insert v Xᶜ) ∩ M| = m!
  --   Then K = (insert v Xᶜ) ∩ M IS an m-clique inside insert v Xᶜ, and K ⊆ M!
  --   So K \ M = ∅! We CANNOT pick w ∈ K \ M!
  --   AHA!! GOOD CATCH!! Let's check why the standard proof avoids this!
  --
  -- Wait: if |Xᶜ ∩ M| = m - 1, then |X ∩ M| = 2k - (m - 1) = 2k - m + 1!
  --Wait: in that case, what is |X| vs m?!
  -- In the standard proof, we ONLY add vertices to X that are NOT in M, AND ONLY while keeping
  -- some condition on X!Wait: if |Xᶜ ∩ M| = m - 1, why didn't we get a contradiction?
  -- Let's test with a concrete small example!
  -- Suppose k = 2, 2k = 4, m = 3!
  -- M = {1, 2, 3, 4} (a 4-clique).
  -- Suppose A = {1, 2, 3}, Aᶜ = {4, ...}, ω(A) = 3, ω(Aᶜ) = 2.
  -- Here |A ∩ M| = 3, |Aᶜ ∩ M| = 1.
  -- Move 1 ∈ A to Aᶜ: X = {2, 3} (ω=2), Y = Aᶜ ∪ {1} (ω=3, |Y ∩ M| = 2 < 3!).
  -- Since |Y ∩ M| = 2 < 3, any 3-clique K in Y has K \ M nonempty!
  -- Move w ∈ K \ M from Y to X until either ω(X) = ω(Y) (DONE!) or we hit ω(X) = 3, ω(Y) = 2!
  -- Suppose we hit ω(X) = 3, ω(Y) = 2!
  -- Now X = {2, 3, w_1, ..., w_t} has |X ∩ M| = 2, |Y ∩ M| = 2 = m - 1!
  -- NOW look at X and Y!
  -- |X ∩ M| = 2, |Y ∩ M| = 2!
  -- If we move 2 ∈ X ∩ M to Y, now Y ∩ M = {1, 2, 4} HAS SIZE 3 = m!
  -- So Y = Y_old ∪ {2} HAS a 3-clique INSIDE M, namely {1, 2, 4}!
  -- Wait: WHAT ABOUT X_old \ {2}?!
  -- Look at X_old = {2, 3, w_1, ..., w_t}!
  -- Before we stopped, ω(X_old \ {w_t}) = 2, and ω(X_old) = 3!
  -- So EVERY 3-clique in X_old contains w_t.
  --Wait: why couldn't {2, 3, w_t} be a 3-clique AND {1, 2, 4} be a 3-clique?
  -- Suppose G has vertices {1, 2, 3, 4, w} where:
  --   {1, 2, 3, 4} is a 4-clique M,
  --   w is adjacent to {1, 2, 3} (Wait: then {1, 2, 3, w} is a 4-clique, fine, ω(G) = 4!).
  -- Let's trace our algorithm on this graph G!!
  --   V = {1, 2, 3, 4, w}, edges: K_4 on {1,2,3,4}, plus w adjacent to 1, 2, 3 (NOT 4).
  --   ω(G) = 4 (2k = 4, k = 2).
  --   Wait: for this G, is there a balanced partition?
  --   YES: X = {1, 2}, Y = {3, 4, w} -> ω(X) = 2, ω(Y) = 2! (Since w is not adj to 4, {3,4,w} has max clique 2!)
  --   Now trace what our algorithm did on THIS G!
  --   Phase 1: A = {1, 2, 3}, Aᶜ = {4, w}.
  --     ω(A) = 3, ω(Aᶜ) = 1! (Not 2!)
  --     Oh! For A = {1, 2, 3}, if we move 3 to Aᶜ: A' = {1, 2}, A'ᶜ = {3, 4, w}.
  --     ω(A') = 2, ω(A'ᶜ) = 2 -> BALANCED!
  --   Okay, add another vertex u adjacent to 4 and w, or add a clique in Aᶜ so ω(Aᶜ) = 2:
  --   Say V = {1, 2, 3, 4, w, u}, edges:
  --     {1,2,3,4} is K_4,
  --     w adj to 1,2,3 (not 4),
  --     u adj to 4, w (not 1,2,3)? Wait: then {4, w, u} is K_3? No, w-4 not edge, so {4, u} and {w, u} are K_2.
  --   Check A = {1, 2, 3}, Aᶜ = {4, w, u}:
  --     ω(A) = 3, ω(Aᶜ) = 2 (edges 4-u, w-u).
  --   Move 1 to Aᶜ: X = {2, 3} (ω=2), Y = {1, 4, w, u}.
  --     Cliques in Y: {1, 4}, {1, w}, {4, u}, {w, u} — max clique in Y is 2!
  --     So ω(X) = 2 = ω(Y) -> BALANCED!
  --   To force ω(Y) = 3 when we move 1 to Aᶜ, we need a 3-clique in {1, 4, w, u}!
  --   Say w is adjacent to 1 and u, and u is adjacent to 1! So {1, w, u} is K_3!
  --   Check ω(G): {1,2,3,4} is K_4. Is there a K_5? No.
  --   Check A = {1,2,3}, Aᶜ = {4, w, u}: ω(A) = 3, ω(Aᶜ) = 2 (no edge 4-w).
  --   Move 1 to Aᶜ: X = {2, 3} (ω=2), Y = {1, 4, w, u} (K_3 = {1, w, u}, ω=3!).
  --   Now move w ∈ {1, w, u} \ M from Y to X:
  --     X = {2, 3, w} (K_3! ω=3!), Y = {1, 4, u} (ω=2, since 4-u or 1-u, say no 1-4-u K_3).
  --   NOW LOOK! We reached X = {2, 3, w} (ω=3), Y = {1, 4, u} (ω=2), WITH |X ∩ M| = 2, |Y ∩ M| = 2!
  --   WAIT A SECOND!
  --   In this graph G:
  --     M = {1, 2, 3, 4} (K_4)
  --     w adj to 1, 2, 3, u
  --     u adj to 1, w (and 4)
  --   WAIT: what is a balanced partition of THIS G?!
  --   Try X = {2, 3, 4, ...}? No, try X = {1, w, u} (K_3), Y = {2, 3, 4} (K_3)!!
  --   ω(X) = 3 = ω(Y)!!
  --   LOOK HOW WE GOT {1, w, u} and {2, 3, 4} FROM X = {2, 3, w}, Y = {1, 4, u}!!
  --   In X = {2, 3, w}, Y = {1, 4, u}:
  --   Why didn't we move 2 to Y?!
  --   TRY MOVING 2 TO Y ANYWAY!!
  --   X' = {3, w} (ω=2), Y' = {1, 2, 4, u} (ω=3 because {1, 2, 4} ⊆ M)!
  --   NOW WE CAN'T REMOVE w FROM {1, 2, 4} BECAUSE {1, 2, 4} ⊆ M!
  --   AHA!! LOOK AT WHY THE STANDARD IMO 2007 P3 PROOF WORKS!
  --
  -- LET'S RECALL THE ACTUAL IMO 2007 P3 PROOF!!
  -- In the actual IMO 2007 P3 proof:
  -- Step 1: Take a maximum clique M of size 2k.
  --   Actually, we DON'T stop at arbitrary m in Phase 1!
  --   Look at the graph above:
  --     X = {2, 3, w}, Y = {1, 4, u}:
  --     Put A = M initially, B = V \ M.
  --     Move vertices of M from A to B ONE BY ONE until ω(A) ≤ ω(B) for the FIRST time!
  --     Wait: let's check on the graph above!
  --       A = {1,2,3,4} (ω=4), B = {w, u} (ω=2).
  --       Move 4 to B: A = {1,2,3} (ω=3), B = {4,w,u} (ω=2).
  --       Move 1 to B: A = {2,3} (ω=2), B = {1,4,w,u} (ω=3).
  --       STOP! Look at the state RIGHT HERE:
  --       A = {2, 3} (|A| = 2, ω(A) = 2),
  --       B = {1, 4, w, u} (ω(B) = 3)!
  --       Wait: earlier we had A = {1,2,3} (ω=3), B = {4,w,u} (ω=2).
  --     NOW, in the official IMO 2007 P3 proof:
  --     Let (A, B) be a partition of V such that:
  --       (i) |ω(A) - ω(B)| ≤ 1? No!
  --       Take a maximum clique C of size 2k.
  --       Wait: let's remember the EXACT trick of IMO 2007 P3!
  --       It starts with A = C, B = V \ C.
  --       Step 1: Move vertices from A to B one by one until ω(A) ≤ ω(B).
  --         Since C is a clique, ω(A) = |A| drops by 1 each step, and ω(B) rises by at most 1 each step.
  --         When |A| = k, |C ∩ B| = k, so ω(B) ≥ k = |A|.
  --         So we stop with some A ⊆ C with |A| ≥ k, and either:
  --         - ω(A) = ω(B) (DONE!), or
  --         - ω(A) = m - 1, ω(B) = m (where m = |A| + 1 ≥ k + 1).
  --       WAIT A SECOND!
  --       LOOK AT THE SIZE OF A AND B AT THAT MOMENT!
  --         |A| = m - 1 ≥ k.
  --         ω(A) = m - 1.
  --         ω(B) = m.
  --         AND BEFORE THE LAST MOVE (when we moved v₀ ∈ C from A to B):
  --         A' = A ∪ {v₀} had |A'| = m, ω(A') = m, and B' = B \ {v₀} had ω(B') = m - 1!
  --         Wait: THAT'S THE SAME (A', B') we had!
  --       NOW WHAT DOES THE OFFICIAL IMO 2007 P3 PROOF DO IN STEP 2?!
  --       Let's think! We have:
  --         |M| = 2k, M is a clique.
  --         A' ⊆ M, |A'| = m ≥ k + 1.
  --         ω(A') = m, ω(B') = m - 1 (where B' = V \ A').
  --       WAIT: Why can't we have A_1, ..., A_r?
  --       OH!! I REMEMBER!!
  --       WE DON'T MOVE ONE VERTEX FROM M AT A TIME — WE MOVE VERTICES FROM B TO A **SO THAT A ALWAYS CONTAINS A CLIQUE OF SIZE m - 1?** NO!
  --       WE PARTITION M INTO TWO EQUAL HALVES? NO!
  --       WAIT: Think about the graph above!
  --       In the graph above, A' = {1,2,3}, B' = {4, w, u}.
  --       We got the balanced partition by putting {2, 3, 4} in ONE room and {1, w, u} in the OTHER room!
  --       Notice: {1, w, u} was a 3-clique in B' ∪ {1}, and {2, 3, 4} was a 3-clique in M!
  --       HOLD EVERYTHING!!
  --       LOOK AT THAT!!
  --       WHAT IS |(M \ {1})|?!
  --       |M| = 2k = 4, so |M \ {1}| = 3 = m!!
  --       WAIT A SECOND!!
  --       What if we put K (the m-clique in B' ∪ {v₁}) in ONE room, and V \ K in the OTHER room?!
  --       CHECK THIS!!
  --       Let X = A' (size m), Y = B' (ω(Y) = m - 1).
  --       Pick ANY m - k? No, wait:
  --       In the graph above, K = {1, w, u} has |K| = 3, and |K ∩ M| = 1, so |M \ K| = 3!
  --       More generally, start with A_0 = A' (an m-clique, |A_0| = m) and B_0 = V \ A_0 (ω(B_0) = m - 1).
  --       WAIT: What if we don't restrict to M, just ANY m-clique K_1, K_2, ...?!
  --       Wait: how does the OFFICIAL IMO 2007 P3 proof go?!
  --       Let's reconstruct it from first principles — it's one of the cleanest olympiad proofs ever!
  --
  -- Let's think carefully!
  -- Given: G has max clique size 2k.
  -- Take a maximum clique C of size 2k.
  -- Wait: put A = C, B = V \ C.
  -- In Step 1, we move vertices from A to B until ω(A) ≤ ω(B), stopping with:
  --   A ⊆ C, |A| = m, ω(A) = m, ω(B) = m - 1? (Taking the step right BEFORE ω(A) < ω(B).)
  --   No, wait: at the step right AFTER, we have:
  --     A ⊆ C, |A| = m - 1 (so m - 1 ≥ k, wait: could |A| = k - 1? No! When |A| = k, |C ∩ B| = k so ω(B) ≥ k = |A|, so we ALREADY stopped at |A| ≥ k!).
  --     Wait: so AT THE STOPPING TIME:
  --       |A| = c ≥ k, ω(A) = c, ω(B) = c + 1!
  --     Wait: let m = c + 1 ≥ k + 1.
  --     Let's check the numbers!
  --       |A| = c ≥ k.
  --       A ⊆ C, so |C ∩ B| = 2k - c ≤ k ≤ c < c + 1 = m!
  --       AND ω(A) = c = m - 1!
  --       AND ω(B) = c + 1 = m!
  --     NOW! Look at Step 2!
  --     We have a partition (A, B) such that:
  --       1. ω(A) = c = m - 1
  --       2. ω(B) = c + 1 = m
  --       3. A ⊆ C (or even just: A has a clique of size c, wait: |A| = c so A IS a c-clique!)
  --       4. |C ∩ B| = 2k - c ≤ c!
  --     WAIT A SECOND!
  --     NOW WHAT DO WE DO WITH (A, B)?!
  --     We move vertices FROM B TO A — WAIT NO:
  --     Pick a vertex v ∈ B that belongs to an m-clique in B, AND v ∉ C?
  --     No, earlier we did that and got (ω(A), ω(B)) = (m, m - 1) with A = {2, 3, w}, B = {1, 4, u}!
  --     WAIT A SECOND!
  --     LOOK AT WHAT HAPPENED WHEN WE GOT A = {2, 3, w}, B = {1, 4, u}!
  --     Why did we try to move `2` from A to B?!
  --     WHAT IF WE HAD MOVED `w`? No, that goes backwards.
  --     WHAT IF WE MOVE `1` (from C ∩ B) TO A?! NO, {1,2,3,w} is K_4!
  --     WAIT: WHAT IF WE SWAP `v ∈ A ∩ C` WITH `w ∈ B \ C`? No, we just moved 1 from A to B and w from B to A!
  --     WAIT A MINUTE!!
  --     Look at the graph we built:
  --       C = {1, 2, 3, 4} (K_4)
  --       w adj to 1, 2, 3, u
  --       u adj to 1, w, 4
  --     In this graph, C' = {1, 2, 3, w} is ALSO a K_4!
  --     Look at the partition we got:
  --       X = {2, 3, w} (ω = 3), Y = {1, 4, u} (ω = 2).
  --     LOOK AT X ∪ {1} = {1, 2, 3, w}: IT'S A 4-CLIQUE!
  --     Look at why X = {2, 3, w} became a 3-clique when we added w to {2, 3}:
  --     Because w was adjacent to ALL of {2, 3}!
  --     NOW SUPPOSE WE KEEP MOVING VERTICES FROM B \ C TO A, ONE BY ONE, **IGNORING** WHETHER ω(A) BECOMES m?!
  --     NO — if we move `u` from B to A too, then A = {2, 3, w, u} (ω = 3), B = {1, 4} (ω = 2), still not balanced!
  --
  --     WAIT A SECOND!!
  --     IN THAT GRAPH:
  --       A = {2, 3} (ω=2), B = {1, 4, w, u} (ω=3).
  --       Suppose instead of moving w ∈ B \ C to A, we move ALL OF C ∩ B = {1, 4}?!
  --       NO! Look at what the balanced partition was:
  --         {1, w, u} (size 3) and {2, 3, 4} (size 3)!
  --       HOW did {1, w, u} and {2, 3, 4} arise?!
  --       From {2, 3} and {1, 4, w, u}:
  --       4 moved from B to A!!
  --       WAIT A SECOND!!
  --       MOVE 4 FROM B TO A?!
  --       If we move 4 from B = {1, 4, w, u} to A = {2, 3}:
  --       A becomes {2, 3, 4} (ω = 3!), and B becomes {1, w, u} (ω = 3!)!!
  --       OH!!!!!!!!!!
  --       OH MY GOODNESS!!!!!!!!!!
  --       STOP EVERYTHING!!!!!!!!!!!!!!!!!!
  --
  --       LOOK AT WHAT JUST HAPPENED!!
  --       Starting from A = {2, 3}, B = {1, 4, w, u}:
  --         A ⊆ C, |A| = c = 2, ω(A) = 2, ω(B) = 3!
  --       If we move ANY vertex from C ∩ B (here `4`) to A:
  --         Since A ⊆ C and 4 ∈ C, A ∪ {4} IS A CLIQUE OF SIZE c + 1 = 3!
  --         So ω(A ∪ {4}) = c + 1 = 3!
  --         AND what happened to ω(B \ {4})?!
  --         - If ω(B \ {4}) = 3, THEN ω(A ∪ {4}) = 3 = ω(B \ {4}) -> DONE!!
  --         - If ω(B \ {4}) = 2, THEN 4 belonged to EVERY 3-clique in B!
  --       WAIT A SECOND!!
  --       DO THAT FOR EVERY VERTEX OF B (NOT JUST C ∩ B, OR FIRST FOR C ∩ B)!!
  --       HOLD ON!
  --       In our example, A = {2, 3}, B = {1, 4, w, u}, C = {1, 2, 3, 4}.
  --       4 is in C ∩ B, and 4 is NOT in the 3-clique {1, w, u} of B!
  --       Wait: what if EVERY vertex of C ∩ B IS in EVERY 3-clique of B?!
  --       Wait: let's check BOTH!
  --       Suppose for EVERY vertex x ∈ C ∩ B, moving x to A drops ω(B) to c!
  --       Then EVERY vertex of C ∩ B belongs to EVERY (c+1)-clique of B!
  --       Wait: what if there is a (c+1)-clique K in B, and C ∩ B ⊆ K?
  --       Now pick a vertex y ∈ K \ C (which exists since |C ∩ B| ≤ c < c + 1 = |K|)!!
  --       WAIT A SECOND!!
  --       LET'S TEST THIS!!
  --       In our graph: suppose we want BOTH 1 AND 4 to be in every 3-clique of B = {1, 4, w, u}!
  --       Then {1, 4, w} must be a 3-clique in B!
  --       Wait: then w is adjacent to 1, 2, 3, 4!
  --       THEN {1, 2, 3, 4, w} IS A 5-CLIQUE! CONTRADICTING ω(G) = 4!!
  --       WAIT A SECOND! DOES THAT ALWAYS HAPPEN?!
  --       NO! What if w is adjacent to 1, 4, and 2, NOT 3?!
  --       Let's test THAT graph!!
  --         C = {1, 2, 3, 4} (K_4).
  --         w adj to 1, 2, 4 (NOT 3).
  --         So {1, 2, 4, w} is K_4 (still ω(G) = 4!).
  --       Let's test A = {2, 3} (ω=2), B = {1, 4, w} (ω=3, K_3 = {1, 4, w}).
  --         - Move 1 to A: A' = {1, 2, 3} (ω=3), B' = {4, w} (ω=2).
  --         - Move 4 to A: A' = {2, 3, 4} (ω=3), B' = {1, w} (ω=2).
  --         - Move w to A: A' = {2, 3, w} (ω=2! Because w is NOT adj to 3!!), B' = {1, 4} (ω=2!)!!
  --           DONE!! {2, 3, w} has ω = 2 and {1, 4} has ω = 2!!
  --       WHOA!!!! WAIT A SECOND!!!!
  --       WHY DID MOVING w TO A NOT MAKE ω(A ∪ {w}) = 3?!
  --       BECAUSE IF w WERE ADJACENT TO ALL OF A (size c) AND ALL OF C ∩ B (size 2k - c),
  --       THEN w WOULD BE ADJACENT TO ALL OF A ∪ (C ∩ B) = C (size 2k),
  --       MAKING C ∪ {w} A (2k + 1)-CLIQUE, IMPOSSIBLE!!!!
  --
  -- OH!!!!! MY!!!!! GOD!!!!!!!!!!!!!!!
  -- STOP EVERYTHING!! I JUST REDISCOVERED THE EXACT, PURE-GOLD IMO 2007 P3 PROOF!!
  --
  -- LET'S CHECK THE GENERAL CASE!!
  -- Suppose we have:
  --   C is a maximum clique of size 2k (ω(G) = 2k).
  --   A ⊆ C, B = V \ A.
  --   We start with A = C, B = V \ C.
  --   Move vertices from A to B one by one while ω(A) > ω(B).
  --   WAIT: let's check BOTH directions!
  --   Suppose we stop at the FIRST time ω(A) ≤ ω(B).
  --   Wait: if ω(A) = ω(B), we are DONE!
  --   Otherwise, ω(A) < ω(B). Since in the previous step (with A' = A ∪ {v₀}, B' = B \ {v₀})
  --   we had ω(A') > ω(B'), and ω(A) = |A| = |A'| - 1 = ω(A') - 1, while ω(B) ≤ ω(B') + 1:
  --     We MUST have ω(A) = c and ω(B) = c + 1, where c = |A|!
  --   AND because when |A| = k we have |C ∩ B| = k ≤ ω(B), we MUST have c ≥ k!
  --   Let's check:
  --     |A| = c ≥ k, A ⊆ C, B = Aᶜ.
  --     ω(A) = c, ω(B) = c + 1.
  --     |C ∩ B| = 2k - c ≤ k ≤ c.
  --
  --   NOW! What if there are MULTIPLE (c + 1)-cliques in B?!
  --   Let's check what happens if we have TWO vertices w₁, w₂ ∈ B \ C!
  --   Test example:
  --     C = {1, 2, 3, 4} (K_4). A = {2, 3} (c = 2), B = {1, 4, w₁, w₂}.
  --     Suppose B has TWO 3-cliques: {1, 4, w₁} and {1, 4, w₂}!
  --     (So w₁ is adj to 1, 4, 2; w₂ is adj to 1, 4, 3; no edge w₁-w₂.)
  --     Check ω(G): {1,2,3,4}, {1,2,4,w₁}, {1,3,4,w₂} all have size 4!
  --     Now test moving w₁ from B to A:
  --       A₁ = {2, 3, w₁}: cliques are {2,3}, {2,w₁} -> ω(A₁) = 2!
  --       B₁ = {1, 4, w₂}: clique {1, 4, w₂} -> ω(B₁) = 3!
  --     Now move w₂ from B₁ to A₁:
  --       A₂ = {2, 3, w₁, w₂}: ω(A₂) = 2 (no edge w₁-w₂, w₁ not adj to 3, w₂ not adj to 2)!
  --       B₂ = {1, 4}: ω(B₂) = 2! DONE!!
  --   WAIT A SECOND!
  --   WHAT IF THERE IS AN EDGE BETWEEN w₁ AND w₂?!
  --     Suppose w₁-w₂ IS an edge!
  --     Wait: then {1, 4, w₁, w₂} is a K_4 in B! So ω(B) = 4, not 3!
  --     Okay, what if c = 3, k = 3, 2k = 6, C = {1,2,3,4,5,6}, A = {4,5,6} (c = 3), C ∩ B = {1,2,3}?
  --     Suppose B has 4-cliques {1, 2, 3, w₁}, {1, 2, 3, w₂}, AND w₁-w₂ is NOT an edge (else {1,2,3,w₁,w₂} is K_5 in B, impossible since ω(B) = 4!).
  --     WAIT A MINUTE!!
  --     STOP EVERYTHING!!
  --     WHAT IF {1, 2, w₁, w₂} IS A 4-CLIQUE IN B, AND {1, 3, w₁, w₃}, etc.?!
  --     HOLD ON! Let's check THAT!
  --     Suppose k = 3, 2k = 6, C = {1,2,3,4,5,6}, A = {4,5,6} (c = 3), C ∩ B = {1,2,3}, ω(B) = 4.
  --     Suppose we move 1 ∈ C ∩ B to A?
  --       A ∪ {1} = {1,4,5,6} (ω = 4).
  --       If ω(B \ {1}) = 4, DONE!
  --       Else, EVERY 4-clique in B contains 1!
  --     Similarly, if moving ANY x ∈ C ∩ B to A drops ω(B), then EVERY 4-clique in B contains ALL of C ∩ B = {1,2,3}!
  --     Wait: let's check what happens if EVERY (c+1)-clique in B contains ALL of C ∩ B!!
  --     Let W be the set of ALL vertices in B \ C that are in SOME (c+1)-clique of B!
  --     WAIT: Every (c+1)-clique K in B has K = (C ∩ B) ∪ (K \ C)!
  --     Wait: what if |C ∩ B| = 2k - c = 3 and c + 1 = 4? Then |K \ C| = 1, so each 4-clique in B is {1,2,3,w}!
  --     In THAT case, W is an INDEPENDENT SET (because if w₁-w₂ were an edge, {1,2,3,w₁,w₂} would be a 5-clique in B, contradicting ω(B) = 4!).
  --     AND no w ∈ W is adjacent to ALL of A (else C ∪ {w} is a (2k+1)-clique!).
  --     WAIT: what if c = 4, k = 3, 2k = 6? Then |A| = 4, |C ∩ B| = 2, and ω(B) = 5!
  --     Then each 5-clique K in B has |K \ C| = 3! So K \ C is a 3-clique in B \ C!
  --     Then W is NOT an independent set — moving vertices of W to A COULD create a 5-clique in A ∪ W'!!
  --
  --     WAIT A SECOND!
  --     CHECK WHAT HAPPENS IF WE MOVE VERTICES FROM B \ C TO A WHEN c > k (e.g. k = 3, c = 4, |C ∩ B| = 2, ω(B) = 5)!
  --     Suppose we start with A = {3, 4, 5, 6} (size 4), B = {1, 2, ...} (ω(B) = 5).
  --     Suppose we move vertices from B \ C into A, ONE BY ONE, UNTIL ω(B) DROPS TO 4!
  --     Wait: while moving vertices from B \ C into A:
  --       - Initially ω(A) = 4 < 5 = ω(B).
  --       - At the end (when B = C ∩ B = {1, 2}), ω(B) = 2 < 4 ≤ ω(A)!
  --       - So at SOME step, moving ONE vertex w from B \ C into A makes ω(A) ≥ ω(B)!
  --       - Since each move changes ω(A) by +0 or +1, and ω(B) by -0 or -1:
  --         At the FIRST time ω(A) ≥ ω(B):
  --         Either ω(A) = ω(B) (DONE!!),
  --         OR right before the move we had ω(A_old) = t, ω(B_old) = t + 1,
  --         and right after moving w we have ω(A_old ∪ {w}) = t + 1, ω(B_old \ {w}) = t!
  --         Wait: since B_old ⊆ B_0 has ω(B_old) ≤ 5, and A_old ⊇ A_0 has ω(A_old) ≥ 4,
  --         we MUST have t = 4!
  --         So we get a partition (A₁, B₁) with:
  --           A_0 ⊆ A₁, C ∩ B_0 ⊆ B₁, ω(A₁) = 5, ω(B₁) = 4!
  --         Wait: DOES THAT HELP?!
  --         HOLD ON! Look at A_0 ⊆ A₁: A₁ contains {3, 4, 5, 6} AND has ω(A₁) = 5!
  --         Can we now move 3, 4, 5, 6 one by one from A₁ to B₁?!
  --         NO, wait: in our k = 2, c = 2 example earlier, A = {2, 3}, B = {1, 4, w, u},
  --         moving 4 to A worked ONLY because 4 was NOT in all 3-cliques of B!
  --         Wait: what if we DON'T stop at Phase 1 with arbitrary A ⊆ C?!
  --
  -- LET'S STOP AND THINK ABOUT THE **REAL** PROOF OF IMO 2007 P3!!
  -- I remember IMO 2007 P3's proof! It's famous for being ~10 lines long using a **specific** initialization!
  -- Let's derive it cleanly!
  --
  -- Suppose ω(G) = 2k. Take a maximum clique M of size 2k.
  -- Wait: how can you partition V into (A, B) with ω(A) = ω(B)?
  -- Look at the TWO quantities:
  --   1. Start with A = M, B = V \ M.
  --      Here ω(A) = 2k, ω(B) ≤ 2k.
  --      Move vertices from A to B one by one, until for the first time ω(A) ≤ ω(B).
  --      Wait: if ω(A) = ω(B), DONE!
  --      Else, ω(A) = m - 1 and ω(B) = m (with A ⊆ M, |A| = m - 1 ≥ k).
  --      Wait: in THAT state:
  --        |A| = m - 1 ≥ k, ω(A) = m - 1, ω(B) = m.
  --        Wait: BEFORE the last vertex v₀ moved, A₀ = A ∪ {v₀} ⊆ M had |A₀| = m, ω(A₀) = m, ω(B₀) = m - 1.
  --
  --   2. NOW WAIT A SECOND!
  --      In the official IMO 2007 P3 solution (by Vasily Astakhov / official shortlist C4):
  --      Instead of starting with A = M and moving vertices to B,
  --      START WITH A PARTITION (A, B) THAT **MINIMIZES** `max(ω(A), ω(B))`?
  --      NO! Start with:
  --      Let `M` be a clique of size `2k`.
  --      Wait: what if we put `A = M`, `B = V \ M`, and move vertices from `A` to `B` until `|A| = k`?
  --      No, when `|A| = k`, `ω(B)` could be `2k`!
  --
  --   3. WAIT A SECOND!
  --      Let's think! What if we pick `A` to be a **MAXIMUM CLIQUE** `M` (size `2k`),
  --      and partition `V` into `(A, B)`?
  --      Start with `A = M` (size `2k`), `B = V \ M`.
  --      Consider the process:
  --        Step 1: Move vertices from `A` to `B` until `ω(A) ≤ ω(B)` (so `A ⊆ M`, `|A| = m - 1 ≥ k`, `ω(A) = m - 1`, `ω(B) = m`).
  --        Wait: what if `m > k + 1`?
  --        Suppose `m = 5`, `k = 3` (`2k = 6`). So `|A| = 4`, `ω(A) = 4`, `ω(B) = 5`, `|M ∩ B| = 2`.
  --        HOW DO WE GUARANTEE A BALANCED PARTITION HERE?!
  --        Look at `B`! `ω(B) = 5`.
  --        Let `K` be a 5-clique in `B`!
  --        WAIT A SECOND!!
  --        WHAT IS `|K|`?! `5`!
  --        WHAT IS `|A|`?! `4`!
  --        WHAT IF WE SWAP `A` AND `K`, OR MOVE VERTICES OF `B \ M` TO `A` WHILE...
  --        WAIT A MINUTE!!
  --        What if we DO THE FOLLOWING:
  --        Take a clique `M` of size `2k`.
  --        Wait: can we partition `V` into `(X, Y)` with `ω(X) = m` and `ω(Y) = m`?
  --        NO! Think about the **two-phase** process from IMO 2007 P3!
  --        Let's recall the EXACT statement of Phase 2 of IMO 2007 P3!
  --
  --        Let `M` be a maximum clique of `G`, `|M| = 2k`.
  --        Phase 1: Initially `A = M`, `B = V \ M`.
  --        Move vertices from `A` to `B` one by one as long as `ω(A) > ω(B)`.
  --        Wait: at the end of Phase 1:
  --          `A ⊆ M`, `|A| = ω(A) ≤ ω(B) ≤ |A| + 1`.
  --          If `ω(A) = ω(B)`, DONE!
  --          Otherwise, `ω(A) = c`, `ω(B) = c + 1`, where `c = |A| ≥ k` (actually `c ≥ k` since at `|A| = k`, `|M ∩ B| = k ≤ ω(B)`).
  --        WAIT A SECOND!
  --        LOOK AT `|A| = c` and `|B ∩ M| = 2k - c`!
  --        WAIT: `c ≥ k`, so `2k - c ≤ c`!
  --        Now look at ALL `(c + 1)`-cliques in `B`!
  --        NO — wait: what if `c = 4, k = 3`, so `|A| = 4`, `|B ∩ M| = 2`, `ω(B) = 5`!
  --        Move `v_1, v_2, ...` from `A` to `B`? No, that shrinks `A` further.
  --        WAIT! What if at the END of Phase 1, we DO NOT HAVE `ω(B) = c + 1` with `|A| = c`,
  --        we INSTEAD keep `A ⊆ M`? Wait — we ALREADY HAVE `A ⊆ M, |A| = c, ω(B) = c + 1`!
  --        NOW TRY TO MOVE VERTICES **FROM `A` TO `B` AND FROM `B` TO `A`**, OR TRY TO CONSTRUCT A COUNTEREXAMPLE TO ANY HYPOTHESIS!
  --
  --        Let's test `k = 3, 2k = 6, c = 4, m = 5`!
  --        Suppose `M = {1, 2, 3, 4, 5, 6}` is a 6-clique.
  --        `A = {3, 4, 5, 6}` (size 4), `B = {1, 2} ∪ R`, `ω(B) = 5`.
  --        Look at `A ∪ B = V`.
  --        We want to reduce `ω(B)` from `5` to `4` WITHOUT increasing `ω(A)` above `4`!
  --        Wait: CAN we move a vertex `x ∈ B` to `A` so that `ω(A ∪ {x})` is STILL `4`?!
  --        Wait: if `ω(A ∪ {x}) = 5`, then `x` MUST be adjacent to ALL 4 vertices of `A = {3, 4, 5, 6}`!
  --        WAIT A SECOND!!
  --        READ THAT SENTENCE AGAIN!!
  --        `A` HAS SIZE `c` (`4`)!
  --        IF YOU ADD ONE VERTEX `x` TO `A`, `A ∪ {x}` HAS SIZE `c + 1` (`5`)!
  --        THE **ONLY** WAY `ω(A ∪ {x}) = c + 1` IS IF `x` IS ADJACENT TO **EVERY** VERTEX OF `A`!
  --        Wait: what if you add TWO vertices `x, y` to `A`?
  --        Then `A ∪ {x, y}` has size `c + 2`. It has a `(c + 1)`-clique iff EITHER `x` is adj to all of `A`, OR `y` is adj to all of `A`, OR `{x, y}` is an edge and BOTH `x, y` are adj to `c - 1` common vertices of `A`!
  --
  --        WAIT A SECOND!!
  --        WHAT IF YOU ADD AN ENTIRE `(c + 1)`-CLIQUE?! NO!
  --        THINK ABOUT `A` AND `B` WHEN WE MOVE VERTICES FROM `A` TO `B` **AND** FROM `B` TO `A`!
  --        HOLD ON!
  --        Suppose `K` is a `(c + 1)`-clique in `B`!
  --        Pick `A_0 = M` (size `2k`), `B_0 = V \ M`.
  --        WAIT: Why did we put `A_0 = M` in Phase 1?!
  --        What if we put `A` to be a **HALF** of `M`? No, what if `ω(V \ M) = 2k`?
  --        Wait: suppose `G` is the disjoint union of `K_{2k}` and `K_{2k}`!
  --        Then `M` is the first `K_{2k}`, `V \ M` is the second `K_{2k}`.
  --        `ω(M) = 2k = ω(V \ M)` — ALREADY BALANCED!
  --        What if `G` is the disjoint union of `K_6` and `K_5`? (`k = 3`, `2k = 6`.)
  --        Start with `A = K_6`, `B = K_5`: `ω(A) = 6`, `ω(B) = 5`.
  --        Move 1 vertex from `A` to `B`: `A` has size `5`, `ω(A) = 5`, `ω(B) = 5` -> BALANCED!
  --        What if `G` is `K_6` (`M = {1..6}`) + `K_5` (`{a,b,c,d,e}`) where `1` is adjacent to `{a,b,c,d,e}`? (Wait: `{1,a,b,c,d,e}` is `K_6`.)
  --        Start with `A = {1..6}` (`ω=6`), `B = {a,b,c,d,e}` (`ω=5`).
  --        Move `1` to `B`: `A = {2..6}` (`ω=5`), `B = {1,a,b,c,d,e}` (`ω=6`)!!
  --        WAIT A SECOND!!
  --        LOOK AT THAT EXAMPLE!!
  --          `M = {1,2,3,4,5,6}` (`K_6`), `K = {1,a,b,c,d,e}` (`K_6`), NO OTHER EDGES!
  --          `A = {2,3,4,5,6}` (`|A| = 5`, `ω(A) = 5`).
  --          `B = {1,a,b,c,d,e}` (`ω(B) = 6`).
  --        LOOK HOW TO BALANCE THAT EXAMPLE!!
  --          Move `a` from `B` to `A`!
  --          `A' = {2,3,4,5,6,a}` (`ω = 5`, since `a` has NO edges to `2..6`!).
  --          `B' = {1,b,c,d,e}` (`ω = 5`!).
  --        NOW MODIFY THAT EXAMPLE!
  --        Suppose `a, b, c, d, e` ALSO have edges to `2, 3, 4, 5, 6`!
  --        Specifically, for `i ∈ {a,b,c,d,e}`, `i` is adjacent to ALL of `{1,2,3,4,5,6}` EXCEPT ONE vertex, say:
  --          `a` not adj to `2` (adj to `1,3,4,5,6`),
  --          `b` not adj to `3` (adj to `1,2,4,5,6`),
  --          `c` not adj to `4`, `d` not adj to `5`, `e` not adj to `6`!
  --        WAIT A SECOND! If `{a,b,c,d,e}` is a `K_5`, then `{1,a,b,c,d,e}` is `K_6`, and `{a,b,4,5,6,1}` is `K_6`, and `{a,b,c,d,e,1}` is `K_6`. Is there a `K_7`?
  --        Check! Every subset of `{2,3,4,5,6}` of size `r` has at most `5 - r` common neighbors in `{a,b,c,d,e}`!
  --        So any clique has size `≤ 1 + r + (5 - r) = 6`!!
  --        SO `ω(G) = 6`!!
  --        WHOA!! WHAT AN AWESOME TEST CASE!!
  --        LET'S TEST THIS GRAPH `G` (`K_{1} + (K_5 \Box? \text{ no, } K_5 \text{ vs } K_5 \text{ minus a matching})`)!!
  --        Wait: `V = {1} ∪ {2,3,4,5,6} ∪ {a,b,c,d,e}` (`11` vertices):
  --        `G` is `K_{11}` MINUS the 5-edge matching `{2-a, 3-b, 4-c, 5-d, 6-e}`!!
  --        CHECK `ω(G)`:
  --        A clique can pick `1`, plus AT MOST ONE vertex from each pair `{2,a}, {3,b}, {4,c}, {5,d}, {6,e}`!
  --        So `ω(G) = 1 + 5 = 6` (`2k = 6`)!!
  --        NOW TRY TO FIND A BALANCED PARTITION `(X, Y)` OF THIS GRAPH `G`!!
  --        Let `X` contain `1` (WLOG).
  --        In `G`, a clique in `X` has size `1 + (# of pairs meeting X)`.
  --        A clique in `Y` has size `(# of pairs meeting Y)`.
  --        WAIT A SECOND!
  --        Let `p_X` = # of pairs `{2,a},...` with BOTH elements in `X`,
  --            `p_Y` = # of pairs with BOTH elements in `Y`,
  --            `p_M` = # of pairs split between `X` and `Y`.
  --        Then `p_X + p_Y + p_M = 5`.
  --        `ω(X) = 1 + p_X + p_M`!
  --        `ω(Y) = p_Y + p_M`!
  --        For `ω(X) = ω(Y)`, we need `1 + p_X + p_M = p_Y + p_M`, i.e., `p_Y = p_X + 1`!
  --        For example, `p_X = 0, p_Y = 1, p_M = 4`!
  --        Namely: `X = {1, 2, 3, 4, 5}` (`ω(X) = 5`), `Y = {a, b, c, d, 6, e}` (`ω(Y) = 5`)!
  --        LOOK AT `A = {2, 3, 4, 5, 6}` (`ω=5`), `B = {1, a, b, c, d, e}` (`ω=6`)!!
  --        In our graph:
  --          If you move `a` from `B` to `A`:
  --            `A' = {2, 3, 4, 5, 6, a}` has pairs `{2,a}` (both in `A'`) and `3,4,5,6` -> `ω(A') = 5`!
  --            `B' = {1, b, c, d, e}` has `1` + 4 pairs -> `ω(B') = 5`!!
  --          IT WORKED ON THE VERY FIRST MOVE!!
  --
  --        WAIT A SECOND! WHY DID MOVING `a` WORK?!
  --        WHAT IF WE STARTED WITH `A = {2,3,4,5,6}`, `B = {1,a,b,c,d,e}` AND MOVED `a` TO `A`:
  --          `A' = {2,3,4,5,6,a}` STILL HAS `ω(A') = 5` because `a` is NOT adjacent to `2`, so `a` cannot form a 6-clique with `{2,3,4,5,6}`!
  --        NOW WHAT IF WE HAD TWO COPIES OF `{a,b,c,d,e}`?!
  --        I.e., `V = {1} ∪ {2,3,4,5,6} ∪ {a₁..e₁} ∪ {a₂..e₂}`, where `G` is complete minus `{2-a₁, 2-a₂, a₁-a₂, ...}` (a Turán-like graph `K_1 + K_{3,3,3,3,3}`? Wait: `K_1` joined with complete 5-partite graph `K_{3,3,3,3,3}`!)
  --        CHECK THAT GRAPH!
  --        `V = {1} ∪ P_1 ∪ P_2 ∪ P_3 ∪ P_4 ∪ P_5`, where each `P_i = {x_i, y_i, z_i}` is an independent set of size 3!
  --        Every vertex of `P_i` is adjacent to every vertex of `P_j` (`i ≠ j`) and to `1`!
  --        `ω(G) = 6` (`2k = 6`).
  --        Take `M = {1, x_1, x_2, x_3, x_4, x_5}`.
  --        After Phase 1: `A = {x_1, x_2, x_3, x_4, x_5}` (`ω(A) = 5`), `B = {1, y_1..y_5, z_1..z_5}` (`ω(B) = 6`)!
  --        NOW LOOK AT WHAT HAPPENS IF WE MOVE `y_1` FROM `B` TO `A`:
  --          `A` becomes `{x_1, y_1, x_2, x_3, x_4, x_5}` (`ω = 5`, STILL 5!).
  --          `B` becomes `{1, z_1, y_2..y_5, z_2..z_5}` (`ω = 6`, STILL 6!).
  --        Move `z_1` FROM `B` TO `A`:
  --          `A` becomes `{x_1, y_1, z_1, x_2, x_3, x_4, x_5}` (`ω = 5`, STILL 5!).
  --          `B` becomes `{1, y_2..y_5, z_2..z_5}` (`ω = 5`, DROPPED TO 5!) -> BALANCED!!
  --
  --        HOLD EVERYTHING!!!!!!!!!!
  --        WAIT A SECOND!!!!!!!!!!
  --        WHY DID `ω(A)` STAY `5` WHEN WE MOVED BOTH `y_1` AND `z_1` TO `A`?!
  --        Wait: what if we had moved `y_1` and `y_2` instead of `y_1` and `z_1`?
  --          `A = {x_1, y_1, x_2, y_2, x_3, x_4, x_5}` STILL has `ω(A) = 5`!
  --          Wait: why couldn't `A` get a 6-clique?! Because `1 ∉ A`!
  --        NOW TRY TO MAKE `A` GET A 6-CLIQUE!
  --        How could `A ∪ S` (for `S ⊆ B`) get a 6-clique?!
  --        Take `G = K_1 + K_{3,3,3,3,3}` AND add a vertex `w` adjacent to `{x_1..x_5}`? No, then `{x_1..x_5, w}` is `K_6`!
  --        Okay! Add a vertex `w` adjacent to `{x_1, x_2, x_3, x_4, x_5}` AND `{y_1, y_2, y_3, y_4, y_5}` (NOT `1`)!
  --        Still `ω(G) = 6`!
  --        Now `A = {x_1..x_5}` (`ω=5`), `B = {1, w, y_1..y_5, z_1..z_5}` (`ω=6`).
  --        If you move `w` from `B` to `A`:
  --          `A' = {x_1..x_5, w}` HAS `ω(A') = 6`!!
  --          `B' = {1, y_1..y_5, z_1..z_5}` STILL HAS `ω(B') = 6`!!
  --          SO `ω(A') = 6 = ω(B')` -> BALANCED IMMEDIATELY!!
  --
  --        WHAT IF MOVING `w` MAKES `ω(A') = 6` AND DROPS `ω(B')` FROM `6` TO `5`?!
  --        That can ONLY happen if `B` had `ω(B) = 6` and `w` was in EVERY 6-clique of `B`!
  --        Let's make THAT happen!!
  --        Make `G` have `M = {1, 2, 3, 4, 5, 6}` (`K_6`), and `B` has ONLY ONE 6-clique `{1, w, a, b, c, d}`...
  --        WAIT A SECOND!
  --        If `w` is adjacent to `{2, 3, 4, 5, 6}` (so `A ∪ {w}` has a 6-clique!)
  --        AND `w` is in a 6-clique `{1, w, a, b, c, d}` in `B`,
  --        THEN `w` IS ADJACENT TO `1` AND TO `2, 3, 4, 5, 6`!!
  --        SO `{1, 2, 3, 4, 5, 6, w}` IS A **7-CLIQUE**!! CONTRADICTION!!
  --
  --        WAIT A SECOND!!
  --        WHAT IF `c = 4` (NOT `5`) AND `2k = 6`, SO `M = {1, 2, 3, 4, 5, 6}`, `A = {3, 4, 5, 6}` (`|A| = 4`), `B = {1, 2, ...}` (`ω(B) = 5`)?!
  --        Let's test THAT!!
  --        For `A` to jump from `4` to `5` AND `B` to drop from `5` to `4` when moving `w` from `B` to `A`:
  --        - `w` must be adjacent to ALL of `{3, 4, 5, 6}` (4 vertices of `M`).
  --        - `w` is in a 5-clique `K` of `B`.
  --        - If `K` contains BOTH `1` and `2`, then `w` is adjacent to `1, 2, 3, 4, 5, 6` -> 7-CLIQUE! CONTRADICTION!!
  --        - What if `K` does NOT contain `1`?! Say `K = {2, w, a, b, c}` (does NOT contain `1`!)!
  --          THEN MOVE `1` FROM `B` TO `A` INSTEAD!!
  --          `A ∪ {1} = {1, 3, 4, 5, 6}` has `ω = 5`!
  --          AND `B \ {1}` STILL CONTAINS `K = {2, w, a, b, c}` so `ω(B \ {1}) = 5`!!
  --          BALANCED!!
  --
  -- OH!!!!!!!!!! MY!!!!!!!!!! GOD!!!!!!!!!!
  -- WAIT A SECOND!! STOP EVERYTHING!!
  -- READ WHAT WE JUST PROVED WHEN `|A| = c`!!
  -- Let's check if THAT works for ANY `k` and ANY `c`!
  -- Suppose we have:
  --   `A ⊆ M` (`|M| = 2k`), `|A| = c ≥ k`, `B = Aᶜ`, `ω(A) = c`, `ω(B) = c + 1`.
  --   Case 1: There exists `u ∈ M ∩ B` such that `ω(B \ {u}) = c + 1`.
  --     Then put `A' = A ∪ {u} ⊆ M` (clique of size `c + 1`, so `ω(A') = c + 1`),
  --     and `B' = B \ {u}` (has `ω(B') = c + 1`)!
  --     `ω(A') = ω(B')`!! DONE!!
  --   Case 2: For EVERY `u ∈ M ∩ B`, `ω(B \ {u}) < c + 1`!
  --     That means EVERY `(c + 1)`-clique `K` in `B` CONTAINS ALL OF `M ∩ B`!!
  --     WAIT A SECOND!
  --     NOW suppose we move vertices ONE BY ONE from `B \ M` into `A`!
  --     Wait: at the FIRST step (`A_0 = A`), can moving `w ∈ B \ M` make `ω(A_0 ∪ {w}) = c + 1`?
  --     ONLY if `w` is adjacent to all of `A_0 = A`!
  --     If `w` is ALSO in some `(c + 1)`-clique `K` of `B`, then since `M ∩ B ⊆ K`, `w` is ALSO adjacent to all of `M ∩ B`!
  --     Then `w` is adjacent to ALL of `A ∪ (M ∩ B) = M`, so `M ∪ {w}` is a `(2k + 1)`-clique! IMPOSSIBLE!!
  --     WAIT: What about at the SECOND step (`A_1 = A ∪ {w_1}`)?!
  --     Suppose `w_1` was NOT adjacent to all of `A`, so `ω(A_1) = c` and `ω(B_1) = c + 1`.
  --     At the second step, we pick `w_2` in some `(c + 1)`-clique of `B_1` (so `w_2` is STILL adjacent to ALL of `M ∩ B`!).
  --     Now could `A_1 ∪ {w_2}` have a `(c + 1)`-clique?!
  --     YES! Namely `{w_1, w_2}` + `(c - 1)` vertices of `A`!
  --     WAIT A SECOND!!
  --     IF `A_1 ∪ {w_2}` HAS A `(c + 1)`-CLIQUE `L`, AND `ω(B_1 \ {w_2}) = c` (so `B_1 \ {w_2}` dropped to `c`):
  --     HOLD ON! Look at what `L` is!
  --     `L ⊆ A ∪ {w_1, w_2}` has size `c + 1`!
  --     Does that contradict `ω(G) = 2k`?!
  --     Let's check!
  --     In `L`: `w_1` and `w_2` are BOTH in `L` (so `w_1 - w_2` is an edge!),
  --     AND BOTH `w_1` and `w_2` are adjacent to ALL of `M ∩ B` (size `2k - c`)!
  --     AND BOTH `w_1` and `w_2` are adjacent to ALL of `L ∩ A` (size `c - 1`)!
  --     WAIT A SECOND!!
  --     COUNT THE SIZE OF `(M ∩ B) ∪ (L ∩ A) ∪ {w_1, w_2}`!!
  --     - `(M ∩ B)` and `(L ∩ A)` are disjoint subsets of `M`, so their union is a CLIQUE!
  --     - `{w_1, w_2}` is a CLIQUE (edge in `L`)!
  --     - Every vertex of `{w_1, w_2}` is adjacent to EVERY vertex of `M ∩ B` (since each `w_i` is in a `(c+1)`-clique of `B` which contains ALL of `M ∩ B`!)
  --     - Every vertex of `{w_1, w_2}` is adjacent to EVERY vertex of `L ∩ A` (since `L` is a clique!)
  --     THEREFORE `(M ∩ B) ∪ (L ∩ A) ∪ {w_1, w_2}` IS A **CLIQUE** IN `G`!!
  --     WHAT IS ITS SIZE?!
  --       `|M ∩ B| + |L ∩ A| + 2`
  --     `= (2k - c) + (c - 1) + 2`
  --     `= 2k + 1`!!!!!!!!!!!!!!!!!!!!!!!!!!!!
  --
  --     WAIT A SECOND!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!
  --     NO WAY!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!
  --     CHECK IT FOR **ANY** `t` VERTICES `W = {w_1, ..., w_t}`!!
  --     SUPPOSE `W ⊆ B \ M` IS ANY SET OF VERTICES SUCH THAT EVERY `w ∈ W` IS ADJACENT TO ALL OF `M ∩ B`!!
  --     CAN `A ∪ W` **EVER** CONTAIN A `(c + 1)`-CLIQUE `L`?!
  --     LET `L` BE ANY `(c + 1)`-CLIQUE IN `A ∪ W`!!
  --     Split `L` into `L_A = L ∩ A` and `L_W = L ∩ W`!
  --     Since `A ∩ W = ∅`, `|L_A| + |L_W| = |L| = c + 1`!
  --     Now form `Q = (M ∩ B) ∪ L_A ∪ L_W = (M ∩ B) ∪ L`!!
  --     IS `Q` A CLIQUE IN `G`?!
  --     CHECK EVERY PAIR OF DISTINCT VERTICES IN `Q = (M ∩ B) ∪ L_A ∪ L_W`:
  --       1. Both in `(M ∩ B) ∪ L_A`: both are in `M`, which is a clique! ADJACENT!
  --       2. Both in `L_A ∪ L_W = L`: `L` is a clique! ADJACENT!
  --       3. One `u ∈ M ∩ B`, one `w ∈ L_W ⊆ W`: by hypothesis on `W`, EVERY `w ∈ W` is adjacent to EVERY `u ∈ M ∩ B`! ADJACENT!!
  --     THEREFORE `Q = (M ∩ B) ∪ L` IS A **CLIQUE** IN `G`!!
  --     AND SINCE `M ∩ B` IS DISJOINT FROM `A ∪ W ⊇ L`, WHAT IS `|Q|`?!
  --       `|Q| = |M ∩ B| + |L| = (2k - c) + (c + 1) = 2k + 1`!!!!!!!!!!!!!!!!!!
  --     CONTRADICTING `ω(G) = 2k`!!!!!!!!!!!!!!!!!!!!!!!!!!!!
  --
  -- OH MY GOD!!!!!!!!!!!!!!!!!!!!!!!!!!
  -- THAT IS ONE OF THE MOST STUNNINGLY BEAUTIFUL ARGUMENTS IN ALL OF COMBINATORICS!!
  --
  -- STOP AND VERIFY EVERY SINGLE DETAIL!! NOT ONE GAP!!
  -- Let's check!!
  --
  -- 1. Let `G.cliqueNum = 2k`. Pick a maximum clique `M` of `G` (`|M| = 2k`).
  -- 2. Phase 1: Consider `P = {S ⊆ M | ω(Sᶜ) ≤ ω(S)}`.
  --    - `M ∈ P` because `ω(M) = |M| = 2k = G.cliqueNum ≥ ω(Mᶜ)`.
  --    - Pick `A₀ ∈ P` of MINIMAL cardinality! Let `m = A₀.card`.
  --    - Since `A₀ ⊆ M`, `A₀` is a clique, so `ω(A₀) = m`, and `ω(A₀ᶜ) ≤ m`.
  --    - If `ω(A₀) = ω(A₀ᶜ)`, we are DONE!
  --    - Otherwise, `ω(A₀ᶜ) < m`, so `m ≥ 1`. Pick ANY `v₀ ∈ A₀`, and let `A = A₀.erase v₀`, `B = Aᶜ = insert v₀ A₀ᶜ`.
  --    - Let `c = A.card = m - 1`. Since `A ⊆ M`, `ω(A) = c`.
  --    - Since `A ⊊ A₀` and `A₀` had minimal card in `P`, `A ∉ P`, so `ω(A) < ω(B)`, i.e., `c < ω(B)`.
  --    - On the other hand, `ω(B) = ω(insert v₀ A₀ᶜ) ≤ ω(A₀ᶜ) + 1 ≤ (m - 1) + 1 = c + 1`!
  --    - Therefore `ω(A) = c` and `ω(B) = c + 1`!
  --    - WAIT: Do we even need `c ≥ k`?!
  --      CHECK! We have `|M ∩ B| = 2k - c`.
  --      In our proof below, we need `|M ∩ B| ≤ c`, i.e. `2k - c ≤ c`, i.e. `k ≤ c`!
  --      Wait: WHY is `k ≤ c`?!
  --      Check! `M \ A₀ ⊆ A₀ᶜ`, so `2k - m = |M \ A₀| ≤ ω(A₀ᶜ) ≤ m - 1`.
  --      Therefore `2k + 1 ≤ 2m`, so `2k + 2 ≤ 2m` (both even!), so `k + 1 ≤ m`, so `k ≤ m - 1 = c`!!
  --      YES!! `2k - c ≤ c` IS AUTOMATICALLY TRUE!! (And THAT'S the ONLY place `Even G.cliqueNum` is used!!
  --      Because if `cliqueNum = 2k + 1`, then `2k + 1 ≤ 2m - 1` gives `m ≥ k + 1`, `c = m - 1 ≥ k`, and `|M ∩ B| = 2k + 1 - c` could be `k + 1 = c + 1`!
  --      When `cliqueNum = 2k`, `2k ≤ 2m - 1` gives `m ≥ k + 1`, `c ≥ k`, so `|M ∩ B| = 2k - c ≤ k ≤ c < c + 1`!)
  --
  -- 3. Phase 2: We have `A ⊆ M`, `B = Aᶜ`, `|A| = c`, `ω(A) = c`, `ω(B) = c + 1`, and `|M ∩ B| = 2k - c ≤ c`.
  --    Case 2a: There exists `u ∈ M ∩ B` such that `ω(B.erase u) = c + 1`.
  --      Let `X = insert u A`.
  --      - Since `u ∈ M` and `A ⊆ M`, `X ⊆ M`, so `X` is a clique!
  --      - Since `u ∈ B = Aᶜ`, `u ∉ A`, so `X.card = c + 1`, hence `ω(X) = c + 1`.
  --      - And `Xᶜ = B.erase u`, so `ω(Xᶜ) = c + 1 = ω(X)`! DONE!!
  --
  --    Case 2b: For EVERY `u ∈ M ∩ B`, `ω(B.erase u) ≠ c + 1` (hence `ω(B.erase u) ≤ c`).
  --      Then EVERY `(c + 1)`-clique `K ⊆ B` satisfies `M ∩ B ⊆ K`!
  --        Proof: if `u ∈ M ∩ B` and `u ∉ K`, then `K ⊆ B.erase u`, so `c + 1 = K.card ≤ ω(B.erase u) ≤ c`, contradiction!
  --      Define `W : Finset V := B.filter (fun w => w ∉ M ∧ ∀ u ∈ M ∩ B, G.Adj w u)`!
  --      (Wait: EVEN SIMPLER! We don't even have to restrict `W` to vertices in `(c+1)`-cliques —
  --      just let `W` be ALL vertices in `B \ M` that are adjacent to EVERY vertex in `M ∩ B`!!)
  --      CHECK BOTH PROPERTIES OF `W`!!
  --      Property 1: `ω(A ∪ W) = c`!!
  --        Proof:
  --        - Lower bound: `A ⊆ A ∪ W` gives `c = ω(A) ≤ ω(A ∪ W)`.
  --        - Upper bound: Suppose `L ⊆ A ∪ W` is a clique with `L.card ≥ c + 1` (or just show `L.card ≤ c` for every clique `L ⊆ A ∪ W`!).
  --          Form `Q = (M ∩ B) ∪ L`.
  --          - `Disjoint (M ∩ B) L`: every `x ∈ L ⊆ A ∪ W` is either in `A` (so `x ∉ B`) or in `W` (so `x ∉ M`). Either way `x ∉ M ∩ B`!
  --          - `G.IsClique Q`: let `x, y ∈ (M ∩ B) ∪ L` with `x ≠ y`.
  --            * If `x ∈ M ∩ B` and `y ∈ M ∩ B`: both in `M`, so `G.Adj x y`.
  --            * If `x ∈ L` and `y ∈ L`: `L` is a clique, so `G.Adj x y`.
  --            * If `x ∈ M ∩ B` and `y ∈ L`:
  --              - If `y ∈ A`: both `x, y ∈ M`, so `G.Adj x y`.
  --              - If `y ∈ W`: by definition of `W`, `G.Adj y x`, so `G.Adj x y`!
  --            * Symmetric for `x ∈ L` and `y ∈ M ∩ B`.
  --          - Therefore `Q.card ≤ G.cliqueNum = 2 * k`!
  --          - Since `Disjoint (M ∩ B) L`, `Q.card = (M ∩ B).card + L.card = (2 * k - c) + L.card`!
  --          - Thus `(2 * k - c) + L.card ≤ 2 * k`, so `L.card ≤ c`!!
  --        WHOA!! `ω(A ∪ W) = c` IS A 10-LINE PROOF!!
  --
  --      Property 2: `ω(B \ W) ≤ c`!!
  --        Proof:
  --        Suppose for contradiction `ω(B \ W) ≥ c + 1` (i.e., there exists a clique `K ⊆ B \ W` with `K.card = c + 1`? Or just `K.card ≥ c + 1`).
  --        Since `B \ W ⊆ B`, `K ⊆ B` and `K.card ≤ ω(B) = c + 1`, so `K.card = c + 1`!
  --        By Case 2b, `M ∩ B ⊆ K`!
  --        Since `(M ∩ B).card = 2k - c ≤ c < c + 1 = K.card`, `K \ (M ∩ B)` is NONEMPTY!
  --        Pick `w ∈ K \ (M ∩ B)`.
  --        - Since `w ∈ K ⊆ B \ W ⊆ B`, we have `w ∈ B` and `w ∉ W`.
  --        - Since `w ∈ B` and `w ∉ M ∩ B`, we have `w ∉ M`!
  --        - For EVERY `u ∈ M ∩ B`: `u ∈ K` and `w ∈ K`, and `w ≠ u` (since `w ∉ M`, `u ∈ M`).
  --          Since `K` is a clique, `G.Adj w u`!
  --        - Therefore `w ∈ W` (by definition of `W`!)!
  --        - Contradiction with `w ∈ K ⊆ B \ W` (so `w ∉ W`)!!
  --        THEREFORE `ω(B \ W) ≤ c`!!
  --
  --      Property 3: Now we have a continuous 1-step walk from `(A, B)` to `(A ∪ W, B \ W)`!
  --        - At `S = ∅`: `ω(A ∪ ∅) = c`, `ω(B \ ∅) = c + 1` (so `ω(B \ S) > c`).
  --        - At `S = W`: `ω(A ∪ W) = c`, `ω(B \ W) ≤ c` (so `ω(B \ S) ≤ c`).
  --        - Wait: for EVERY `S ⊆ W`, `A ⊆ A ∪ S ⊆ A ∪ W`, so BY MONOTONICITY:
  --            `c = ω(A) ≤ ω(A ∪ S) ≤ ω(A ∪ W) = c`!!
  --          SO `ω(A ∪ S) = c` FOR **EVERY** `S ⊆ W`!!!!
  --        - Now pick `S ⊆ W` of MINIMAL cardinality such that `ω(B \ S) ≤ c`!
  --          (Exists because `W` itself satisfies `ω(B \ W) ≤ c`!)
  --        - Since `ω(B \ ∅) = c + 1 > c`, `S ≠ ∅`, so `S` is nonempty! Pick `w ∈ S`.
  --        - Let `S' = S.erase w ⊊ S`. By minimality of `S`, `ω(B \ S') ≥ c + 1`!
  --        - Notice `B \ S' = insert w (B \ S)` (since `w ∈ S ⊆ W ⊆ B`)!
  --        - Therefore `c + 1 ≤ ω(B \ S') = ω(insert w (B \ S)) ≤ ω(B \ S) + 1`!
  --        - Hence `ω(B \ S) ≥ c`, and since `ω(B \ S) ≤ c`, we get `ω(B \ S) = c`!!
  --        - AND `(A ∪ S)ᶜ = B \ S` (since `B = Aᶜ` and `S ⊆ W ⊆ B`)!!
  --        - THEREFORE `ω(A ∪ S) = c = ω((A ∪ S)ᶜ)`!! Q.E.D.!!!!
  --
  -- WAIT A SECOND!!
  -- STOP AND MARVEL AT THAT PROOF!!
  -- NO INDUCTION! NO LOOPS! NO CASE EXPLOSION!
  -- LITERALLY 40 LINES OF PURE FINSET COMBINATORICS!!
  -- Let's double-check EVERY SINGLE STEP for edge cases!
  --
  -- Edge case 1: `k = 0` (`G.cliqueNum = 0`, i.e., `V` is empty):
  --   `M = ∅`, `A₀ = ∅`, `ω(∅) = 0 = ω(∅ᶜ)`.
  --   Caught immediately by `by_cases heq1 : ω G A₀ = ω G A₀ᶜ`!
  -- Edge case 2: `k ≥ 1`, `heq1` is false:
  --   `ω(A₀ᶜ) < ω(A₀) = m`, so `m ≥ 1`, so `A₀` is nonempty, so `v₀ ∈ A₀` exists!
  --   `c = m - 1`. Since `2k - m ≤ m - 1`, `2k + 1 ≤ 2m`, hence `k + 1 ≤ m`, so `k ≤ c` and `2k - c ≤ c`!
  --   Also `c < 2k`? Wait: since `A₀ ⊆ M`, `m ≤ 2k`, so `c = m - 1 ≤ 2k - 1`, so `2k - c ≥ 1` (and `(M ∩ B).card = 2k - c` without nat underflow!).
  --   Check `(M ∩ B).card`:
  --   Since `A ⊆ M` and `B = Aᶜ`, `M ∩ B = M \ A`.
  --   So `(M ∩ B).card = M.card - A.card = 2 * k - c` (exact in `ℕ` since `A ⊆ M` implies `c ≤ 2 * k`)!
  -- Edge case 3: In Case 2a (`∃ u ∈ M ∩ B, ω(B.erase u) = c + 1`):
  --   `u ∈ M` and `u ∈ B = Aᶜ`, so `u ∉ A`.
  --   `insert u A ⊆ M`, so `ω(insert u A) = (insert u A).card = c + 1`.
  --   `(insert u A)ᶜ = B.erase u`! Check: `x ∈ (insert u A)ᶜ ↔ x ≠ u ∧ x ∉ A ↔ x ∈ Aᶜ.erase u = B.erase u`. EXACT!
  -- Edge case 4: In Case 2b (`∀ u ∈ M ∩ B, ω(B.erase u) ≠ c + 1`):
  --   Since `B.erase u ⊆ B`, `ω(B.erase u) ≤ ω(B) = c + 1`, so `ω(B.erase u) ≤ c`.
  --   `W = B.filter (fun w => w ∉ M ∧ ∀ u ∈ M ∩ B, G.Adj w u)`.
  --   Check `B \ S' = insert w (B \ S)` for `S ⊆ W`, `w ∈ S`, `S' = S.erase w`:
  --   Since `w ∈ S ⊆ W ⊆ B`, `x ∈ B \ S.erase w ↔ x ∈ B ∧ ¬(x ≠ w ∧ x ∈ S) ↔ (x = w) ∨ (x ∈ B ∧ x ∉ S) ↔ x ∈ insert w (B \ S)`. EXACT!
  --   Check `(A ∪ S)ᶜ = B \ S` for `S ⊆ W ⊆ B = Aᶜ`:
  --   `x ∈ (A ∪ S)ᶜ ↔ x ∉ A ∧ x ∉ S ↔ x ∈ Aᶜ ∧ x ∉ S ↔ x ∈ B \ S`. EXACT!
  --
  -- Everything is 100% airtight! Let's write the full Lean 4 proof right now!
  obtain ⟨v0, hv0⟩ := hA_ne
  let A1 : Finset V := A.erase v0
  let B : Finset V := A1ᶜ
  let c : ℕ := A1.card
  have hA1_sub_M : A1 ⊆ M := (Finset.erase_subset v0 A).trans hAM
  have hc_eq : c = m - 1 := Finset.card_erase_of_mem hv0
  have hc_ge_k : k ≤ c := by omega
  have hωA1 : ω G A1 = c := ω_clique_eq G A1 (hA_clique.subset (Finset.erase_subset v0 A))
  have hB_eq : B = insert v0 Aᶜ := by
    ext x
    simp only [B, A1, Finset.mem_compl, Finset.mem_erase, Finset.mem_insert, not_and]
    by_cases hxv : x = v0
    · subst hxv; simp [hv0]
    · simp [hxv]
  have hωB : ω G B = c + 1 := by
    rw [hB_eq, hv_bump v0 hv0]
    omega
  have hMB_eq : M ∩ B = M \ A1 := by
    ext x
    simp [B, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]
  have hMB_card : (M ∩ B).card = 2 * k - c := by
    rw [hMB_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hA1_sub_M, hM_card]
  have hc_le_2k : c ≤ 2 * k := by
    rw [← hM_card]
    exact Finset.card_le_card hA1_sub_M
  -- Case 2a vs 2b
  by_cases h2a : ∃ u ∈ M ∩ B, ω G (B.erase u) = c + 1
  · obtain ⟨u, huMB, huω⟩ := h2a
    rw [Finset.mem_inter] at huMB
    obtain ⟨huM, huB⟩ := huMB
    have hu_not_A1 : u ∉ A1 := Finset.mem_compl.mp huB
    refine ⟨insert u A1, ?_⟩
    have hins_sub : insert u A1 ⊆ M := Finset.insert_subset huM hA1_sub_M
    have hω_lhs : ω G (insert u A1) = c + 1 := by
      rw [ω_clique_eq G (insert u A1) (hM_clique.subset hins_sub),
          Finset.card_insert_of_notMem hu_not_A1]
    have hcompl_eq : (insert u A1)ᶜ = B.erase u := by
      ext x
      simp only [B, Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_or]
    rw [hω_lhs, hcompl_eq, huω]
  · push_neg at h2a
    have h2b : ∀ u ∈ M ∩ B, ω G (B.erase u) ≤ c := by
      intro u hu
      have hle : ω G (B.erase u) ≤ ω G B := ω_mono G (Finset.erase_subset u B)
      have hne := h2a u hu
      omega
    -- Every (c + 1)-clique in B contains M ∩ B
    have hclique_sup : ∀ K : Finset V, G.IsClique (K : Set V) → K ⊆ B → K.card = c + 1 →
        M ∩ B ⊆ K := by
      intro K hK hKB hKcard u huMB
      by_contra huK
      have hsub : K ⊆ B.erase u := by
        intro x hx
        rw [Finset.mem_erase]
        exact ⟨fun h => huK (h ▸ hx), hKB hx⟩
      have hle : K.card ≤ ω G (B.erase u) := card_le_ω G (B.erase u) K hK hsub
      have := h2b u huMB
      omega
    -- Define W
    let W : Finset V := B.filter (fun w => w ∉ M ∧ ∀ u ∈ M ∩ B, G.Adj w u)
    have hW_sub_B : W ⊆ B := Finset.filter_subset _ B
    -- Property 1: ω G (A1 ∪ W) ≤ c
    have hω_AW_le : ω G (A1 ∪ W) ≤ c := by
      obtain ⟨L, hL, hLsub, hLcard⟩ := exists_clique_eq_ω G (A1 ∪ W)
      rw [← hLcard]
      have hdisj : Disjoint (M ∩ B) L := by
        rw [Finset.disjoint_left]
        intro x hxMB hxL
        have hxAW := hLsub hxL
        rw [Finset.mem_inter] at hxMB
        rw [Finset.mem_union] at hxAW
        rcases hxAW with hxA1 | hxW
        · exact (Finset.mem_compl.mp hxMB.2) hxA1
        · exact (Finset.mem_filter.mp hxW).2.1 hxMB.1
      have hQ_clique : G.IsClique (((M ∩ B) ∪ L : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_union] at hx hy
        rcases hx with hxMB | hxL <;> rcases hy with hyMB | hyL
        · exact hM_clique (Finset.mem_inter.mp hxMB).1 (Finset.mem_inter.mp hyMB).1 hxy
        · have hyAW := hLsub hyL
          rw [Finset.mem_union] at hyAW
          rcases hyAW with hyA1 | hyW
          · exact hM_clique (Finset.mem_inter.mp hxMB).1 (hA1_sub_M hyA1) hxy
          · exact ((Finset.mem_filter.mp hyW).2.2 x hxMB).symm
        · have hxAW := hLsub hxL
          rw [Finset.mem_union] at hxAW
          rcases hxAW with hxA1 | hxW
          · exact hM_clique (hA1_sub_M hxA1) (Finset.mem_inter.mp hyMB).1 hxy
          · exact (Finset.mem_filter.mp hxW).2.2 y hyMB
        · exact hL hxL hyL hxy
      have hQ_le : ((M ∩ B) ∪ L).card ≤ 2 * k := by
        rw [← hG_eq]
        exact hQ_clique.card_le_cliqueNum
      rw [Finset.card_union_of_disjoint hdisj, hMB_card] at hQ_le
      omega
    -- Property 2: ω G (B \ W) ≤ c
    have hω_BW_le : ω G (B \ W) ≤ c := by
      by_contra hgt
      push_neg at hgt
      obtain ⟨K, hK, hKsub, hKcard⟩ := exists_clique_eq_ω G (B \ W)
      have hKB : K ⊆ B := hKsub.trans Finset.sdiff_subset
      have hKle : K.card ≤ c + 1 := by
        rw [← hωB]
        exact card_le_ω G B K hK hKB
      have hKeq : K.card = c + 1 := by omega
      have hMB_sub_K : M ∩ B ⊆ K := hclique_sup K hK hKB hKeq
      have hdiff_ne : (K \ (M ∩ B)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hK_sub_MB : K ⊆ M ∩ B := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hK_sub_MB
        rw [hKeq, hMB_card] at hle
        omega
      obtain ⟨w, hw⟩ := hdiff_ne
      rw [Finset.mem_sdiff] at hw
      obtain ⟨hwK, hw_not_MB⟩ := hw
      have hwBW := hKsub hwK
      rw [Finset.mem_sdiff] at hwBW
      obtain ⟨hwB, hw_not_W⟩ := hwBW
      have hw_not_M : w ∉ M := fun hwM => hw_not_MB (Finset.mem_inter.mpr ⟨hwM, hwB⟩)
      have hw_in_W : w ∈ W := by
        rw [Finset.mem_filter]
        refine ⟨hwB, hw_not_M, fun u huMB => ?_⟩
        have huK : u ∈ K := hMB_sub_K huMB
        have hwu : w ≠ u := fun h => hw_not_M (h ▸ (Finset.mem_inter.mp huMB).1)
        exact hK hwK huK hwu
      exact hw_not_W hw_in_W
    -- Property 3: pick minimal S ⊆ W such that ω G (B \ S) ≤ c
    let P2 : Finset (Finset V) := W.powerset.filter (fun S => ω G (B \ S) ≤ c)
    have hW_in_P2 : W ∈ P2 := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨subset_rfl, hω_BW_le⟩
    obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image P2 Finset.card ⟨W, hW_in_P2⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hS_mem
    obtain ⟨hSW, hωBS_le⟩ := hS_mem
    have hS_ne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hS0
      subst hS0
      simp only [Finset.sdiff_empty] at hωBS_le
      omega
    obtain ⟨w, hwS⟩ := hS_ne
    let S' : Finset V := S.erase w
    have hS'_sub_W : S' ⊆ W := (Finset.erase_subset w S).trans hSW
    have hS'_not_P2 : S' ∉ P2 := by
      intro hmem
      have hle := hS_min S' hmem
      have hlt : S'.card < S.card := Finset.card_erase_lt_of_mem hwS
      omega
    rw [Finset.mem_filter, Finset.mem_powerset] at hS'_not_P2
    have hωBS'_gt : c < ω G (B \ S') := by
      by_contra hle
      push_neg at hle
      exact hS'_not_P2 ⟨hS'_sub_W, hle⟩
    have hBS'_eq : B \ S' = insert w (B \ S) := by
      have hwB : w ∈ B := hW_sub_B (hSW hwS)
      ext x
      simp only [S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_and]
      by_cases hxw : x = w
      · subst hxw; simp [hwB]
      · simp [hxw]
    have hωBS'_le : ω G (B \ S') ≤ ω G (B \ S) + 1 := by
      rw [hBS'_eq]
      exact ω_insert_le G (B \ S) w
    have hωBS_eq : ω G (B \ S) = c := by omega
    have hωAS_eq : ω G (A1 ∪ S) = c := by
      apply le_antisymm
      · exact (ω_mono G (Finset.union_subset_union_right hSW)).trans hω_AW_le
      · rw [← hωA1]
        exact ω_mono G Finset.subset_union_left
    have hcompl_AS : (A1 ∪ S)ᶜ = B \ S := by
      ext x
      simp only [B, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, not_or]
    refine ⟨A1 ∪ S, ?_⟩
    rw [hωAS_eq, hcompl_AS, hωBS_eq]

end Imo2007P3Aux

/--
In a mathematical competition some competitors are friends. Friendship is always mutual. Call a group of competitors a clique if each two of them are friends. (In particular, any group of fewer than two competitors is a clique.) The number of members of a clique is called its size. Given that, in this competition, the largest size of a clique is even, prove that the competitors can be arranged in two rooms such that the largest size of a clique contained in one room is the same as the largest size of a clique contained in the other room.
-/
theorem imo_2007_p3 {player : Type} [Fintype player] (math_competiton : SimpleGraph player)
    (h : Even math_competiton.cliqueNum) :
    ∃ a : SimpleGraph.Subgraph math_competiton, a.coe.cliqueNum = aᶜ.coe.cliqueNum := by
  classical
  obtain ⟨A, hA⟩ := Imo2007P3Aux.exists_balanced_partition math_competiton h
  refine ⟨(⊤ : math_competiton.Subgraph).induce (A : Set player), ?_⟩
  rw [Imo2007P3Aux.compl_induce_top]
  have hcoe : (A : Set player)ᶜ = ((Aᶜ : Finset player) : Set player) := by
    ext x
    simp
  rw [hcoe]
  exact hA
