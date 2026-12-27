import Mathlib

/--
Prove that a graph of order n with at least `(n-1)(n-2)/2 + 1` edges must be connected.
-/
theorem brualdi_ch11_20 {V : Type*} [Fintype V] (n : ℕ) (hn : n ≥ 1) (hV : Fintype.card V = n)
    (G : SimpleGraph V) (h : (n - 1) * (n - 2) / 2 + 1 ≤ (SimpleGraph.edgeSet G).ncard) :
    G.Connected := by
  classical
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine SimpleGraph.Connected.mk ?_
  by_contra hnot
  unfold SimpleGraph.Preconnected at hnot
  push_neg at hnot
  obtain ⟨u₀, v₀, huv⟩ := hnot
  let A : Finset V := Finset.univ.filter (fun v => G.Reachable u₀ v)
  let B : Finset V := Aᶜ
  have hu₀ : u₀ ∈ A := by simp [A]
  have hv₀ : v₀ ∈ B := by simp [B, A, huv]
  have ha_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
  have hb_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hab : A.card + B.card = n := by
    have := Finset.card_add_card_compl A
    simpa [B, hV] using this
  have hdegA : ∀ v ∈ A, G.degree v ≤ A.card - 1 := by
    intro v hv
    have hvA : G.Reachable u₀ v := (Finset.mem_filter.mp hv).2
    have hsub : G.neighborFinset v ⊆ A.erase v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rw [Finset.mem_erase]
      exact ⟨(G.ne_of_adj hw).symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA.trans hw.reachable⟩⟩
    calc G.degree v = (G.neighborFinset v).card := rfl
      _ ≤ (A.erase v).card := Finset.card_le_card hsub
      _ = A.card - 1 := Finset.card_erase_of_mem hv
  have hdegB : ∀ v ∈ B, G.degree v ≤ B.card - 1 := by
    intro v hv
    have hvB : ¬ G.Reachable u₀ v := by simpa [B, A] using hv
    have hsub : G.neighborFinset v ⊆ B.erase v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rw [Finset.mem_erase]
      refine ⟨(G.ne_of_adj hw).symm, ?_⟩
      simp only [B, A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hwR
      exact hvB (hwR.trans hw.symm.reachable)
    calc G.degree v = (G.neighborFinset v).card := rfl
      _ ≤ (B.erase v).card := Finset.card_le_card hsub
      _ = B.card - 1 := Finset.card_erase_of_mem hv
  have hsumA : ∑ v ∈ A, G.degree v ≤ A.card * (A.card - 1) := by
    calc ∑ v ∈ A, G.degree v ≤ ∑ _v ∈ A, (A.card - 1) := Finset.sum_le_sum hdegA
      _ = A.card * (A.card - 1) := by simp
  have hsumB : ∑ v ∈ B, G.degree v ≤ B.card * (B.card - 1) := by
    calc ∑ v ∈ B, G.degree v ≤ ∑ _v ∈ B, (B.card - 1) := Finset.sum_le_sum hdegB
      _ = B.card * (B.card - 1) := by simp
  have hsum : ∑ v : V, G.degree v ≤ A.card * (A.card - 1) + B.card * (B.card - 1) := by
    have hsplit : ∑ v ∈ A, G.degree v + ∑ v ∈ B, G.degree v = ∑ v : V, G.degree v :=
      Finset.sum_add_sum_compl A (fun v => G.degree v)
    omega
  have h2e : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  have hn2 : 2 ≤ n := by omega
  have heven : 2 * ((n - 1) * (n - 2) / 2) = (n - 1) * (n - 2) := by
    have hdvd : 2 ∣ (n - 1) * (n - 2) := by
      rcases Nat.even_or_odd (n - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k * (n - 2), ?_⟩
        rw [hk]
        ring
      · have hk2 : n - 2 = 2 * k := by omega
        refine ⟨(n - 1) * k, ?_⟩
        rw [hk2]
        ring
    exact Nat.mul_div_cancel' hdvd
  have halg : A.card * (A.card - 1) + B.card * (B.card - 1) ≤ (n - 1) * (n - 2) := by
    have hn1 : 1 ≤ n := by omega
    zify [ha_pos, hb_pos, hn1, hn2] at hab ⊢
    have haZ : (1 : ℤ) ≤ (A.card : ℤ) := by exact_mod_cast ha_pos
    have hbZ : (1 : ℤ) ≤ (B.card : ℤ) := by exact_mod_cast hb_pos
    nlinarith
  omega
