import Mathlib

def S := Finset.Icc 1 1000000

private def diffSet (A : Finset S) : Finset ℤ :=
  (A ×ˢ A).image (fun p => (p.2.1 : ℤ) - (p.1.1 : ℤ))

private lemma zero_mem_diffSet (A : Finset S) (hAne : A.Nonempty) :
    (0 : ℤ) ∈ diffSet A := by
  obtain ⟨a, ha⟩ := hAne
  rw [diffSet, Finset.mem_image]
  exact ⟨(a, a), Finset.mem_product.2 ⟨ha, ha⟩, sub_self _⟩

private lemma card_diffSet_le (A : Finset S) (hA : A.card = 101) :
    (diffSet A).card ≤ 10101 := by
  have hsub : diffSet A ⊆
      insert (0 : ℤ) (A.offDiag.image (fun p => (p.2.1 : ℤ) - (p.1.1 : ℤ))) := by
    intro d hd
    rw [diffSet, Finset.mem_image] at hd
    rcases hd with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product] at hab
    by_cases h : a = b
    · subst h
      simp
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨(a, b), Finset.mem_offDiag.2 ⟨hab.1, hab.2, h⟩, rfl⟩)
  calc (diffSet A).card
      ≤ (insert (0 : ℤ) (A.offDiag.image (fun p => (p.2.1 : ℤ) - (p.1.1 : ℤ)))).card :=
        Finset.card_le_card hsub
    _ ≤ (A.offDiag.image (fun p => (p.2.1 : ℤ) - (p.1.1 : ℤ))).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ A.offDiag.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = A.card * A.card - A.card + 1 := by rw [Finset.offDiag_card]
    _ = 10101 := by rw [hA]

private lemma card_S : Fintype.card S = 1000000 := by
  rw [Fintype.card_coe]
  simp [S]

private lemma exists_good_finset (A : Finset S) (hA : A.card = 101) :
    ∀ n ≤ 100, ∃ X : Finset S, X.card = n ∧
      ∀ u ∈ X, ∀ v ∈ X, u ≠ v →
        Disjoint { a.1 + u.1 | a ∈ A } { a.1 + v.1 | a ∈ A } := by
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hdiff : (diffSet A).card ≤ 10101 := card_diffSet_le A hA
  have h0 : (0 : ℤ) ∈ diffSet A := zero_mem_diffSet A hAne
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨X, hXcard, hXdisj⟩ := ih (by omega)
    let badZ : Finset ℤ := (X ×ˢ diffSet A).image (fun p => (p.1.1 : ℤ) + p.2)
    let badS : Finset S := Finset.univ.filter (fun y : S => (y.1 : ℤ) ∈ badZ)
    have hbadZ : badZ.card ≤ 999999 := by
      calc badZ.card
          ≤ (X ×ˢ diffSet A).card := Finset.card_image_le
        _ = X.card * (diffSet A).card := Finset.card_product X (diffSet A)
        _ ≤ 99 * 10101 := Nat.mul_le_mul (by omega) hdiff
        _ = 999999 := by norm_num
    have hbadS : badS.card ≤ badZ.card := by
      refine Finset.card_le_card_of_injOn (fun y : S => (y.1 : ℤ)) ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, badS, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hy
      · intro y1 _ y2 _ hEq
        exact Subtype.ext (Int.ofNat.inj hEq)
    have hex : ∃ y : S, y ∉ badS := by
      by_contra h
      push_neg at h
      have hsub : (Finset.univ : Finset S) ⊆ badS := fun y _ => h y
      have hle : (Finset.univ : Finset S).card ≤ badS.card := Finset.card_le_card hsub
      have huniv : (Finset.univ : Finset S).card = 1000000 := by
        rw [Finset.card_univ, card_S]
      omega
    obtain ⟨y, hy⟩ := hex
    have hy_not_badZ : (y.1 : ℤ) ∉ badZ := by
      intro hmem
      exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, hmem⟩)
    have hy_not_X : y ∉ X := by
      intro hyX
      apply hy_not_badZ
      rw [Finset.mem_image]
      refine ⟨(y, 0), Finset.mem_product.2 ⟨hyX, h0⟩, by simp⟩
    have hy_disj : ∀ u ∈ X, Disjoint { a.1 + y.1 | a ∈ A } { a.1 + u.1 | a ∈ A } := by
      intro u hu
      refine Set.disjoint_left.2 ?_
      intro z hzy hzu
      rcases hzy with ⟨a, ha, rfl⟩
      rcases hzu with ⟨b, hb, hba⟩
      apply hy_not_badZ
      rw [Finset.mem_image]
      refine ⟨(u, (b.1 : ℤ) - (a.1 : ℤ)), Finset.mem_product.2 ⟨hu, ?_⟩, ?_⟩
      · rw [diffSet, Finset.mem_image]
        exact ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩
      · have h1 := congrArg (fun t : ℕ => (t : ℤ)) hba
        push_cast at h1
        linarith
    refine ⟨insert y X, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hy_not_X, hXcard]
    · intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | huX <;> rcases hv with rfl | hvX
      · exact (huv rfl).elim
      · exact hy_disj v hvX
      · exact (hy_disj u huX).symm
      · exact hXdisj u huX v hvX huv

/--
$S$ is the set $\{1, 2, 3, \dots ,1000000\}$. Show that for any subset $A$ of $S$ with $101$ elements we can find $100$ distinct elements $x_i$ of $S$, such that the sets $\{a + x_i \mid a \in A\}$ are all pairwise disjoint.
-/
theorem imo_2003_p1 (A : Finset S) (hA: A.card = 101):
    ∃ x : Function.Embedding (Fin 100) S,
    ∀ i j, i ≠ j → Disjoint { a.1 + (x i).1 | a ∈ A } { a.1 + (x j).1 | a ∈ A } := by
  obtain ⟨X, hXcard, hXdisj⟩ := exists_good_finset A hA 100 (le_refl 100)
  let e : Fin 100 ≃ X := (Fintype.equivFinOfCardEq (by simp [hXcard])).symm
  let x : Function.Embedding (Fin 100) S :=
    e.toEmbedding.trans (Function.Embedding.subtype (· ∈ X))
  refine ⟨x, ?_⟩
  intro i j hij
  exact hXdisj (x i) (e i).2 (x j) (e j).2 (x.injective.ne hij)
