import Mathlib

def solved_by_at_least_three {n : ℕ} (problem : ℕ) (solved_problems: Fin n → Finset ℕ) : Prop :=
  ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ problem ∈ solved_problems a ∩ solved_problems b ∩ solved_problems c

namespace IMO2001P3

open Finset

private lemma at_least_three_iff {n : ℕ} (p : ℕ) (S : Fin n → Finset ℕ) :
    solved_by_at_least_three p S ↔
      3 ≤ (Finset.univ.filter (fun i => p ∈ S i)).card := by
  constructor
  · rintro ⟨a, b, c, hab, hbc, hac, hp⟩
    simp only [Finset.mem_inter] at hp
    rcases hp with ⟨⟨ha, hb⟩, hc⟩
    let T : Finset (Fin n) := Finset.univ.filter (fun i => p ∈ S i)
    have hsub : ({a, b, c} : Finset (Fin n)) ⊆ T := by
      intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
      simp [hab, hbc, hac]
    calc
      3 = ({a, b, c} : Finset (Fin n)).card := hcard.symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ = (Finset.univ.filter (fun i => p ∈ S i)).card := rfl
  · intro h
    let T : Finset (Fin n) := Finset.univ.filter (fun i => p ∈ S i)
    have h3 : 3 ≤ T.card := h
    have h0 : 0 < T.card := by omega
    obtain ⟨a, haT⟩ := Finset.card_pos.mp h0
    have h1 : 0 < (T.erase a).card := by
      rw [Finset.card_erase_of_mem haT]
      omega
    obtain ⟨b, hbE⟩ := Finset.card_pos.mp h1
    have hbne : b ≠ a := (Finset.mem_erase.mp hbE).1
    have hbT : b ∈ T := (Finset.mem_erase.mp hbE).2
    have h2 : 0 < ((T.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hbE, Finset.card_erase_of_mem haT]
      omega
    obtain ⟨c, hcE⟩ := Finset.card_pos.mp h2
    have hcne_b : c ≠ b := (Finset.mem_erase.mp hcE).1
    have hcE2 : c ∈ T.erase a := (Finset.mem_erase.mp hcE).2
    have hcne_a : c ≠ a := (Finset.mem_erase.mp hcE2).1
    have hcT : c ∈ T := (Finset.mem_erase.mp hcE2).2
    have haS : p ∈ S a := by simpa [T] using haT
    have hbS : p ∈ S b := by simpa [T] using hbT
    have hcS : p ∈ S c := by simpa [T] using hcT
    refine ⟨a, b, c, hbne.symm, hcne_b.symm, hcne_a.symm, ?_⟩
    simp [haS, hbS, hcS]

private lemma sum_over_members {α : Type*} [Fintype α] (S : α → Finset ℕ)
    (A : Finset ℕ) (f : ℕ → ℕ) :
    ∑ i : α, ∑ p ∈ (S i).filter (fun p => p ∈ A), f p =
      ∑ p ∈ A, f p * (Finset.univ.filter (fun i => p ∈ S i)).card := by
  have h1 : ∀ i : α, ∑ p ∈ (S i).filter (fun p => p ∈ A), f p =
      ∑ p ∈ A, if p ∈ S i then f p else 0 := by
    intro i
    have hset : (S i).filter (fun p => p ∈ A) = A.filter (fun p => p ∈ S i) := by
      ext p
      simp [and_comm]
    rw [hset, Finset.sum_filter]
  calc
    ∑ i : α, ∑ p ∈ (S i).filter (fun p => p ∈ A), f p
        = ∑ i : α, ∑ p ∈ A, if p ∈ S i then f p else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            exact h1 i
    _ = ∑ p ∈ A, ∑ i : α, if p ∈ S i then f p else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ p ∈ A, f p * (Finset.univ.filter (fun i => p ∈ S i)).card := by
            apply Finset.sum_congr rfl
            intro p _
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_counts_eq {α : Type*} [Fintype α] (S : α → Finset ℕ) (P : Finset ℕ)
    (hsub : ∀ i : α, S i ⊆ P) :
    ∑ p ∈ P, (Finset.univ.filter (fun i => p ∈ S i)).card = ∑ i : α, (S i).card := by
  calc
    ∑ p ∈ P, (Finset.univ.filter (fun i => p ∈ S i)).card
        = ∑ p ∈ P, ∑ i : α, if p ∈ S i then (1 : ℕ) else 0 := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.card_filter]
    _ = ∑ i : α, ∑ p ∈ P, if p ∈ S i then (1 : ℕ) else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ i : α, (S i).card := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← Finset.card_filter]
            congr 1
            ext p
            simp only [Finset.mem_filter]
            constructor
            · intro h; exact h.2
            · intro h; exact ⟨hsub i h, h⟩

end IMO2001P3

/--
Twenty-one girls and twenty-one boys took part in a mathematical competition. It turned out that each contestant solved at most six problems, and for each pair of a girl and a boy, there was at least one problem that was solved by both the girl and the boy. Show that there is a problem that was solved by at least three girls and at least three boys.
-/
theorem imo_2001_p3 (solved_problems_girls: Fin 21 → Finset ℕ)
    (solved_problems_boys: Fin 21 → Finset ℕ)
    (h_max_6_girls: ∀ girl: Fin 21, (solved_problems_girls girl).card ≤ 6)
    (h_max_6_boys: ∀ boy: Fin 21, (solved_problems_boys boy).card ≤ 6)
    (h_pairs: ∀ boy girl: Fin 21, solved_problems_boys boy ∩ solved_problems_girls girl ≠ ∅):
    ∃ problem: ℕ, solved_by_at_least_three problem solved_problems_girls ∧
    solved_by_at_least_three problem solved_problems_boys := by
  classical
  open Finset IMO2001P3 in
  by_contra hno
  push_neg at hno
  let G := solved_problems_girls
  let B := solved_problems_boys
  let a : ℕ → ℕ := fun p => (Finset.univ.filter (fun g : Fin 21 => p ∈ G g)).card
  let b : ℕ → ℕ := fun p => (Finset.univ.filter (fun x : Fin 21 => p ∈ B x)).card
  let P : Finset ℕ := (Finset.univ.biUnion G) ∪ (Finset.univ.biUnion B)
  let A : Finset ℕ := P.filter (fun p => 3 ≤ a p)
  let C : Finset ℕ := P.filter (fun p => 3 ≤ b p)
  have hnotA : ∀ p, 3 ≤ a p → b p ≤ 2 := by
    intro p ha
    have hg : solved_by_at_least_three p G := (at_least_three_iff p G).2 ha
    have hnb : ¬ solved_by_at_least_three p B := hno p hg
    have hbnot : ¬ 3 ≤ b p := by
      intro hb3
      exact hnb ((at_least_three_iff p B).2 hb3)
    omega
  have hmemA : ∀ p, p ∈ A → 3 ≤ a p := fun p hp => (Finset.mem_filter.mp hp).2
  have hmemP_A : A ⊆ P := Finset.filter_subset _ _
  have hmemC : ∀ p, p ∈ C → 3 ≤ b p := fun p hp => (Finset.mem_filter.mp hp).2
  have hmemP_C : C ⊆ P := Finset.filter_subset _ _
  have hP_cover_girls : ∀ g : Fin 21, G g ⊆ P := by
    intro g p hp
    simp only [P, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inl ⟨g, hp⟩
  have hP_cover_boys : ∀ x : Fin 21, B x ⊆ P := by
    intro x p hp
    simp only [P, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr ⟨x, hp⟩
  have hgirl_sum : ∑ p ∈ P, a p ≤ 21 * 6 := by
    calc
      ∑ p ∈ P, a p = ∑ g : Fin 21, (G g).card := sum_counts_eq G P hP_cover_girls
      _ ≤ ∑ g : Fin 21, (6 : ℕ) := Finset.sum_le_sum fun g _ => h_max_6_girls g
      _ = 21 * 6 := by simp
  have hcover_boy_all : ∀ x : Fin 21, 21 ≤ ∑ p ∈ B x, a p := by
    intro x
    let U : Finset (Fin 21) := Finset.univ
    have hcov : U ⊆ (B x).biUnion (fun p => Finset.univ.filter (fun g : Fin 21 => p ∈ G g)) := by
      intro g _
      have hne : B x ∩ G g ≠ ∅ := by simpa [B, G] using h_pairs x g
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      rw [Finset.mem_inter] at hp
      exact Finset.mem_biUnion.mpr ⟨p, hp.1, by simp [hp.2]⟩
    calc
      21 = U.card := by simp [U]
      _ ≤ ((B x).biUnion (fun p => Finset.univ.filter (fun g : Fin 21 => p ∈ G g))).card :=
            Finset.card_le_card hcov
      _ ≤ ∑ p ∈ B x, (Finset.univ.filter (fun g : Fin 21 => p ∈ G g)).card :=
            Finset.card_biUnion_le
      _ = ∑ p ∈ B x, a p := rfl
  have hboy_A_ineq : ∀ x : Fin 21,
      9 + 2 * ((B x).filter (fun p => p ∈ A)).card ≤
        ∑ p ∈ (B x).filter (fun p => p ∈ A), a p := by
    intro x
    let t := (B x).filter (fun p => p ∈ A)
    let q := (B x).filter (fun p => ¬ p ∈ A)
    have hsplit : ∑ p ∈ B x, a p = (∑ p ∈ t, a p) + (∑ p ∈ q, a p) := by
      dsimp [t, q]
      exact (Finset.sum_filter_add_sum_filter_not (s := B x) (p := fun p => p ∈ A) (f := a)).symm
    have hq_le : ∑ p ∈ q, a p ≤ 2 * q.card := by
      calc
        ∑ p ∈ q, a p ≤ ∑ p ∈ q, 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hpB : p ∈ B x := (Finset.mem_filter.mp hp).1
          have hpP : p ∈ P := hP_cover_boys x hpB
          have hnpA : p ∉ A := (Finset.mem_filter.mp hp).2
          have hnot : ¬ 3 ≤ a p := fun h3 => hnpA (Finset.mem_filter.mpr ⟨hpP, h3⟩)
          omega
        _ = 2 * q.card := by simp [mul_comm]
    have hcard_sum : t.card + q.card = (B x).card := by
      dsimp [t, q]
      exact Finset.filter_card_add_filter_neg_card_eq_card (s := B x) (p := fun p => p ∈ A)
    have hBcard : (B x).card ≤ 6 := h_max_6_boys x
    have hlow : 21 ≤ (∑ p ∈ t, a p) + (∑ p ∈ q, a p) := by
      rw [← hsplit]; exact hcover_boy_all x
    change 9 + 2 * t.card ≤ ∑ p ∈ t, a p
    omega
  have hboy_t_ge_one : ∀ x : Fin 21, 1 ≤ ((B x).filter (fun p => p ∈ A)).card := by
    intro x
    have h := hboy_A_ineq x
    by_contra ht
    have ht0 : ((B x).filter (fun p => p ∈ A)).card = 0 := by omega
    rw [ht0] at h
    have hempty : (B x).filter (fun p => p ∈ A) = ∅ := Finset.card_eq_zero.mp ht0
    rw [hempty] at h
    simp at h
  have hsum_t_ge : 21 ≤ ∑ x : Fin 21, ((B x).filter (fun p => p ∈ A)).card := by
    calc
      21 = ∑ x : Fin 21, (1 : ℕ) := by simp
      _ ≤ ∑ x : Fin 21, ((B x).filter (fun p => p ∈ A)).card :=
            Finset.sum_le_sum fun x _ => hboy_t_ge_one x
  have hsumA_bound : 189 + 2 * (∑ x : Fin 21, ((B x).filter (fun p => p ∈ A)).card) ≤
      2 * ∑ p ∈ A, a p := by
    have hsum_ineq := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hboy_A_ineq x)
    have hleft : ∑ x : Fin 21, (9 + 2 * ((B x).filter (fun p => p ∈ A)).card) =
        189 + 2 * ∑ x : Fin 21, ((B x).filter (fun p => p ∈ A)).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
      simp
    have hrhs : ∑ x : Fin 21, (∑ p ∈ (B x).filter (fun p => p ∈ A), a p) =
        ∑ p ∈ A, a p * b p := sum_over_members (α := Fin 21) B A a
    have hbound_rhs : ∑ p ∈ A, a p * b p ≤ ∑ p ∈ A, a p * 2 :=
      Finset.sum_le_sum fun p hp => Nat.mul_le_mul_left (a p) (hnotA p (hmemA p hp))
    have h2 : 2 * ∑ p ∈ A, a p = ∑ p ∈ A, a p * 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    calc
      189 + 2 * (∑ x : Fin 21, ((B x).filter (fun p => p ∈ A)).card)
          = ∑ x : Fin 21, (9 + 2 * ((B x).filter (fun p => p ∈ A)).card) := hleft.symm
      _ ≤ ∑ x : Fin 21, (∑ p ∈ (B x).filter (fun p => p ∈ A), a p) := hsum_ineq
      _ = ∑ p ∈ A, a p * b p := hrhs
      _ ≤ ∑ p ∈ A, a p * 2 := hbound_rhs
      _ = 2 * ∑ p ∈ A, a p := h2.symm
  have hXA_ge : 116 ≤ ∑ p ∈ A, a p := by omega
  have hcover_girl_all : ∀ g : Fin 21, 21 ≤ ∑ p ∈ G g, b p := by
    intro g
    let U : Finset (Fin 21) := Finset.univ
    have hcov : U ⊆ (G g).biUnion (fun p => Finset.univ.filter (fun x : Fin 21 => p ∈ B x)) := by
      intro x _
      have hne : B x ∩ G g ≠ ∅ := by simpa [B, G] using h_pairs x g
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      rw [Finset.mem_inter] at hp
      exact Finset.mem_biUnion.mpr ⟨p, hp.2, by simp [hp.1]⟩
    calc
      21 = U.card := by simp [U]
      _ ≤ ((G g).biUnion (fun p => Finset.univ.filter (fun x : Fin 21 => p ∈ B x))).card :=
            Finset.card_le_card hcov
      _ ≤ ∑ p ∈ G g, (Finset.univ.filter (fun x : Fin 21 => p ∈ B x)).card :=
            Finset.card_biUnion_le
      _ = ∑ p ∈ G g, b p := rfl
  have hgirl_C_exists : ∀ g : Fin 21, 1 ≤ ((G g).filter (fun p => p ∈ C)).card := by
    intro g
    by_contra h
    have h0 : ((G g).filter (fun p => p ∈ C)).card = 0 := by omega
    have hempty : (G g).filter (fun p => p ∈ C) = ∅ := Finset.card_eq_zero.mp h0
    let q := (G g).filter (fun p => ¬ p ∈ C)
    have hsplit : ∑ p ∈ G g, b p = (∑ p ∈ (G g).filter (fun p => p ∈ C), b p) + ∑ p ∈ q, b p := by
      dsimp [q]
      exact (Finset.sum_filter_add_sum_filter_not (s := G g) (p := fun p => p ∈ C) (f := b)).symm
    have hfirst0 : ∑ p ∈ (G g).filter (fun p => p ∈ C), b p = 0 := by simp [hempty]
    have hq_le : ∑ p ∈ q, b p ≤ 2 * q.card := by
      calc
        ∑ p ∈ q, b p ≤ ∑ p ∈ q, 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hpG : p ∈ G g := (Finset.mem_filter.mp hp).1
          have hpP : p ∈ P := hP_cover_girls g hpG
          have hnpC : p ∉ C := (Finset.mem_filter.mp hp).2
          have hnot : ¬ 3 ≤ b p := fun h3 => hnpC (Finset.mem_filter.mpr ⟨hpP, h3⟩)
          omega
        _ = 2 * q.card := by simp [mul_comm]
    have hcard_sum : ((G g).filter (fun p => p ∈ C)).card + q.card = (G g).card := by
      dsimp [q]
      exact Finset.filter_card_add_filter_neg_card_eq_card (s := G g) (p := fun p => p ∈ C)
    have hGcard : (G g).card ≤ 6 := h_max_6_girls g
    have hlow : 21 ≤ ∑ p ∈ G g, b p := hcover_girl_all g
    omega
  have hgirl_C_sum : 21 ≤ ∑ p ∈ C, a p := by
    have h1 : 21 ≤ ∑ g : Fin 21, ((G g).filter (fun p => p ∈ C)).card := by
      calc
        21 = ∑ g : Fin 21, (1 : ℕ) := by simp
        _ ≤ ∑ g : Fin 21, ((G g).filter (fun p => p ∈ C)).card :=
              Finset.sum_le_sum fun g _ => hgirl_C_exists g
    have h2 : ∑ g : Fin 21, ((G g).filter (fun p => p ∈ C)).card = ∑ p ∈ C, a p := by
      have h := sum_over_members (α := Fin 21) G C (fun _ => 1)
      simpa [a] using h
    omega
  have hdisj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro p hpA hpC
    have ha3 : 3 ≤ a p := hmemA p hpA
    have hb3 : 3 ≤ b p := hmemC p hpC
    have hb2 : b p ≤ 2 := hnotA p ha3
    omega
  have hAC_sub : A ∪ C ⊆ P := Finset.union_subset hmemP_A hmemP_C
  have hsum_AC : (∑ p ∈ A, a p) + (∑ p ∈ C, a p) ≤ ∑ p ∈ P, a p := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset hAC_sub
  omega
