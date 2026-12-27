import Mathlib

/-
Alice the architect and Bob the builder play a game. First, Alice
chooses two points $P$ and $Q$ in the plane and a subset $S$ of
the plane, which are announced to Bob. Next, Bob marks infinitely
many points in the plane, designating each a city. He may not place
two cities within distance at most one unit of each other, and no
three cities he places may be collinear. Finally, roads are constructed
between the cities as follows: for each pair $A,B$ of cities, they
are connected with a road along the line segment $AB$ if and only
if the following condition holds: For every city $C$ distinct from
$A$ and $B$, there exists $R\in S$ such that $\triangle PQR$ is
directly similar to either $\triangle ABC$ or $\triangle BAC$. Alice
wins the game if

\noindent (i) the resulting roads allow for travel between any pair
of cities via a finite sequence of roads and

\noindent (ii) no two roads cross.

\noindent Otherwise, Bob wins. Determine, with proof, which player
has a winning strategy. (Note: $\triangle UVW$ is directly similar
to $\triangle XYZ$ if there exists a sequence of rotations, translations,
and dilations sending $U$ to $X$, $V$ to $Y$, and $W$ to $Z$.)

Answer: Alice
-/

open EuclideanGeometry Relation
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def rot (P : ℝ²) : ℝ² := (WithLp.equiv 2 _).symm ![-P 1, P 0]

def DirectlySimilar (A B C A' B' C' : ℝ²) : Prop :=
  ∃ (a b : ℝ) (v : ℝ²), (a ≠ 0 ∨ b ≠ 0) ∧
    A' = a • A - b • rot A + v ∧
    B' = a • B - b • rot B + v ∧
    C' = a • C - b • rot C + v

-- Alice chooses two points $P$ and $Q$ in the plane and a subset $S$ of the plane
structure AliceData where
  (P Q : ℝ²)
  S : Set ℝ²

/-
Bob marks infinitely
many points in the plane, designating each a city. He may not place
two cities within distance at most one unit of each other, and no
three cities he places may be collinear.
-/
def ValidBobSet (S : Set ℝ²) : Prop :=
  S.Infinite ∧
  (∀ A ∈ S, ∀ B ∈ S, A ≠ B → dist A B > 1) ∧
  (∀ triple ⊆ S, triple.encard = 3 → ¬ Collinear ℝ triple)

/-
For each pair $A,B$ of cities, they are connected with a road along
the line segment $AB$ if and only if the following condition holds:
For every city $C$ distinct from $A$ and $B$, there exists $R\in S$
such that $\triangle PQR$ is directly similar to either $\triangle ABC$
or $\triangle BAC$.
-/
def hasRoad (alice : AliceData) (bob : Set ℝ²) (A B : ℝ²) : Prop :=
  ∀ C ∈ bob, C ≠ A → C ≠ B →
  ∃ R ∈ alice.S,
    DirectlySimilar A B C alice.P alice.Q R ∨
    DirectlySimilar B A C alice.P alice.Q R

-- Alice wins the game if
def AliceWins (alice : AliceData) (bob : Set ℝ²) : Prop :=
  /-
  (i) the resulting roads allow for travel between any pair
  of cities via a finite sequence of roads and
  -/
  (∀ A ∈ bob, ∀ B ∈ bob, ReflTransGen (hasRoad alice bob) A B) ∧
  -- (ii) no two roads cross.
  (∀ A ∈ bob, ∀ B ∈ bob, ∀ C ∈ bob, ∀ D ∈ bob,
    [A, B, C, D].Nodup → hasRoad alice bob A B → hasRoad alice bob C D →
    (openSegment ℝ A B) ∩ (openSegment ℝ C D) = ∅)

-- Proposition that Alice can win the game no matter of Bob's action
def AliceHasWinningStrategy : Prop :=
  ∃ alice : AliceData, ∀ bob : Set ℝ², ValidBobSet bob → AliceWins alice bob

private def aliceP : ℝ² := (WithLp.equiv 2 _).symm ![-1, 0]
private def aliceQ : ℝ² := (WithLp.equiv 2 _).symm ![1, 0]
private def aliceS : Set ℝ² := {R : ℝ² | 1 < R 0 ^ 2 + R 1 ^ 2}
private def aliceStrat : AliceData := ⟨aliceP, aliceQ, aliceS⟩

private def dot2 (X Y : ℝ²) : ℝ := X 0 * Y 0 + X 1 * Y 1

private lemma vec2_ext {X Y : ℝ²} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma dist_sq_eq_coords (X Y : ℝ²) :
    dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma rot_apply_zero (X : ℝ²) : rot X 0 = -X 1 := rfl
private lemma rot_apply_one (X : ℝ²) : rot X 1 = X 0 := rfl
private lemma aliceP_zero : aliceP 0 = -1 := rfl
private lemma aliceP_one : aliceP 1 = 0 := rfl
private lemma aliceQ_zero : aliceQ 0 = 1 := rfl
private lemma aliceQ_one : aliceQ 1 = 0 := rfl

private lemma directlySimilar_dot2 {X Y C R : ℝ²}
    (h : DirectlySimilar X Y C aliceP aliceQ R) :
    ∃ s : ℝ, 0 < s ∧ R 0 ^ 2 + R 1 ^ 2 - 1 = s * dot2 (C - X) (C - Y) := by
  rcases h with ⟨a, b, v, hab, h1, h2, h3⟩
  have h10 : (-1 : ℝ) = a * X 0 - b * (-X 1) + v 0 := by
    simpa [aliceP_zero, rot_apply_zero] using congrArg (fun p : ℝ² => p 0) h1
  have h11 : (0 : ℝ) = a * X 1 - b * X 0 + v 1 := by
    simpa [aliceP_one, rot_apply_one] using congrArg (fun p : ℝ² => p 1) h1
  have h20 : (1 : ℝ) = a * Y 0 - b * (-Y 1) + v 0 := by
    simpa [aliceQ_zero, rot_apply_zero] using congrArg (fun p : ℝ² => p 0) h2
  have h21 : (0 : ℝ) = a * Y 1 - b * Y 0 + v 1 := by
    simpa [aliceQ_one, rot_apply_one] using congrArg (fun p : ℝ² => p 1) h2
  have h30 : R 0 = a * C 0 - b * (-C 1) + v 0 := by
    simpa [rot_apply_zero] using congrArg (fun p : ℝ² => p 0) h3
  have h31 : R 1 = a * C 1 - b * C 0 + v 1 := by
    simpa [rot_apply_one] using congrArg (fun p : ℝ² => p 1) h3
  refine ⟨a ^ 2 + b ^ 2, ?_, ?_⟩
  · rcases hab with ha | hb
    · positivity
    · positivity
  · have hr0p : R 0 + 1 = a * (C 0 - X 0) + b * (C 1 - X 1) := by linarith
    have hr0q : R 0 - 1 = a * (C 0 - Y 0) + b * (C 1 - Y 1) := by linarith
    have hr1p : R 1 = a * (C 1 - X 1) - b * (C 0 - X 0) := by linarith
    have hr1q : R 1 = a * (C 1 - Y 1) - b * (C 0 - Y 0) := by linarith
    have hid : (R 0 + 1) * (R 0 - 1) + R 1 * R 1 =
        (a ^ 2 + b ^ 2) * ((C 0 - X 0) * (C 0 - Y 0) + (C 1 - X 1) * (C 1 - Y 1)) := by
      calc (R 0 + 1) * (R 0 - 1) + R 1 * R 1
          = (a * (C 0 - X 0) + b * (C 1 - X 1)) * (a * (C 0 - Y 0) + b * (C 1 - Y 1)) +
            (a * (C 1 - X 1) - b * (C 0 - X 0)) * (a * (C 1 - Y 1) - b * (C 0 - Y 0)) := by
              rw [hr0p, hr0q]; nth_rw 1 [hr1p]; nth_rw 1 [hr1q]
        _ = (a ^ 2 + b ^ 2) * ((C 0 - X 0) * (C 0 - Y 0) + (C 1 - X 1) * (C 1 - Y 1)) := by
              ring
    simp only [dot2, PiLp.sub_apply]
    linarith

private lemma exists_R_iff {A B C : ℝ²} (hAB : A ≠ B) :
    (∃ R ∈ aliceStrat.S,
      DirectlySimilar A B C aliceStrat.P aliceStrat.Q R ∨
      DirectlySimilar B A C aliceStrat.P aliceStrat.Q R) ↔
    0 < dot2 (C - A) (C - B) := by
  constructor
  · rintro ⟨R, hR, h | h⟩
    · obtain ⟨s, hs, hid⟩ := directlySimilar_dot2 h
      have hR' : 0 < R 0 ^ 2 + R 1 ^ 2 - 1 := by
        change 1 < R 0 ^ 2 + R 1 ^ 2 at hR; linarith
      nlinarith
    · obtain ⟨s, hs, hid⟩ := directlySimilar_dot2 h
      have hR' : 0 < R 0 ^ 2 + R 1 ^ 2 - 1 := by
        change 1 < R 0 ^ 2 + R 1 ^ 2 at hR; linarith
      have hsym : dot2 (C - B) (C - A) = dot2 (C - A) (C - B) := by
        simp only [dot2]; ring
      rw [hsym] at hid
      nlinarith
  · intro hdot
    set dx : ℝ := B 0 - A 0
    set dy : ℝ := B 1 - A 1
    set d : ℝ := dx ^ 2 + dy ^ 2
    have hd : 0 < d := by
      have hne : dx ≠ 0 ∨ dy ≠ 0 := by
        by_contra h
        push_neg at h
        apply hAB
        apply vec2_ext <;> linarith
      rcases hne with h1 | h2 <;> positivity
    set a : ℝ := 2 * dx / d
    set b : ℝ := 2 * dy / d
    set v : ℝ² := aliceP - (a • A - b • rot A)
    set R : ℝ² := a • C - b • rot C + v
    have hsim : DirectlySimilar A B C aliceP aliceQ R := by
      refine ⟨a, b, v, ?_, ?_, ?_, rfl⟩
      · have hab_sq : a ^ 2 + b ^ 2 = 4 / d := by
          dsimp only [a, b, d]
          field_simp [hd.ne']
          ring
        by_contra h
        push_neg at h
        rcases h with ⟨ha, hb⟩
        rw [ha, hb] at hab_sq
        have : (0 : ℝ) < 4 / d := by positivity
        linarith
      · apply vec2_ext <;> simp [v]
      · apply vec2_ext
        · simp only [v, aliceQ_zero, aliceP_zero, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul, rot_apply_zero]
          have : a * dx + b * dy = 2 := by
            have hd' : dx ^ 2 + dy ^ 2 ≠ 0 := hd.ne'
            dsimp only [a, b, d]
            field_simp [hd']
          dsimp only [dx, dy] at this
          linarith
        · simp only [v, aliceQ_one, aliceP_one, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul, rot_apply_one]
          have : a * dy - b * dx = 0 := by
            dsimp only [a, b]; ring
          dsimp only [dx, dy] at this
          linarith
    obtain ⟨s, hs, hid⟩ := directlySimilar_dot2 hsim
    refine ⟨R, ?_, Or.inl hsim⟩
    change 1 < R 0 ^ 2 + R 1 ^ 2
    nlinarith

private lemma cross_id_1d (a b c d x u v p q : ℝ)
    (huv : u + v = 1) (hpq : p + q = 1)
    (hx1 : u * a + v * b = x) (hx2 : p * c + q * d = x) :
    p * ((c - a) * (c - b)) + q * ((d - a) * (d - b)) +
    u * ((a - c) * (a - d)) + v * ((b - c) * (b - d)) = 0 := by
  have hv : v = 1 - u := by linarith
  have hq : q = 1 - p := by linarith
  subst hv hq
  have hdiff : u * a + (1 - u) * b - (p * c + (1 - p) * d) = 0 := by linarith
  linear_combination (a + b - c - d) * hdiff

private lemma alice_connected (bob : Set ℝ²) (hbob : ValidBobSet bob) :
    ∀ A ∈ bob, ∀ B ∈ bob, ReflTransGen (hasRoad aliceStrat bob) A B := by
  have hdist : ∀ X ∈ bob, ∀ Y ∈ bob, X ≠ Y → 1 < dist X Y := hbob.2.1
  suffices h : ∀ n : ℕ, ∀ A ∈ bob, ∀ B ∈ bob,
      dist A B ^ 2 < (n : ℝ) → ReflTransGen (hasRoad aliceStrat bob) A B by
    intro A hA B hB
    obtain ⟨n, hn⟩ := exists_nat_gt (dist A B ^ 2)
    exact h n A hA B hB hn
  intro n
  induction n with
  | zero =>
    intro A _ B _ hlt
    have h0 : 0 ≤ dist A B ^ 2 := sq_nonneg _
    simp at hlt
    linarith
  | succ n ih =>
    intro A hA B hB hlt
    by_cases hAB : A = B
    · subst hAB; exact ReflTransGen.refl
    · by_cases hroad : hasRoad aliceStrat bob A B
      · exact ReflTransGen.single hroad
      · simp only [hasRoad, not_forall] at hroad
        rcases hroad with ⟨C, hC, hCA, hCB, hno⟩
        have hdot : dot2 (C - A) (C - B) ≤ 0 := by
          by_contra hpos
          push_neg at hpos
          exact hno ((exists_R_iff hAB).mpr hpos)
        have hpyth : dist A B ^ 2 = dist C A ^ 2 + dist C B ^ 2 - 2 * dot2 (C - A) (C - B) := by
          rw [dist_sq_eq_coords, dist_sq_eq_coords, dist_sq_eq_coords]
          simp only [dot2, PiLp.sub_apply]
          ring
        have hCA1 : 1 < dist C A := hdist C hC A hA hCA
        have hCB1 : 1 < dist C B := hdist C hC B hB hCB
        have hCA_sq : 1 < dist C A ^ 2 := by nlinarith
        have hCB_sq : 1 < dist C B ^ 2 := by nlinarith
        have hlt_AC : dist A C ^ 2 < (n : ℝ) := by
          rw [dist_comm]
          push_cast at hlt
          linarith
        have hlt_CB : dist C B ^ 2 < (n : ℝ) := by
          push_cast at hlt
          linarith
        exact ReflTransGen.trans (ih A hA C hC hlt_AC) (ih C hC B hB hlt_CB)

private lemma alice_noncross (bob : Set ℝ²) :
    ∀ A ∈ bob, ∀ B ∈ bob, ∀ C ∈ bob, ∀ D ∈ bob,
      [A, B, C, D].Nodup → hasRoad aliceStrat bob A B → hasRoad aliceStrat bob C D →
      (openSegment ℝ A B) ∩ (openSegment ℝ C D) = ∅ := by
  intro A hA B hB C hC D hD hnodup hAB hCD
  rw [Set.eq_empty_iff_forall_notMem]
  intro X ⟨hX1, hX2⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnodup
  rcases hnodup with ⟨⟨hneAB, hneAC, hneAD⟩, ⟨hneBC, hneBD⟩, hneCD⟩
  have hdC : 0 < dot2 (C - A) (C - B) :=
    (exists_R_iff hneAB).mp (hAB C hC (Ne.symm hneAC) (Ne.symm hneBC))
  have hdD : 0 < dot2 (D - A) (D - B) :=
    (exists_R_iff hneAB).mp (hAB D hD (Ne.symm hneAD) (Ne.symm hneBD))
  have hdA : 0 < dot2 (A - C) (A - D) :=
    (exists_R_iff hneCD).mp (hCD A hA hneAC hneAD)
  have hdB : 0 < dot2 (B - C) (B - D) :=
    (exists_R_iff hneCD).mp (hCD B hB hneBC hneBD)
  rcases hX1 with ⟨u, v, hu, hv, huv, hXAB⟩
  rcases hX2 with ⟨p, q, hp, hq, hpq, hXCD⟩
  have hXAB0 : u * A 0 + v * B 0 = X 0 := by
    simpa using congrArg (fun z : ℝ² => z 0) hXAB
  have hXAB1 : u * A 1 + v * B 1 = X 1 := by
    simpa using congrArg (fun z : ℝ² => z 1) hXAB
  have hXCD0 : p * C 0 + q * D 0 = X 0 := by
    simpa using congrArg (fun z : ℝ² => z 0) hXCD
  have hXCD1 : p * C 1 + q * D 1 = X 1 := by
    simpa using congrArg (fun z : ℝ² => z 1) hXCD
  have h0 := cross_id_1d (A 0) (B 0) (C 0) (D 0) (X 0) u v p q huv hpq hXAB0 hXCD0
  have h1 := cross_id_1d (A 1) (B 1) (C 1) (D 1) (X 1) u v p q huv hpq hXAB1 hXCD1
  have hsum : p * dot2 (C - A) (C - B) + q * dot2 (D - A) (D - B) +
      u * dot2 (A - C) (A - D) + v * dot2 (B - C) (B - D) = 0 := by
    simp only [dot2, PiLp.sub_apply]
    linarith
  have hpos : 0 < p * dot2 (C - A) (C - B) + q * dot2 (D - A) (D - B) +
      u * dot2 (A - C) (A - D) + v * dot2 (B - C) (B - D) := by
    nlinarith
  linarith

-- We want to prove that Alice has a winning strategy
theorem PBAdvanced027 : AliceHasWinningStrategy :=
  ⟨aliceStrat, fun bob hbob => ⟨alice_connected bob hbob, alice_noncross bob⟩⟩
