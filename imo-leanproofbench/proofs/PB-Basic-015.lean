import Mathlib

-- Adrian is lining up $n \geq 2$ toy cars in a row. Each car has a width and length, and no two cars have the same width or length. Initially, the cars are arranged in increasing order of length from left to right. Adrian repeatedly does the following: he chooses some two adjacent cars where the left car is shorter in length and greater in width than the right car, and he swaps them. He keeps doing this until no further moves are possible. Prove that no matter how Adrian chooses his swaps, the procedure will eventually terminate, and in the end, the cars will be sorted in increasing order of width from left to right.

structure Car where (width length : Nat)

def Cars (n : ℕ) := Fin n → Car

variable {n : ℕ}

-- 1. Setup: Initial Conditions
structure Cars.IniCond (cars : Cars n) : Prop where
  distinct_width : (Car.width ∘ cars).Injective
  distinct_length : (Car.length ∘ cars).Injective
  increasing_length : Monotone (Car.length ∘ cars)

-- 2. Setup: The Swap Move
structure Cars.Swap (cars : Cars n) where
  (i1 i2 : Fin n)
  adjacent : i1.val + 1 = i2.val
  shorter_length : (cars i1).length < (cars i2).length
  greater_width : (cars i1).width > (cars i2).width

def Cars.Swap.apply {cars : Cars n} (step : Swap cars) : Cars n :=
  cars ∘ Equiv.swap step.i1 step.i2

-- The relation: `next` is reachable from `prev` via one swap
def Cars.swapRel (prev next : Cars n) : Prop :=
  ∃ step : prev.Swap, step.apply = next

private def widthInvSet (cars : Cars n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ (cars p.2).width < (cars p.1).width

private lemma swap_lt_iff_of_adj {i1 i2 a b : Fin n} (hadj : i1.val + 1 = i2.val)
    (hne : (a, b) ≠ (i1, i2)) (hab : a < b) :
    Equiv.swap i1 i2 a < Equiv.swap i1 i2 b := by
  have hi12 : i1 ≠ i2 := by
    intro h; subst h; omega
  by_cases ha1 : a = i1
  · rcases ha1 with rfl
    have hb2 : b ≠ i2 := fun h => hne (by simp [h])
    have hb1 : b ≠ a := ne_of_gt hab
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
    change i2.val < b.val
    have : a.val < b.val := hab
    have : b.val ≠ i2.val := fun h => hb2 (Fin.ext h)
    omega
  · by_cases ha2 : a = i2
    · rcases ha2 with rfl
      have hb1 : b ≠ i1 := by
        intro h; rw [h] at hab; change a.val < i1.val at hab; omega
      have hb2 : b ≠ a := ne_of_gt hab
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
      change i1.val < b.val
      have : a.val < b.val := hab
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
      by_cases hb1 : b = i1
      · rcases hb1 with rfl
        rw [Equiv.swap_apply_left]
        change a.val < i2.val
        have : a.val < b.val := hab
        omega
      · by_cases hb2 : b = i2
        · rcases hb2 with rfl
          rw [Equiv.swap_apply_right]
          change a.val < i1.val
          have : a.val < b.val := hab
          have : a.val ≠ i1.val := fun h => ha1 (Fin.ext h)
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]
          exact hab

private lemma widthInv_lt_of_swap {prev next : Cars n} (h : Cars.swapRel prev next) :
    (widthInvSet next).card < (widthInvSet prev).card := by
  rcases h with ⟨step, rfl⟩
  let σ := Equiv.swap step.i1 step.i2
  have hmem : (step.i1, step.i2) ∈ widthInvSet prev := by
    simp only [widthInvSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hadj := step.adjacent
    exact ⟨by change step.i1.val < step.i2.val; omega, step.greater_width⟩
  have hcard_le : (widthInvSet step.apply).card ≤ ((widthInvSet prev).erase (step.i1, step.i2)).card := by
    apply Finset.card_le_card_of_injOn (Prod.map σ σ)
    · intro p hp
      simp only [Finset.mem_coe, widthInvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hne : p ≠ (step.i1, step.i2) := by
        intro heq
        subst heq
        simp only [Cars.Swap.apply, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hp
        have := step.greater_width
        omega
      have hlt : σ p.1 < σ p.2 := swap_lt_iff_of_adj step.adjacent hne hp.1
      have hne' : (σ p.1, σ p.2) ≠ (step.i1, step.i2) := by
        intro heq
        have h1 : σ p.1 = step.i1 := congrArg Prod.fst heq
        have h2 : σ p.2 = step.i2 := congrArg Prod.snd heq
        have hp1 : p.1 = step.i2 := by simpa [σ] using congrArg σ h1
        have hp2 : p.2 = step.i1 := by simpa [σ] using congrArg σ h2
        have hplt : p.1.val < p.2.val := hp.1
        have hadj := step.adjacent
        rw [hp1, hp2] at hplt
        omega
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨hne', ?_⟩
      simp only [widthInvSet, Finset.mem_filter, Finset.mem_univ, true_and, Prod.map_apply]
      exact ⟨hlt, hp.2⟩
    · intro p _ q _ hpq
      have h1 : σ p.1 = σ q.1 := congrArg Prod.fst hpq
      have h2 : σ p.2 = σ q.2 := congrArg Prod.snd hpq
      exact Prod.ext (σ.injective h1) (σ.injective h2)
  have herase : ((widthInvSet prev).erase (step.i1, step.i2)).card < (widthInvSet prev).card :=
    Finset.card_erase_lt_of_mem hmem
  omega

private structure CarsInv (cars : Cars n) : Prop where
  distinct_length : (Car.length ∘ cars).Injective
  no_both_desc : ∀ i j : Fin n, i < j → ¬ ((cars j).length < (cars i).length ∧ (cars j).width < (cars i).width)

private lemma carsInv_of_ini {start : Cars n} (ini : start.IniCond) : CarsInv start where
  distinct_length := ini.distinct_length
  no_both_desc := by
    intro i j hij ⟨hlen, _⟩
    have := ini.increasing_length (le_of_lt hij)
    simp only [Function.comp_apply] at this
    omega

private lemma carsInv_step {prev next : Cars n} (hinv : CarsInv prev) (hstep : Cars.swapRel prev next) :
    CarsInv next := by
  rcases hstep with ⟨step, rfl⟩
  let σ := Equiv.swap step.i1 step.i2
  refine ⟨?_, ?_⟩
  · exact hinv.distinct_length.comp σ.injective
  · intro i j hij ⟨hlen, hwid⟩
    by_cases hne : (i, j) = (step.i1, step.i2)
    · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩
      simp only [Cars.Swap.apply, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hwid
      have := step.greater_width
      omega
    · have hlt : σ i < σ j := swap_lt_iff_of_adj step.adjacent hne hij
      exact hinv.no_both_desc (σ i) (σ j) hlt ⟨hlen, hwid⟩

private lemma carsInv_rtc {start final : Cars n} (hinv : CarsInv start)
    (hreach : Relation.ReflTransGen Cars.swapRel start final) : CarsInv final := by
  induction hreach with
  | refl => exact hinv
  | tail _ hstep ih => exact carsInv_step ih hstep

-- 3. The Combined Theorem
theorem PBBasic015
  (start : Cars n)
  (ini : start.IniCond) :
  -- Part 1: Termination (No infinite chain of swaps starts from `start`)
  (Acc (fun next prev => Cars.swapRel prev next) start) ∧
  -- Part 2: Correctness (Any reachable state with no moves left is sorted)
  (∀ final, Relation.ReflTransGen Cars.swapRel start final →
    IsEmpty final.Swap → Monotone (Car.width ∘ final)) := by
  constructor
  · have hwf : WellFounded (fun next prev : Cars n => Cars.swapRel prev next) := by
      refine Subrelation.wf (r := InvImage (· < ·) (fun c : Cars n => (widthInvSet c).card)) ?_
        (InvImage.wf _ Nat.lt_wfRel.wf)
      intro next prev h
      exact widthInv_lt_of_swap h
    exact hwf.apply start
  · intro final hreach hempty
    have hinv : CarsInv final := carsInv_rtc (carsInv_of_ini ini) hreach
    have hadj : ∀ (i1 i2 : Fin n), i1.val + 1 = i2.val → (final i1).width ≤ (final i2).width := by
      intro i1 i2 h12
      by_contra hgt
      push_neg at hgt
      have hlt : i1 < i2 := by change i1.val < i2.val; omega
      have hnotlen : ¬ (final i2).length < (final i1).length := fun hl =>
        hinv.no_both_desc i1 i2 hlt ⟨hl, hgt⟩
      have hne : (final i1).length ≠ (final i2).length := by
        intro heq
        have : i1 = i2 := hinv.distinct_length heq
        subst this; omega
      have hlen : (final i1).length < (final i2).length := by omega
      exact hempty.false ⟨i1, i2, h12, hlen, hgt⟩
    intro i j hij
    change (final i).width ≤ (final j).width
    have hstep : ∀ d (k : Fin n) (hk : k.val + d < n),
        (final k).width ≤ (final ⟨k.val + d, hk⟩).width := by
      intro d
      induction d with
      | zero => intro k hk; exact le_rfl
      | succ d ih =>
        intro k hk
        have hk' : k.val + d < n := by omega
        calc (final k).width
            ≤ (final ⟨k.val + d, hk'⟩).width := ih k hk'
          _ ≤ (final ⟨k.val + d + 1, hk⟩).width := hadj ⟨k.val + d, hk'⟩ ⟨k.val + d + 1, hk⟩ rfl
    have hval : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
    have h1 := hstep (j.val - i.val) i (by rw [hval]; exact j.isLt)
    have hfin : (⟨i.val + (j.val - i.val), by rw [hval]; exact j.isLt⟩ : Fin n) = j := Fin.ext hval
    rwa [hfin] at h1
