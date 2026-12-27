import Mathlib

private noncomputable def alpha19 : ℂ := (1 + (Real.sqrt 19) * Complex.I) / 2

private lemma alpha19_sq : alpha19 ^ 2 = alpha19 - 5 := by
  have h19 : (Real.sqrt 19 : ℂ) ^ 2 = 19 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  dsimp [alpha19]
  ring_nf
  rw [Complex.I_sq]
  linear_combination -(1 / 4 : ℂ) * h19

@[ext]
private structure Z19 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace Z19

private instance : Zero Z19 := ⟨⟨0, 0⟩⟩
private instance : One Z19 := ⟨⟨1, 0⟩⟩
private instance : Add Z19 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg Z19 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private instance : Sub Z19 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
private instance : Mul Z19 :=
  ⟨fun x y => ⟨x.a * y.a - 5 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩

@[simp] private lemma zero_a : (0 : Z19).a = 0 := rfl
@[simp] private lemma zero_b : (0 : Z19).b = 0 := rfl
@[simp] private lemma one_a : (1 : Z19).a = 1 := rfl
@[simp] private lemma one_b : (1 : Z19).b = 0 := rfl
@[simp] private lemma add_a (x y : Z19) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma add_b (x y : Z19) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma neg_a (x : Z19) : (-x).a = -x.a := rfl
@[simp] private lemma neg_b (x : Z19) : (-x).b = -x.b := rfl
@[simp] private lemma sub_a (x y : Z19) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma sub_b (x y : Z19) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma mul_a (x y : Z19) : (x * y).a = x.a * y.a - 5 * x.b * y.b := rfl
@[simp] private lemma mul_b (x y : Z19) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

private instance : CommRing Z19 where
  nsmul n x := ⟨n • x.a, n • x.b⟩
  zsmul n x := ⟨n • x.a, n • x.b⟩
  npow := npowRec
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc x y z := by apply Z19.ext <;> simp [add_assoc]
  zero_add x := by apply Z19.ext <;> simp
  add_zero x := by apply Z19.ext <;> simp
  nsmul_zero x := by apply Z19.ext <;> simp
  nsmul_succ n x := by apply Z19.ext <;> simp [add_smul, add_comm]
  add_comm x y := by apply Z19.ext <;> simp [add_comm]
  neg_add_cancel x := by apply Z19.ext <;> simp
  sub_eq_add_neg x y := by apply Z19.ext <;> simp [sub_eq_add_neg]
  zsmul_zero' x := by apply Z19.ext <;> simp
  zsmul_succ' n x := by
    apply Z19.ext <;> simp only [add_a, add_b, zsmul_eq_mul] <;> push_cast <;> ring
  zsmul_neg' n x := by
    apply Z19.ext <;> simp only [neg_a, neg_b, zsmul_eq_mul, Int.negSucc_eq] <;> push_cast <;> ring
  mul_assoc x y z := by apply Z19.ext <;> simp <;> ring
  one_mul x := by apply Z19.ext <;> simp
  mul_one x := by apply Z19.ext <;> simp
  mul_comm x y := by apply Z19.ext <;> simp <;> ring
  left_distrib x y z := by apply Z19.ext <;> simp <;> ring
  right_distrib x y z := by apply Z19.ext <;> simp <;> ring
  zero_mul x := by apply Z19.ext <;> simp
  mul_zero x := by apply Z19.ext <;> simp
  natCast_zero := by apply Z19.ext <;> simp
  natCast_succ n := by apply Z19.ext <;> simp
  intCast_ofNat n := by apply Z19.ext <;> rfl
  intCast_negSucc n := by
    apply Z19.ext
    · change Int.negSucc n = -((n + 1 : ℕ) : ℤ); omega
    · change (0 : ℤ) = -0; simp

private def conj (x : Z19) : Z19 := ⟨x.a + x.b, -x.b⟩
private def norm (x : Z19) : ℤ := x.a ^ 2 + x.a * x.b + 5 * x.b ^ 2
private def natNorm (x : Z19) : ℕ := x.norm.toNat

private lemma norm_nonneg (x : Z19) : 0 ≤ x.norm := by
  have h : 4 * x.norm = (2 * x.a + x.b) ^ 2 + 19 * x.b ^ 2 := by
    dsimp [norm]; ring
  nlinarith only [h, sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]

private lemma norm_eq_zero_iff (x : Z19) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h0
    have h : 4 * x.norm = (2 * x.a + x.b) ^ 2 + 19 * x.b ^ 2 := by
      dsimp [norm]; ring
    have hb : x.b = 0 := by nlinarith only [h, h0, sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]
    have ha : x.a = 0 := by nlinarith only [h, h0, hb, sq_nonneg (2 * x.a + x.b)]
    apply Z19.ext <;> simp [ha, hb]
  · rintro rfl; simp [norm]

private lemma norm_pos_of_ne_zero {x : Z19} (hx : x ≠ 0) : 0 < x.norm := by
  have h1 := norm_nonneg x
  have h2 : x.norm ≠ 0 := fun h => hx ((norm_eq_zero_iff x).mp h)
  omega

private lemma norm_mul (x y : Z19) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_a, mul_b]
  ring

private lemma norm_conj (x : Z19) : x.conj.norm = x.norm := by
  simp only [norm, conj]
  ring

private lemma mul_conj (x : Z19) : x * x.conj = ⟨x.norm, 0⟩ := by
  apply Z19.ext <;> simp [conj, norm] <;> ring

private def embed (x : Z19) : ℚ × ℚ :=
  ((x.a : ℚ) + (x.b : ℚ) / 2, (x.b : ℚ) / 2)

private lemma embed_add (x y : Z19) :
    (embed (x + y)).1 = (embed x).1 + (embed y).1 ∧
    (embed (x + y)).2 = (embed x).2 + (embed y).2 := by
  constructor <;> (dsimp [embed]; push_cast; ring)

private lemma embed_mul (x y : Z19) :
    (embed (x * y)).1 = (embed x).1 * (embed y).1 - 19 * (embed x).2 * (embed y).2 ∧
    (embed (x * y)).2 = (embed x).1 * (embed y).2 + (embed x).2 * (embed y).1 := by
  constructor <;> (dsimp [embed]; push_cast; ring)

private lemma embed_norm (x : Z19) :
    (x.norm : ℚ) = (embed x).1 ^ 2 + 19 * (embed x).2 ^ 2 := by
  dsimp [norm, embed]
  push_cast
  ring

private lemma embed_inj {x y : Z19} (h : embed x = embed y) : x = y := by
  have h1 : (x.a : ℚ) + (x.b : ℚ) / 2 = (y.a : ℚ) + (y.b : ℚ) / 2 := congrArg Prod.fst h
  have h2 : (x.b : ℚ) / 2 = (y.b : ℚ) / 2 := congrArg Prod.snd h
  have hb : x.b = y.b := by exact_mod_cast (by linarith only [h2] : (x.b : ℚ) = (y.b : ℚ))
  have ha : x.a = y.a := by exact_mod_cast (by linarith only [h1, h2] : (x.a : ℚ) = (y.a : ℚ))
  apply Z19.ext <;> assumption

private lemma embed_mul_sub_scale (s t p : Z19) (D : ℤ) (hD : (D : ℚ) ≠ 0) :
    let u : ℚ := (embed p).1 / (D : ℚ)
    let v : ℚ := (embed p).2 / (D : ℚ)
    let us : ℚ := (embed s).1
    let vs : ℚ := (embed s).2
    let ut : ℚ := (embed t).1
    let vt : ℚ := (embed t).2
    embed (s * p - t * ⟨D, 0⟩) =
      ((D : ℚ) * (us * u - 19 * vs * v - ut), (D : ℚ) * (us * v + vs * u - vt)) := by
  dsimp only [embed]
  apply Prod.ext
  · simp only [sub_a, sub_b, mul_a, mul_b]
    push_cast
    field_simp [hD]
    ring
  · simp only [sub_a, sub_b, mul_a, mul_b]
    push_cast
    field_simp [hD]
    ring

private lemma shift_eval (s t1 c : Z19) (u v : ℚ) :
    let u' := u - (embed t1).1
    let v' := v - (embed t1).2
    (embed s).1 * u - 19 * (embed s).2 * v - (embed (s * t1 + c)).1 =
      (embed s).1 * u' - 19 * (embed s).2 * v' - (embed c).1 ∧
    (embed s).1 * v + (embed s).2 * u - (embed (s * t1 + c)).2 =
      (embed s).1 * v' + (embed s).2 * u' - (embed c).2 := by
  have h1 := embed_add (s * t1) c
  have h2 := embed_mul s t1
  constructor
  · rw [h1.1, h2.1]; ring
  · rw [h1.2, h2.2]; ring

private lemma quarter_cases (u v : ℚ) (t1 : Z19)
    (hu_lo : -1 / 2 ≤ u - (embed t1).1) (hu_hi : u - (embed t1).1 ≤ 1 / 2)
    (hv_lo : -1 / 4 ≤ v - (embed t1).2) (hv_hi : v - (embed t1).2 ≤ 1 / 4)
    (hv_abs : v - (embed t1).2 > 3 / 16 ∨ v - (embed t1).2 < -3 / 16)
    (a0 b0 : ℤ)
    (hq1 : 2 * (u - (embed t1).1) = (a0 : ℚ) + (b0 : ℚ) / 2)
    (hq2 : 2 * (v - (embed t1).2) = (b0 : ℚ) / 2) :
    ∃ s t : Z19,
      let U := (embed s).1 * u - 19 * (embed s).2 * v - (embed t).1
      let V := (embed s).1 * v + (embed s).2 * u - (embed t).2
      (U ≠ 0 ∨ V ≠ 0) ∧ U ^ 2 + 19 * V ^ 2 < 1 := by
  have hb_cases : b0 = 1 ∨ b0 = -1 := by
    have hb_le : b0 ≤ 1 := by exact_mod_cast (by linarith only [hv_hi, hq2] : (b0 : ℚ) ≤ 1)
    have hb_ge : -1 ≤ b0 := by exact_mod_cast (by linarith only [hv_lo, hq2] : (-1 : ℚ) ≤ (b0 : ℚ))
    have hb_ne : b0 ≠ 0 := by
      intro h0; subst h0
      rcases hv_abs with h | h <;> linarith only [h, hq2]
    omega
  rcases hb_cases with rfl | rfl
  · norm_num at hq1 hq2
    have ha_cases : a0 = 0 ∨ a0 = -1 := by
      have hlo : -2 < a0 := by exact_mod_cast (by linarith only [hu_lo, hq1] : (-2 : ℚ) < (a0 : ℚ))
      have hhi : a0 < 1 := by exact_mod_cast (by linarith only [hu_hi, hq1] : (a0 : ℚ) < 1)
      omega
    rcases ha_cases with rfl | rfl
    · have hu_val : u - (embed t1).1 = 1 / 4 := by norm_num at hq1; linarith only [hq1]
      have hv_val : v - (embed t1).2 = 1 / 4 := by linarith only [hq2]
      refine ⟨⟨1, -1⟩, ⟨1, -1⟩ * t1 + ⟨2, 0⟩, ?_, ?_⟩
      · have hs := shift_eval ⟨1, -1⟩ t1 ⟨2, 0⟩ u v
        left; rw [hs.1, hu_val, hv_val]; norm_num [embed]
      · have hs := shift_eval ⟨1, -1⟩ t1 ⟨2, 0⟩ u v
        rw [hs.1, hs.2, hu_val, hv_val]; norm_num [embed]
    · have hu_val : u - (embed t1).1 = -1 / 4 := by norm_num at hq1; linarith only [hq1]
      have hv_val : v - (embed t1).2 = 1 / 4 := by linarith only [hq2]
      refine ⟨⟨0, 1⟩, ⟨0, 1⟩ * t1 + ⟨-2, 0⟩, ?_, ?_⟩
      · have hs := shift_eval ⟨0, 1⟩ t1 ⟨-2, 0⟩ u v
        left; rw [hs.1, hu_val, hv_val]; norm_num [embed]
      · have hs := shift_eval ⟨0, 1⟩ t1 ⟨-2, 0⟩ u v
        rw [hs.1, hs.2, hu_val, hv_val]; norm_num [embed]
  · norm_num at hq1 hq2
    have ha_cases : a0 = 0 ∨ a0 = 1 := by
      have hlo : -1 < a0 := by exact_mod_cast (by linarith only [hu_lo, hq1] : (-1 : ℚ) < (a0 : ℚ))
      have hhi : a0 < 2 := by exact_mod_cast (by linarith only [hu_hi, hq1] : (a0 : ℚ) < 2)
      omega
    rcases ha_cases with rfl | rfl
    · have hu_val : u - (embed t1).1 = -1 / 4 := by norm_num at hq1; linarith only [hq1]
      have hv_val : v - (embed t1).2 = -1 / 4 := by linarith only [hq2]
      refine ⟨⟨1, -1⟩, ⟨1, -1⟩ * t1 + ⟨-2, 0⟩, ?_, ?_⟩
      · have hs := shift_eval ⟨1, -1⟩ t1 ⟨-2, 0⟩ u v
        left; rw [hs.1, hu_val, hv_val]; norm_num [embed]
      · have hs := shift_eval ⟨1, -1⟩ t1 ⟨-2, 0⟩ u v
        rw [hs.1, hs.2, hu_val, hv_val]; norm_num [embed]
    · have hu_val : u - (embed t1).1 = 1 / 4 := by norm_num at hq1; linarith only [hq1]
      have hv_val : v - (embed t1).2 = -1 / 4 := by linarith only [hq2]
      refine ⟨⟨0, 1⟩, ⟨0, 1⟩ * t1 + ⟨2, 0⟩, ?_, ?_⟩
      · have hs := shift_eval ⟨0, 1⟩ t1 ⟨2, 0⟩ u v
        left; rw [hs.1, hu_val, hv_val]; norm_num [embed]
      · have hs := shift_eval ⟨0, 1⟩ t1 ⟨2, 0⟩ u v
        rw [hs.1, hs.2, hu_val, hv_val]; norm_num [embed]

private lemma rational_step (u v : ℚ) (hnot : ∀ q : Z19, (u, v) ≠ embed q) :
    ∃ s t : Z19,
      let U := (embed s).1 * u - 19 * (embed s).2 * v - (embed t).1
      let V := (embed s).1 * v + (embed s).2 * u - (embed t).2
      (U ≠ 0 ∨ V ≠ 0) ∧ U ^ 2 + 19 * V ^ 2 < 1 := by
  set n : ℤ := ⌊2 * v + 1 / 2⌋
  set m : ℤ := ⌊u - (n : ℚ) / 2 + 1 / 2⌋
  set t1 : Z19 := ⟨m, n⟩
  set u' : ℚ := u - (embed t1).1
  set v' : ℚ := v - (embed t1).2
  have hv_lo : -1 / 4 ≤ v' := by
    have h : (n : ℚ) ≤ 2 * v + 1 / 2 := Int.floor_le (2 * v + 1 / 2)
    change -1 / 4 ≤ v - (n : ℚ) / 2
    linarith only [h]
  have hv_hi : v' ≤ 1 / 4 := by
    have h : 2 * v + 1 / 2 < (n : ℚ) + 1 := Int.lt_floor_add_one (2 * v + 1 / 2)
    change v - (n : ℚ) / 2 ≤ 1 / 4
    linarith only [h]
  have hu_lo : -1 / 2 ≤ u' := by
    have h : (m : ℚ) ≤ u - (n : ℚ) / 2 + 1 / 2 := Int.floor_le (u - (n : ℚ) / 2 + 1 / 2)
    change -1 / 2 ≤ u - ((m : ℚ) + (n : ℚ) / 2)
    linarith only [h]
  have hu_hi : u' ≤ 1 / 2 := by
    have h : u - (n : ℚ) / 2 + 1 / 2 < (m : ℚ) + 1 := Int.lt_floor_add_one (u - (n : ℚ) / 2 + 1 / 2)
    change u - ((m : ℚ) + (n : ℚ) / 2) ≤ 1 / 2
    linarith only [h]
  have hne' : u' ≠ 0 ∨ v' ≠ 0 := by
    by_contra h
    push_neg at h
    apply hnot t1
    apply Prod.ext
    · exact sub_eq_zero.mp h.1
    · exact sub_eq_zero.mp h.2
  by_cases h1 : u' ^ 2 + 19 * v' ^ 2 < 1
  · refine ⟨1, t1, ?_, ?_⟩
    · have hU : (embed 1).1 * u - 19 * (embed 1).2 * v - (embed t1).1 = u' := by
        dsimp [embed, u']; norm_num
      have hV : (embed 1).1 * v + (embed 1).2 * u - (embed t1).2 = v' := by
        dsimp [embed, v']; norm_num
      rw [hU, hV]; exact hne'
    · have hU : (embed 1).1 * u - 19 * (embed 1).2 * v - (embed t1).1 = u' := by
        dsimp [embed, u']; norm_num
      have hV : (embed 1).1 * v + (embed 1).2 * u - (embed t1).2 = v' := by
        dsimp [embed, v']; norm_num
      rw [hU, hV]; exact h1
  · push_neg at h1
    have hv_abs : v' > 3 / 16 ∨ v' < -3 / 16 := by
      have hu2 : u' ^ 2 ≤ 1 / 4 := by
        have hmul : (u' - 1 / 2) * (u' + 1 / 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith only [hu_hi]) (by linarith only [hu_lo])
        linarith only [hmul]
      have h316 : 19 * (3 / 16 : ℚ) ^ 2 < 3 / 4 := by norm_num
      have h34 : (3 : ℚ) / 4 ≤ 19 * v' ^ 2 := by
        have hstep : 1 ≤ (1 : ℚ) / 4 + 19 * v' ^ 2 := le_trans h1 (add_le_add_right hu2 _)
        have hsub := sub_le_sub_right hstep (1 / 4 : ℚ)
        norm_num at hsub
        exact hsub
      have h19 : 19 * (3 / 16 : ℚ) ^ 2 < 19 * v' ^ 2 := lt_of_lt_of_le h316 h34
      have hv2 : (3 / 16 : ℚ) ^ 2 < v' ^ 2 := lt_of_mul_lt_mul_left h19 (by norm_num)
      by_cases hp : 0 ≤ v'
      · left
        by_contra hle; push_neg at hle
        have hmul : (v' - 3 / 16) * (v' + 3 / 16) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (add_nonneg hp (by norm_num))
        linarith only [hv2, hmul]
      · right
        push_neg at hp
        by_contra hge; push_neg at hge
        have hmul : (v' - 3 / 16) * (v' + 3 / 16) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_trans hp.le (by norm_num)))
            (by linarith only [hge])
        linarith only [hv2, hmul]
    by_cases h2 : ∃ q : Z19, (2 * u', 2 * v') = embed q
    · rcases h2 with ⟨⟨a0, b0⟩, hq⟩
      exact quarter_cases u v t1 hu_lo hu_hi hv_lo hv_hi hv_abs a0 b0
        (congrArg Prod.fst hq) (congrArg Prod.snd hq)
    · set ε : ℤ := if 0 ≤ v' then 1 else -1
      set k : ℤ := ⌊2 * u' - (ε : ℚ) / 2 + 1 / 2⌋
      set s : Z19 := ⟨2, 0⟩
      set t : Z19 := ⟨2, 0⟩ * t1 + ⟨k, ε⟩
      have hs := shift_eval s t1 ⟨k, ε⟩ u v
      have hU_eq : (embed s).1 * u - 19 * (embed s).2 * v - (embed t).1 =
          2 * u' - ((k : ℚ) + (ε : ℚ) / 2) := by
        rw [hs.1]; dsimp only [s, u', embed]; push_cast; ring
      have hV_eq : (embed s).1 * v + (embed s).2 * u - (embed t).2 =
          2 * v' - (ε : ℚ) / 2 := by
        rw [hs.2]; dsimp only [s, v', embed]; push_cast; ring
      refine ⟨s, t, ?_, ?_⟩
      · rw [hU_eq, hV_eq]
        by_contra h0
        push_neg at h0
        apply h2
        refine ⟨⟨k, ε⟩, ?_⟩
        apply Prod.ext
        · dsimp [embed]; linarith only [h0.1]
        · dsimp [embed]; linarith only [h0.2]
      · rw [hU_eq, hV_eq]
        set U' : ℚ := 2 * u' - ((k : ℚ) + (ε : ℚ) / 2)
        set V' : ℚ := 2 * v' - (ε : ℚ) / 2
        have hU_lo : -1 / 2 ≤ U' := by
          have h : (k : ℚ) ≤ 2 * u' - (ε : ℚ) / 2 + 1 / 2 := Int.floor_le (2 * u' - (ε : ℚ) / 2 + 1 / 2)
          dsimp only [U']; linarith only [h]
        have hU_hi : U' ≤ 1 / 2 := by
          have h : 2 * u' - (ε : ℚ) / 2 + 1 / 2 < (k : ℚ) + 1 := Int.lt_floor_add_one (2 * u' - (ε : ℚ) / 2 + 1 / 2)
          dsimp only [U']; linarith only [h]
        have hU2 : U' ^ 2 ≤ 1 / 4 := by
          have hmul : (U' - 1 / 2) * (U' + 1 / 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith only [hU_hi]) (by linarith only [hU_lo])
          linarith only [hmul]
        have hV_lo : -(1 / 8 : ℚ) < V' := by
          dsimp only [V', ε]
          split_ifs with hpos
          · rcases hv_abs with h | h
            · norm_num; linarith only [h]
            · exfalso
              have hneg : (0 : ℚ) < -3 / 16 := lt_of_le_of_lt hpos h
              norm_num at hneg
          · norm_num; linarith only [hv_lo]
        have hV_hi : V' < 1 / 8 := by
          dsimp only [V', ε]
          split_ifs with hpos
          · norm_num; linarith only [hv_hi]
          · push_neg at hpos
            rcases hv_abs with h | h
            · exfalso
              have hpos' : (3 / 16 : ℚ) < 0 := lt_trans h hpos
              norm_num at hpos'
            · norm_num; linarith only [h]
        have hV2 : V' ^ 2 < 1 / 64 := by
          have hmul : (V' - 1 / 8) * (V' + 1 / 8) < 0 :=
            mul_neg_of_neg_of_pos (by linarith only [hV_hi]) (by linarith only [hV_lo])
          linarith only [hmul]
        calc U' ^ 2 + 19 * V' ^ 2 < 1 / 4 + 19 * (1 / 64) := by linarith only [hU2, hV2]
          _ < 1 := by norm_num

private lemma dedekind_hasse (x y : Z19) (hy : y ≠ 0) (hndvd : ¬ y ∣ x) :
    ∃ s t : Z19, s * x - t * y ≠ 0 ∧ (s * x - t * y).norm < y.norm := by
  have hDpos : 0 < y.norm := norm_pos_of_ne_zero hy
  have hDqpos : (0 : ℚ) < (y.norm : ℚ) := by exact_mod_cast hDpos
  have hDqne : (y.norm : ℚ) ≠ 0 := ne_of_gt hDqpos
  set p := x * y.conj
  set u : ℚ := (embed p).1 / (y.norm : ℚ)
  set v : ℚ := (embed p).2 / (y.norm : ℚ)
  have hnot : ∀ q : Z19, (u, v) ≠ embed q := by
    intro q hq
    have hpq : p = q * ⟨y.norm, 0⟩ := by
      apply embed_inj
      have h1 : (embed p).1 / (y.norm : ℚ) = (embed q).1 := congrArg Prod.fst hq
      have h2 : (embed p).2 / (y.norm : ℚ) = (embed q).2 := congrArg Prod.snd hq
      apply Prod.ext
      · dsimp [embed] at h1 ⊢
        push_cast
        have h1' : (p.a : ℚ) + (p.b : ℚ) / 2 = ((q.a : ℚ) + (q.b : ℚ) / 2) * (y.norm : ℚ) :=
          (div_eq_iff hDqne).mp h1
        linarith only [h1']
      · dsimp [embed] at h2 ⊢
        push_cast
        have h2' : (p.b : ℚ) / 2 = ((q.b : ℚ) / 2) * (y.norm : ℚ) :=
          (div_eq_iff hDqne).mp h2
        linarith only [h2']
    have hmul : (x - q * y) * y.conj = 0 := by
      calc (x - q * y) * y.conj
          = x * y.conj - q * (y * y.conj) := by ring
        _ = p - q * ⟨y.norm, 0⟩ := by rw [mul_conj]
        _ = 0 := by rw [hpq, sub_self]
    have hnorm0 : (x - q * y).norm * y.norm = 0 := by
      have := congrArg norm hmul
      rw [norm_mul, norm_conj] at this
      simpa [norm] using this
    have hxn : (x - q * y).norm = 0 := (mul_eq_zero.mp hnorm0).resolve_right (ne_of_gt hDpos)
    have hxy : x - q * y = 0 := (norm_eq_zero_iff _).mp hxn
    exact hndvd ⟨q, by linear_combination hxy⟩
  obtain ⟨s, t, hneUV, hlt1⟩ := rational_step u v hnot
  refine ⟨s, t, ?_, ?_⟩
  · set w := s * p - t * ⟨y.norm, 0⟩
    have hw_eq : (s * x - t * y) * y.conj = w := by
      dsimp [w, p]
      rw [← mul_conj y]
      ring
    have hemb := embed_mul_sub_scale s t p y.norm hDqne
    intro h0
    have hw0 : w = 0 := by rw [← hw_eq, h0, zero_mul]
    have h0emb : embed w = (0, 0) := by rw [hw0]; simp [embed]
    rw [h0emb] at hemb
    have h1 : (y.norm : ℚ) * ((embed s).1 * u - 19 * (embed s).2 * v - (embed t).1) = 0 :=
      (congrArg Prod.fst hemb).symm
    have h2 : (y.norm : ℚ) * ((embed s).1 * v + (embed s).2 * u - (embed t).2) = 0 :=
      (congrArg Prod.snd hemb).symm
    rcases hneUV with hU | hV
    · exact hU ((mul_eq_zero.mp h1).resolve_left hDqne)
    · exact hV ((mul_eq_zero.mp h2).resolve_left hDqne)
  · set w := s * p - t * ⟨y.norm, 0⟩
    have hw_eq : (s * x - t * y) * y.conj = w := by
      dsimp [w, p]
      rw [← mul_conj y]
      ring
    have hemb := embed_mul_sub_scale s t p y.norm hDqne
    have hwnorm : (w.norm : ℚ) = (y.norm : ℚ) ^ 2 *
        (((embed s).1 * u - 19 * (embed s).2 * v - (embed t).1) ^ 2 +
          19 * ((embed s).1 * v + (embed s).2 * u - (embed t).2) ^ 2) := by
      rw [embed_norm, hemb]
      dsimp only
      ring
    have hwnorm_lt : (w.norm : ℚ) < (y.norm : ℚ) ^ 2 := by
      rw [hwnorm]
      have hsq : (0 : ℚ) < (y.norm : ℚ) ^ 2 := sq_pos_of_pos hDqpos
      have hm := mul_lt_mul_of_pos_left hlt1 hsq
      linarith only [hm]
    have hw_mul : w.norm = (s * x - t * y).norm * y.norm := by
      rw [← hw_eq, norm_mul, norm_conj]
    have hq_mul : (w.norm : ℚ) = ((s * x - t * y).norm : ℚ) * (y.norm : ℚ) := by
      exact_mod_cast hw_mul
    have hq_lt : ((s * x - t * y).norm : ℚ) * (y.norm : ℚ) < (y.norm : ℚ) * (y.norm : ℚ) := by
      linarith only [hwnorm_lt, hq_mul]
    have hq_lt' : ((s * x - t * y).norm : ℚ) < (y.norm : ℚ) :=
      lt_of_mul_lt_mul_right hq_lt (le_of_lt hDqpos)
    exact_mod_cast hq_lt'

private instance isPrincipalIdealRing : IsPrincipalIdealRing Z19 := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hbot : I = ⊥
  · subst hbot
    exact ⟨0, (Submodule.span_singleton_eq_bot.mpr rfl).symm⟩
  · have hex : ∃ n : ℕ, ∃ y : Z19, y ∈ I ∧ y ≠ 0 ∧ y.natNorm = n := by
      have hne : ∃ y : Z19, y ∈ I ∧ y ≠ 0 := by
        by_contra h
        push_neg at h
        apply hbot
        ext x
        simp only [Ideal.mem_bot]
        exact ⟨fun hx => h x hx, fun hx => hx ▸ I.zero_mem⟩
      rcases hne with ⟨y, hyI, hy0⟩
      exact ⟨y.natNorm, y, hyI, hy0, rfl⟩
    obtain ⟨y, hyI, hy0, hyn⟩ := Nat.find_spec hex
    refine ⟨y, ?_⟩
    apply le_antisymm
    · intro x hxI
      rw [Submodule.mem_span_singleton]
      by_contra hndvd
      have hndvd' : ¬ y ∣ x := by
        rintro ⟨q, rfl⟩
        exact hndvd ⟨q, mul_comm q y⟩
      obtain ⟨s, t, hz0, hzn⟩ := dedekind_hasse x y hy0 hndvd'
      have hzI : s * x - t * y ∈ I := I.sub_mem (I.mul_mem_left s hxI) (I.mul_mem_left t hyI)
      have hlt : (s * x - t * y).natNorm < Nat.find hex := by
        rw [← hyn]
        dsimp [natNorm]
        have h1 := norm_nonneg (s * x - t * y)
        have h2 := norm_nonneg y
        omega
      exact Nat.find_min hex hlt ⟨s * x - t * y, hzI, hz0, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hyI

end Z19

private noncomputable def z19ToAdjoin :
    Z19 →+* Algebra.adjoin ℤ ({alpha19} : Set ℂ) where
  toFun x := ⟨(x.a : ℂ) + (x.b : ℂ) * alpha19, by
    refine add_mem ?_ (mul_mem ?_ (Algebra.subset_adjoin (Set.mem_singleton alpha19)))
    · exact (Algebra.adjoin ℤ ({alpha19} : Set ℂ)).intCast_mem x.a
    · exact (Algebra.adjoin ℤ ({alpha19} : Set ℂ)).intCast_mem x.b⟩
  map_one' := by ext; simp
  map_mul' x y := by
    ext
    simp only [Subalgebra.coe_mul, Z19.mul_a, Z19.mul_b]
    push_cast
    linear_combination -(x.b : ℂ) * (y.b : ℂ) * alpha19_sq
  map_zero' := by ext; simp
  map_add' x y := by
    ext
    simp only [Subalgebra.coe_add, Z19.add_a, Z19.add_b]
    push_cast
    ring

private lemma z19ToAdjoin_surjective : Function.Surjective z19ToAdjoin := by
  intro ⟨z, hz⟩
  let SR : Subring ℂ := z19ToAdjoin.range.map
    (Algebra.adjoin ℤ ({alpha19} : Set ℂ)).toSubring.subtype
  let SA : Subalgebra ℤ ℂ :=
    { SR.toSubsemiring with
      algebraMap_mem' := fun n => ⟨z19ToAdjoin ⟨n, 0⟩, ⟨⟨n, 0⟩, rfl⟩, by simp [z19ToAdjoin]; rfl⟩ }
  have hle : Algebra.adjoin ℤ ({alpha19} : Set ℂ) ≤ SA := by
    rw [Algebra.adjoin_le_iff]
    rintro _ rfl
    refine ⟨z19ToAdjoin ⟨0, 1⟩, ⟨⟨0, 1⟩, rfl⟩, ?_⟩
    simp [z19ToAdjoin]
    rfl
  obtain ⟨y, ⟨x, rfl⟩, hyz⟩ := hle hz
  exact ⟨x, Subtype.ext hyz⟩

/--
Prove that the ring $\mathbb{Z}[\frac{1+\sqrt{-19}}{2}]$ is a principal ideal domain.
-/
theorem isPrincipalIdealRing_of_quadratic_integer_19 :
    IsPrincipalIdealRing (Algebra.adjoin ℤ {(1 + (Real.sqrt 19) * Complex.I) / 2}) ∧ IsDomain (Algebra.adjoin ℤ {(1 + (Real.sqrt 19) * Complex.I) / 2}) := by
  constructor
  · exact IsPrincipalIdealRing.of_surjective z19ToAdjoin z19ToAdjoin_surjective
  · infer_instance
