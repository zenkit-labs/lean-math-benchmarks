import Mathlib

/--
Let $G$ be a group and let $a \in G$ have order $p k$ for some prime $p$, where $k \geq 1$.
Prove that if there is $x \in G$ with $x^{p}=a$, then the order of $x$ is $p^{2} k$, and hence
$x$ has larger order than $a$.
-/
theorem orderOf_eq_pow_two_mul {G : Type*} [Group G] (a : G) (x : G) (k : ℕ) [Fact p.Prime]
    (h₀ : k ≥ 1) (h :orderOf a = p * k) (hp: x ^ p = a) :
    orderOf x = (p ^ 2) * k := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hk_pos : 0 < k := by omega
  have h1 : orderOf a ∣ orderOf x := by
    rw [orderOf_dvd_iff_pow_eq_one]
    calc
      a ^ orderOf x = (x ^ p) ^ orderOf x := by rw [← hp]
      _ = x ^ (p * orderOf x) := by rw [← pow_mul]
      _ = x ^ (orderOf x * p) := by rw [mul_comm]
      _ = (x ^ orderOf x) ^ p := by rw [pow_mul]
      _ = 1 := by rw [pow_orderOf_eq_one, one_pow]
  have h2 : orderOf x ∣ p * orderOf a := by
    rw [orderOf_dvd_iff_pow_eq_one]
    rw [pow_mul, hp, pow_orderOf_eq_one]
  rw [h] at h2
  obtain ⟨d, hd⟩ := h1
  have hd' : orderOf x = p * k * d := by
    rw [hd, h]
  have h2' : orderOf x ∣ p * k * p := by
    have heq : p * (p * k) = p * k * p := by ac_rfl
    simpa [heq] using h2
  rw [hd'] at h2'
  have hkpk : 0 < p * k := Nat.mul_pos hp_pos hk_pos
  have hdk : d ∣ p := Nat.dvd_of_mul_dvd_mul_left hkpk h2'
  rcases (Nat.dvd_prime hp_prime).mp hdk with rfl | rfl
  · exfalso
    have hdx : orderOf x = p * k := by simpa using hd'
    have hak : a ^ k = 1 := by
      calc
        a ^ k = (x ^ p) ^ k := by rw [← hp]
        _ = x ^ (p * k) := by rw [← pow_mul]
        _ = 1 := by rw [← hdx]; exact pow_orderOf_eq_one x
    have hdvd : orderOf a ∣ k := (orderOf_dvd_iff_pow_eq_one).mpr hak
    rw [h] at hdvd
    have hle : p * k ≤ k := Nat.le_of_dvd hk_pos hdvd
    have h2k : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp_prime.two_le
    omega
  · rw [hd', pow_two]
    ac_rfl
