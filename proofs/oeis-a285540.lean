import OMAStatements.S_oeis_a285540

section Rule35Proof
open OMA.S_oeis_a285540 PowerSeries

lemma state_swap (t : ℕ) : ∀ x y : ℤ, state t y x = state t x y := by
  induction t with
  | zero => intro x y; simp only [state, and_comm]
  | succ t ih =>
    intro x y; change step (state t) y x = step (state t) x y; unfold step
    rw [ih y x, ih (y - 1) x, ih (y + 1) x, ih y (x - 1), ih y (x + 1)]; congr 1; omega

lemma state_neg (t : ℕ) : ∀ x y : ℤ, state t (-x) (-y) = state t x y := by
  induction t with
  | zero => intro x y; simp only [state, neg_eq_zero]
  | succ t ih =>
    intro x y; change step (state t) (-x) (-y) = step (state t) x y; unfold step
    rw [show -x - 1 = -(x + 1) by omega, show -x + 1 = -(x - 1) by omega,
      show -y - 1 = -(y + 1) by omega, show -y + 1 = -(y - 1) by omega,
      ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y + 1), ih x (y - 1)]
    congr 1; omega

lemma state_out_cone (t : ℕ) : ∀ x y : ℤ, (t : ℤ) < |x| + |y| → state t x y = decide (t % 2 = 1) := by
  have lb (z : ℤ) : |z| - 1 ≤ |z - 1| ∧ |z| - 1 ≤ |z + 1| := by
    cases abs_cases z <;> cases abs_cases (z - 1) <;> cases abs_cases (z + 1) <;> omega
  induction t with
  | zero => intro x y h; simp [state, show ¬(x = 0 ∧ y = 0) by rintro ⟨rfl, rfl⟩; simp at h]
  | succ t ih =>
    intro x y h; change step (state t) x y = decide ((t + 1) % 2 = 1); unfold step
    have := lb x; have := lb y
    rw [ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · simp only [ht, show (t + 1) % 2 = 1 by omega]; decide
    · simp only [ht, show (t + 1) % 2 = 0 by omega]; decide

lemma state_parity (m : ℕ) :
    (∀ x y : ℤ, (x + y) % 2 ≠ 0 → state (2 * m) x y = false) ∧
    (∀ x y : ℤ, (x + y) % 2 = 0 → state (2 * m + 1) x y = true) := by
  have sfe (g : ℤ → ℤ → Bool) (hg : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → g x y = false)
      (x y : ℤ) (hxy : (x + y) % 2 = 0) : step g x y = true := by
    unfold step
    rw [hg (x - 1) y (by omega), hg (x + 1) y (by omega), hg x (y - 1) (by omega), hg x (y + 1) (by omega)]
    cases g x y <;> decide
  induction m with
  | zero =>
    have h0 (x y : ℤ) (hxy : (x + y) % 2 ≠ 0) : state 0 x y = false := by simp [state, show ¬(x = 0 ∧ y = 0) by omega]
    exact ⟨h0, sfe (state 0) h0⟩
  | succ m ih =>
    have heven (x y : ℤ) (hxy : (x + y) % 2 ≠ 0) : state (2 * (m + 1)) x y = false := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]; change step (state (2 * m + 1)) x y = false; unfold step
      rw [ih.2 (x - 1) y (by omega), ih.2 (x + 1) y (by omega), ih.2 x (y - 1) (by omega), ih.2 x (y + 1) (by omega)]
      cases state (2 * m + 1) x y <;> decide
    exact ⟨heven, sfe (state (2 * (m + 1))) heven⟩

lemma state_even_diag (m i : ℕ) : state (2 * m) (i : ℤ) (i : ℤ) = decide (i ≤ m) := by
  have hle : ∀ m i : ℕ, i ≤ m → state (2 * m) (i : ℤ) (i : ℤ) = true := fun m => by
    induction m with
    | zero => intro i hi; obtain rfl : i = 0 := (by omega)
              decide
    | succ m ih =>
      have h_off (j : ℕ) (hj : j ≤ m) : state (2 * m + 1) ((j : ℤ) + 1) (j : ℤ) = false := by
        change step (state (2 * m)) ((j : ℤ) + 1) (j : ℤ) = false; unfold step
        rw [(state_parity m).1 _ _ (by omega), show (j : ℤ) + 1 - 1 = j by omega, ih j hj]
        cases state (2 * m) ((j : ℤ) + 1 + 1) (j : ℤ) <;> cases state (2 * m) ((j : ℤ) + 1) ((j : ℤ) - 1) <;>
          cases state (2 * m) ((j : ℤ) + 1) ((j : ℤ) + 1) <;> decide
      intro i hi
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]; change step (state (2 * m + 1)) (i : ℤ) (i : ℤ) = true; unfold step
      rw [(state_parity m).2 _ _ (by omega), state_swap (2 * m + 1) ((i : ℤ) - 1) i, state_swap (2 * m + 1) ((i : ℤ) + 1) i]
      by_cases him : i ≤ m
      · rw [h_off i him]; cases state (2 * m + 1) ((i : ℤ) - 1) i <;> decide
      · obtain rfl : i = m + 1 := by omega
        rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by omega, show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega,
          state_swap (2 * m + 1) ((m : ℤ) + 1) m, h_off m le_rfl]
        cases state (2 * m + 1) ((m : ℤ) + 1 + 1) ((m : ℤ) + 1) <;> decide
  by_cases h : i ≤ m
  · rw [hle m i h, decide_eq_true h]
  · rw [state_out_cone (2 * m) i i (by rw [abs_of_nonneg (Nat.cast_nonneg i)]; omega), decide_eq_false h,
      show (2 * m) % 2 = 0 by omega]; simp

lemma geom_10 (k : ℕ) : 9 * (∑ i ∈ Finset.range k, (10 : ℤ) ^ i) = 10 ^ k - 1 := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma a_even_val (m : ℕ) : 9 * (a (2 * m) : ℤ) = 10 ^ (m + 1) - 1 := by
  have ha : a (2 * m) = ∑ i ∈ Finset.range (m + 1), 10 ^ i := by
    change ∑ i ∈ Finset.range (2 * m + 1), _ = _
    rw [show 2 * m + 1 = m + (m + 1) by omega, Finset.sum_range_add]
    have h1 : ∑ i ∈ Finset.range m, (state (2 * m) ((i : ℤ) - ↑(2 * m)) ((i : ℤ) - ↑(2 * m))).toNat * 10 ^ (2 * m - i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi; rw [show (i : ℤ) - ↑(2 * m) = -((2 * m - i : ℕ) : ℤ) by omega, state_neg, state_even_diag]
        simp [show ¬(2 * m - i ≤ m) by omega]
    have h2 : ∑ j ∈ Finset.range (m + 1), (state (2 * m) (((m + j : ℕ) : ℤ) - ↑(2 * m)) (((m + j : ℕ) : ℤ) - ↑(2 * m))).toNat *
        10 ^ (2 * m - (m + j)) = ∑ j ∈ Finset.range (m + 1), 10 ^ (m - j) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_range] at hj
        rw [show ((m + j : ℕ) : ℤ) - ↑(2 * m) = -((m - j : ℕ) : ℤ) by omega, show 2 * m - (m + j) = m - j by omega,
          state_neg, state_even_diag]
        simp [show m - j ≤ m by omega]
    rw [h1, zero_add, h2]; simpa [Nat.succ_sub_succ_eq_sub] using Finset.sum_range_reflect (fun i => 10 ^ i) (m + 1)
  rw [ha, Nat.cast_sum]; simp only [Nat.cast_pow, Nat.cast_ofNat]; exact geom_10 (m + 1)

lemma a_odd_val (m : ℕ) : 9 * (a (2 * m + 1) : ℤ) = 10 ^ (2 * m + 2) - 1 := by
  have ha : a (2 * m + 1) = ∑ i ∈ Finset.range (2 * m + 2), 10 ^ i := by
    change ∑ i ∈ Finset.range (2 * m + 1 + 1), _ = _
    rw [Finset.sum_congr rfl fun i _ => by rw [(state_parity m).2 _ _ (by omega), Bool.toNat_true, one_mul]]
    simpa [Nat.succ_sub_succ_eq_sub] using Finset.sum_range_reflect (fun i => 10 ^ i) (2 * m + 2)
  rw [ha, Nat.cast_sum]; simp only [Nat.cast_pow, Nat.cast_ofNat]; exact geom_10 (2 * m + 2)

end Rule35Proof

open OMA.S_oeis_a285540 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a285540.main := by
  refine ⟨?_, fun n => ?_⟩
  · let s := mk fun n => (a n : ℤ)
    rw [show s * ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2)) =
        C (1 : ℤ) * (s * X ^ 0) + C (-1 : ℤ) * (s * X ^ 1) + C (-110 : ℤ) * (s * X ^ 2) +
        C (110 : ℤ) * (s * X ^ 3) + C (1000 : ℤ) * (s * X ^ 4) + C (-1000 : ℤ) * (s * X ^ 5) by
        simp only [map_neg, map_one, map_ofNat]; ring,
      show (1 + 10 * X - 110 * X ^ 2 : PowerSeries ℤ) = C (1 : ℤ) * X ^ 0 + C (10 : ℤ) * X ^ 1 + C (-110 : ℤ) * X ^ 2 by
        simp only [map_neg, map_one, map_ofNat]; ring]
    ext n; simp only [map_add, coeff_C_mul]; simp only [coeff_mul_X_pow', coeff_X_pow, s, coeff_mk]
    by_cases hn : n < 5
    · have v0 : a 0 = 1 := by decide
      have v1 : a 1 = 11 := by decide
      have v2 : a 2 = 11 := by decide
      have v3 : a 3 = 1111 := by decide
      have v4 : a 4 = 111 := by decide
      interval_cases n <;> norm_num [v0, v1, v2, v3, v4]
    · simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show 1 ≤ n by omega,
        show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        rw [show 2 * (k + 3) - 1 = 2 * (k + 2) + 1 by omega, show 2 * (k + 3) - 2 = 2 * (k + 2) by omega,
          show 2 * (k + 3) - 3 = 2 * (k + 1) + 1 by omega, show 2 * (k + 3) - 4 = 2 * (k + 1) by omega,
          show 2 * (k + 3) - 5 = 2 * k + 1 by omega]
        have s0 := a_even_val (k + 3); have s1 := a_odd_val (k + 2); have s2 := a_even_val (k + 2)
        have s3 := a_odd_val (k + 1); have s4 := a_even_val (k + 1); have s5 := a_odd_val k
        have : (10 : ℤ) ^ (k + 3 + 1) = 1000 * 10 ^ (k + 1) := by ring
        have : (10 : ℤ) ^ (2 * (k + 2) + 2) = 10000 * 10 ^ (2 * k + 2) := by ring
        have : (10 : ℤ) ^ (k + 2 + 1) = 100 * 10 ^ (k + 1) := by ring
        have : (10 : ℤ) ^ (2 * (k + 1) + 2) = 100 * 10 ^ (2 * k + 2) := by ring
        have : (10 : ℤ) ^ (k + 1 + 1) = 10 * 10 ^ (k + 1) := by ring
        linarith
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        rw [show 2 * (k + 2) + 1 - 1 = 2 * (k + 2) by omega, show 2 * (k + 2) + 1 - 2 = 2 * (k + 1) + 1 by omega,
          show 2 * (k + 2) + 1 - 3 = 2 * (k + 1) by omega, show 2 * (k + 2) + 1 - 4 = 2 * k + 1 by omega,
          show 2 * (k + 2) + 1 - 5 = 2 * k by omega]
        have s0 := a_odd_val (k + 2); have s1 := a_even_val (k + 2); have s2 := a_odd_val (k + 1)
        have s3 := a_even_val (k + 1); have s4 := a_odd_val k; have s5 := a_even_val k
        have : (10 : ℤ) ^ (2 * (k + 2) + 2) = 10000 * 10 ^ (2 * k + 2) := by ring
        have : (10 : ℤ) ^ (k + 2 + 1) = 100 * 10 ^ (k + 1) := by ring
        have : (10 : ℤ) ^ (2 * (k + 1) + 2) = 100 * 10 ^ (2 * k + 2) := by ring
        have : (10 : ℤ) ^ (k + 1 + 1) = 10 * 10 ^ (k + 1) := by ring
        linarith
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show (2 * m) / 2 = m by omega, show (-2 : ℤ) ^ (2 * m) = 2 ^ (2 * m) by rw [pow_mul, pow_mul]; norm_num,
        show (-1 : ℤ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num]
      have hp : (2 : ℤ) ^ m * 5 ^ (1 + m) * (1 + 1) = 10 ^ (m + 1) := by
        rw [show (2 : ℤ) ^ m * 5 ^ (1 + m) * (1 + 1) = 2 ^ (m + 1) * 5 ^ (m + 1) by ring, ← mul_pow]; norm_num
      rw [show -1 - (2 : ℤ) ^ (2 * m) * 5 ^ (1 + 2 * m) + 2 ^ (2 * m) * 5 ^ (1 + 2 * m) +
        2 ^ m * 5 ^ (1 + m) * (1 + 1) = 9 * (a (2 * m) : ℤ) by linarith [a_even_val m, hp],
        Int.mul_ediv_cancel_left _ (by norm_num)]
    · rw [show (-2 : ℤ) ^ (2 * m + 1) = -(2 ^ (2 * m + 1)) by rw [pow_succ (-2), pow_mul (-2), pow_succ (2), pow_mul (2)]; norm_num,
        show (-1 : ℤ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
      have hp : (2 : ℤ) ^ (2 * m + 1) * 5 ^ (1 + (2 * m + 1)) * 2 = 10 ^ (2 * m + 2) := by
        rw [show (2 : ℤ) ^ (2 * m + 1) * 5 ^ (1 + (2 * m + 1)) * 2 = 2 ^ (2 * m + 2) * 5 ^ (2 * m + 2) by ring, ← mul_pow]; norm_num
      rw [show -1 - -(2 : ℤ) ^ (2 * m + 1) * 5 ^ (1 + (2 * m + 1)) + 2 ^ (2 * m + 1) * 5 ^ (1 + (2 * m + 1)) +
        2 ^ ((2 * m + 1) / 2) * 5 ^ (1 + (2 * m + 1) / 2) * (1 + -1) = 9 * (a (2 * m + 1) : ℤ) by linarith [a_odd_val m, hp],
        Int.mul_ediv_cancel_left _ (by norm_num)]
