import OMAReductions.R_RiemannZetaValues_irrational_seven_R1_H2_R1

theorem OMA.solution :
    OMA.R_RiemannZetaValues_irrational_seven_R1_H2_R1.H1 := by
  constructor
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ⟨k, ?_⟩
    have hpow : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
      have h1 : k < 2 ^ (k + 1) := lt_trans (by omega : k < k + 1) Nat.lt_two_pow_self
      exact_mod_cast h1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    rw [div_le_iff₀ hpow_pos]
    have h2 : 1 / ε < (2 : ℝ) ^ (k + 1) := lt_trans hk hpow
    have h3 := (div_lt_iff₀ hε).mp h2
    linarith
  · have hsum_p : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 7) := by
      have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (7 : ℕ))⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      have h1 := (summable_nat_add_iff 1).mpr h0
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using h1
    have hsum : Summable (fun n : ℕ => (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum_p
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)) 7
    have hle := hsum.sum_le_tsum (Finset.range 2) (fun n _ => by positivity)
    have h2term : ∑ n ∈ Finset.range 2, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7 = 2188 / 2187 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [h2term] at hle
    linarith
