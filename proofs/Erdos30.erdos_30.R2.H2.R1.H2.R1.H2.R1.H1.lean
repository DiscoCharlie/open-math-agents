import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro hdyad δ hδ _
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (1 : ℝ) / 2 ^ (r + 3) ≤ δ := by
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    refine ⟨k, ?_⟩
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
    rw [div_le_iff₀ hpos]
    have hpow : (k : ℝ) < (2 : ℝ) ^ (k + 3) := by
      have hnat : k < 2 ^ (k + 3) :=
        lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by omega))
      exact_mod_cast hnat
    have h1 : 1 < δ * (k : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hk
      linarith
    have h2 : δ * (k : ℝ) < δ * (2 : ℝ) ^ (k + 3) := mul_lt_mul_of_pos_left hpow hδ
    linarith
  obtain ⟨M, hM1, hM⟩ := hdyad r
  refine ⟨M, fun N hN => ?_⟩
  have hbase := hM N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans hM1 hN)
  have hmono : (N : ℝ) ^ ((1 : ℝ) / 2 ^ (r + 3)) ≤ (N : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le hN1 hr
  linarith
