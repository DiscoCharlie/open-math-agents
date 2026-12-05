import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R1

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R1.H1 := by
  intro s hre1 hre2
  refine ⟨?_, ?_, ?_⟩
  · have hpos : (0 : ℝ) < s.re - 1 / 2 := by linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (s.re - 1 / 2))
    refine ⟨m, ?_⟩
    have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 2) := by
      have h1 : m < 2 ^ (m + 2) := lt_trans (by omega : m < m + 2) Nat.lt_two_pow_self
      exact_mod_cast h1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
    have hinv : 1 / (2 : ℝ) ^ (m + 2) ≤ s.re - 1 / 2 := by
      rw [div_le_iff₀ hpow_pos]
      have h2 : 1 / (s.re - 1 / 2) < (2 : ℝ) ^ (m + 2) := lt_trans hm hpow
      have h3 := (div_lt_iff₀ hpos).mp h2
      linarith
    linarith
  · intro h1; rw [h1] at hre2; norm_num at hre2
  · intro h0; rw [h0] at hre1; norm_num at hre1
