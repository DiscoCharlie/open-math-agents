import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1.H1 := by
  constructor
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ⟨k, ?_⟩
    have hpow : (k : ℝ) < (2 : ℝ) ^ (k + 2) := by
      have h1 : k < 2 ^ (k + 2) := lt_trans (by omega : k < k + 2) Nat.lt_two_pow_self
      exact_mod_cast h1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
    rw [div_le_iff₀ hpow_pos]
    have h2 : 1 / ε < (2 : ℝ) ^ (k + 2) := lt_trans hk hpow
    have h3 := (div_lt_iff₀ hε).mp h2
    linarith
  · intro a b hab n hn
    have hpow : (n : ℝ) ^ a ≤ (n : ℝ) ^ b :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab
    exact Chebyshev.psi_mono (by linarith)
