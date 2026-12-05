import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1_H2_R1.H1 := by
  constructor
  · intro η hη
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / η)
    refine ⟨k, ?_⟩
    have hpow : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
      have h1 : k < 2 ^ (k + 1) := lt_trans (by omega : k < k + 1) Nat.lt_two_pow_self
      exact_mod_cast h1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    rw [div_le_iff₀ hpow_pos]
    have h2 : 1 / η < (2 : ℝ) ^ (k + 1) := lt_trans hk hpow
    have h3 := (div_lt_iff₀ hη).mp h2
    linarith
  · intro a b hab x hx
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) hab
