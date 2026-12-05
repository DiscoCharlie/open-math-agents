import OMAReductions.R_Erdos86_erdos_86_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R2_H1_R1_H1_R1.H1 := by
  intro ε n e hε hn2 hlo
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1 : ℕ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2m1pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1 : ℕ) := by positivity
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hmul : 1 < (1 / 2 + ε) * (n : ℝ) := by nlinarith
  have hdbar : 1 < 2 * (e : ℝ) / (2 : ℝ) ^ n := by
    rw [one_lt_div h2pos, h2pow]
    have h1 : (2 : ℝ) ^ (n - 1 : ℕ) < (1 / 2 + ε) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) := by
      nlinarith
    linarith
  have hepos : (0 : ℝ) < (e : ℝ) := by
    have : (0 : ℝ) < 2 * (e : ℝ) / (2 : ℝ) ^ n := by linarith
    have h2e : (0 : ℝ) < 2 * (e : ℝ) := (div_pos_iff_of_pos_right h2pos).mp this
    linarith
  have he1 : 1 ≤ e := by
    have : 0 < e := by exact_mod_cast hepos
    omega
  exact ⟨he1, hdbar⟩
