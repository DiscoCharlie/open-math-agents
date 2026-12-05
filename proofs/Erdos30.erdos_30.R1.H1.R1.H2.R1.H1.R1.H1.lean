import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n p hlo _hhi
  have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have hnat : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hreal : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    simpa [sq] using hreal
  have hnat_add : n ≤ p + Nat.sqrt n := by omega
  have hreal_add : (n : ℝ) ≤ (p : ℝ) + (Nat.sqrt n : ℝ) := by exact_mod_cast hnat_add
  linarith
