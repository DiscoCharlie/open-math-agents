import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Filter

theorem OMA.solution :
    OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  constructor
  · intro δ hδ1 hδ2
    constructor
    · have hpos : (0 : ℝ) < δ - 1 / 2 := by linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (δ - 1 / 2))
      refine ⟨k, ?_⟩
      have hpow : (k : ℝ) < (2 : ℝ) ^ (k + 5) := by
        have h1 : k < 2 ^ (k + 5) := lt_trans (by omega : k < k + 5) Nat.lt_two_pow_self
        exact_mod_cast h1
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 5) := by positivity
      have hinv : 1 / (2 : ℝ) ^ (k + 5) ≤ δ - 1 / 2 := by
        rw [div_le_iff₀ hpow_pos]
        have h2 : 1 / (δ - 1 / 2) < (2 : ℝ) ^ (k + 5) := lt_trans hk hpow
        have h3 := (div_lt_iff₀ hpos).mp h2
        linarith
      linarith
    · intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos δ
      have hpow_le : (n : ℝ) ^ δ ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      rw [Real.rpow_one] at hpow_le
      constructor <;> linarith
  · intro P hP
    rw [Filter.eventually_atTop] at hP
    rcases hP with ⟨K, hK⟩
    refine ⟨max K 1, fun n hn => hK n (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)⟩
