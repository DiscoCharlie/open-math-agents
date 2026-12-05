import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos138.erdos_138.variants.upper.R1.H2.R1.H1.R1.H1`

Splits `3 ≤ k` into `k = 3` and `4 ≤ k`, and establishes `0 < N`.
-/

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R1_H1_R1.H1 := by
  intro k N hk hN
  have hpos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hN
  exact ⟨hpos, by omega⟩
