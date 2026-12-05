import OMAReductions.R_Erdos241_erdos_241_R2_H2_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos241_erdos_241_R2_H2_R1_H1_R1.H1 := by
  intro k _hk
  refine ⟨k, Nat.le_of_lt Nat.lt_two_pow_self, fun N F hF => ?_⟩
  have hle : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hcross : k * (2 ^ k + 1) ≤ (k + 1) * 2 ^ k := by nlinarith
  have hcube : (k * (2 ^ k + 1)) ^ 3 ≤ ((k + 1) * 2 ^ k) ^ 3 := Nat.pow_le_pow_left hcross 3
  have h1 : k ^ 3 * (2 ^ k + 1) ^ 3 ≤ (k + 1) ^ 3 * (2 ^ k) ^ 3 := by
    simpa [mul_pow] using hcube
  have hpos : 0 < (2 ^ k + 1) ^ 3 := by positivity
  have hmul : k ^ 3 * N * (2 ^ k + 1) ^ 3 ≤ (k + 1) ^ 3 * F * (2 ^ k + 1) ^ 3 := by
    calc k ^ 3 * N * (2 ^ k + 1) ^ 3
        = (k ^ 3 * (2 ^ k + 1) ^ 3) * N := by ring
      _ ≤ ((k + 1) ^ 3 * (2 ^ k) ^ 3) * N := Nat.mul_le_mul_right N h1
      _ = (k + 1) ^ 3 * ((2 ^ k) ^ 3 * N) := by ring
      _ ≤ (k + 1) ^ 3 * ((2 ^ k + 1) ^ 3 * F) := Nat.mul_le_mul_left _ hF
      _ = (k + 1) ^ 3 * F * (2 ^ k + 1) ^ 3 := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos
