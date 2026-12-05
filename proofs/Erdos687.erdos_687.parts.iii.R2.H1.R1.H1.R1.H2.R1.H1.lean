import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1_H2_R1.H1 := by
  constructor
  · intro J
    refine ⟨J, ?_⟩
    exact le_trans (by omega : J ≤ J + 7) (Nat.le_of_lt Nat.lt_two_pow_self)
  · intro j
    constructor
    · rw [pow_succ, mul_comm]
    · rw [← pow_add, show 4 * j + 2 * j = 6 * j by omega]
