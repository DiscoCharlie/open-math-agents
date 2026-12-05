import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1_H1_R1.H1 := by
  constructor
  · intro P ⟨j, hj, hPj⟩ J hJ
    exact ⟨j, le_trans hJ hj, hPj⟩
  · intro j
    constructor
    · rw [pow_succ, mul_comm]
    · rw [← pow_add, show 4 * j + 2 * j = 6 * j by omega]
