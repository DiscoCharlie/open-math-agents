import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R1_H1_R1.H1 := by
  intro K S hsub
  have hfin : S ⊆ Finset.Icc 1 (2 ^ K) := by
    intro a ha
    rw [Finset.mem_Icc]
    exact hsub ha
  have hcard := Finset.card_le_card hfin
  rw [Nat.card_Icc] at hcard
  have hpos : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  omega
