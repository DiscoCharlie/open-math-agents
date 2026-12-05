import OMAReductions.R_Erdos89_erdos_89_R1_H2_R3_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro S k o u v A hk hlt hrep
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hSne
  obtain ⟨a, ha, _⟩ := hrep x hx
  have hA1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hmul : k ≤ k * A.card := Nat.le_mul_of_pos_right k hA1
  exact ⟨hA1, by omega⟩
