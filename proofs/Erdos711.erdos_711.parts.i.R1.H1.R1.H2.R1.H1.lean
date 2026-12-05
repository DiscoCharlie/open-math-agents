import OMAReductions.R_Erdos711_erdos_711_parts_i_R1_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1_H2_R1.H1 := by
  intro X y T hne
  rcases hne with ⟨⟨a, haX, hya, _⟩, _⟩
  omega
