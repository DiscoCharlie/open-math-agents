import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k m h3
  rcases h3 (fun _ => 0) with ⟨S, hScard, _⟩
  have hle : S.card ≤ m := by simpa using Finset.card_le_univ S
  omega
