import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution :
    OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R1.H1 := by
  intro L U S hL hne hsub
  rcases hne with ⟨x, hx⟩
  have hx' := hsub hx
  rw [mem_Icc] at hx'
  exact ⟨by omega, le_trans hx'.1 hx'.2⟩
