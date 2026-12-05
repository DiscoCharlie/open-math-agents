import OMAReductions.R_Erdos50_erdos_50_R1_H1_R1_H1_R1

open Set Topology

theorem OMA.solution :
    OMA.R_Erdos50_erdos_50_R1_H1_R1_H1_R1.H1 := by
  intro f x y hx
  exact ⟨fun h => h.hasDerivAt (Icc_mem_nhds hx.1 hx.2), fun h => h.hasDerivWithinAt⟩
