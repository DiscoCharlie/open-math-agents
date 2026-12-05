import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H1_R1

open ComplexityTheory BitstringEncoding Turing

theorem OMA.solution :
    OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H1_R1.H1 := by
  intro L hall
  refine ⟨id, ⟨Turing.idComputableInPolyTime (BitstringEncoding.toEncoding (α := List Bool)).encode⟩, ?_⟩
  intro x
  simp [hall x]
