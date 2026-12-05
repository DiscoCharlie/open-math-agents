import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro s
  exact riemannZeta_conj s
