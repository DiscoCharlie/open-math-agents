import OMAReductions.R_Erdos13_erdos_13_variants_general_R2_H4_R1_H1_R1

open Finset
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R1_H1_R1.H1 := by
  constructor
  · intro r A hA
    have hA0 : A = ∅ := by
      ext x
      simp only [notMem_empty, iff_false]
      intro hx
      have hx' := hA hx
      rw [mem_Icc] at hx'
      omega
    subst hA0
    simp
  · intro r m A hr x hx
    rw [mem_inter, mem_Ioc] at hx
    rw [mem_filter]
    refine ⟨hx.2, ?_⟩
    nlinarith [hx.1.1, hr]
