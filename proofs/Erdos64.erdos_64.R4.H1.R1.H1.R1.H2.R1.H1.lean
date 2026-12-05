import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1_H2_R1

open SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1_H2_R1.H1 := by
  intro hfin W H _ _ hc hd h4 h8 hcard
  let n := Fintype.card W
  let e : W ≃ Fin n := Fintype.equivFin W
  let G : SimpleGraph (Fin n) := H.map e.toEmbedding
  let iso : H ≃g G := SimpleGraph.Iso.map e H
  have hGconn : G.Connected := by
    haveI : Nonempty (Fin n) := ⟨e hc.nonempty.some⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := hc.preconnected (iso.symm u) (iso.symm v)
    exact ⟨(w.map iso.toHom).copy (iso.apply_symm_apply u) (iso.apply_symm_apply v)⟩
  have hGdeg : ∀ v : Fin n, G.degree v = 4 := by
    intro v
    have h1 := iso.degree_eq (iso.symm v)
    rw [iso.apply_symm_apply, hd] at h1
    exact h1
  have hGedge : G.edgeFinset.card = 2 * n := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin n, G.degree v = 4 * n := by
      simp [hGdeg, mul_comm]
    omega
  have hG4 : ¬ cycleGraph 4 ⊑ G := by
    rintro ⟨f⟩
    exact h4 ⟨iso.symm.toCopy.comp f⟩
  have hG8 : ¬ cycleGraph 8 ⊑ G := by
    rintro ⟨f⟩
    exact h8 ⟨iso.symm.toCopy.comp f⟩
  obtain ⟨k, hk, ⟨f⟩⟩ := hfin n G hcard (by convert hGedge) hGconn (fun v => by convert hGdeg v) hG4 hG8
  exact ⟨k, hk, ⟨iso.symm.toCopy.comp f⟩⟩
