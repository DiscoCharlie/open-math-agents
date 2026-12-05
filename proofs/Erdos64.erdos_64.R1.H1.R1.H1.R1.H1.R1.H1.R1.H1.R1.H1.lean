import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro V G _ _ hconn hdeg hno4
  classical
  have hhand : ∑ u : V, G.degree u = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ u : V, G.degree u = 3 * Fintype.card V := by
    simp [hdeg, mul_comm]
  have hev : Even (Fintype.card V) := by
    rw [even_iff_two_dvd]
    omega
  obtain ⟨u0⟩ := hconn.nonempty
  have hge4 : 4 ≤ Fintype.card V := by
    have hlt : G.degree u0 < Fintype.card V := G.degree_lt_card_verts u0
    have hd3 := hdeg u0
    omega
  have hne4 : Fintype.card V ≠ 4 := by
    intro h4
    have hadj_all : ∀ u v : V, u ≠ v → G.Adj u v := by
      intro u v huv
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
        intro w hw
        rw [Finset.mem_erase]
        exact ⟨(G.ne_of_adj ((G.mem_neighborFinset u w).mp hw)).symm, Finset.mem_univ w⟩
      have hcard_eq : (G.neighborFinset u).card = (Finset.univ.erase u).card := by
        rw [G.card_neighborFinset_eq_degree, hdeg u, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, h4]
      have heq : G.neighborFinset u = Finset.univ.erase u := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      have hv_mem : v ∈ G.neighborFinset u := by
        rw [heq, Finset.mem_erase]
        exact ⟨huv.symm, Finset.mem_univ v⟩
      exact (G.mem_neighborFinset u v).mp hv_mem
    let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq h4
    apply hno4
    refine ⟨e, fun u v huv => e.injective.ne (G.ne_of_adj huv), fun u i hi => ?_⟩
    refine ⟨e.symm i, ⟨hadj_all u (e.symm i) (fun h => hi (by rw [h, e.apply_symm_apply])), e.apply_symm_apply i⟩, ?_⟩
    rintro v ⟨_, hv⟩
    exact e.injective (by rw [hv, e.apply_symm_apply])
  rcases hev with ⟨k, hk⟩
  exact ⟨by omega, ⟨k, hk⟩⟩
