import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q G hbip hdeg2 hdeg4
  obtain ⟨c⟩ := hbip
  let R : Finset (Fin q) := Finset.univ.filter fun v => c v = 0
  let L : Finset (Fin q) := Finset.univ.filter fun v => c v ≠ 0
  have hR_bip : ∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R) := by
    intro u v hadj
    have hne : c u ≠ c v := c.valid hadj
    have hu := (c u).isLt
    have hv := (c v).isLt
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h0 hv0
      exact hne (h0.trans hv0.symm)
    · intro hv0
      apply Fin.ext
      have h1 : (c u).val ≠ (c v).val := fun h => hne (Fin.ext h)
      have h2 : (c v).val ≠ 0 := fun h => hv0 (Fin.ext h)
      omega
  have hL_bip : ∀ u v, G.Adj u v → (u ∈ L ↔ v ∉ L) := by
    intro u v hadj
    have h := hR_bip u v hadj
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h ⊢
    tauto
  obtain ⟨v1, hv1_notR, hv1_deg⟩ := hdeg4 R hR_bip
  obtain ⟨v2, hv2_notL, hv2_deg⟩ := hdeg4 L hL_bip
  have hv2_R : v2 ∈ R := by
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv2_notL ⊢
    exact hv2_notL
  have hv1_ne_v2 : v1 ≠ v2 := fun heq => hv1_notR (heq ▸ hv2_R)
  have hR_ge4 : 4 ≤ R.card := by
    have hsub : G.neighborFinset v1 ⊆ R := by
      intro w hw
      have hadj : G.Adj v1 w := (G.mem_neighborFinset v1 w).mp hw
      have h := (hR_bip w v1 hadj.symm).mpr hv1_notR
      exact h
    have hcard := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    omega
  have hL_ge4 : 4 ≤ L.card := by
    have hsub : G.neighborFinset v2 ⊆ L := by
      intro w hw
      have hadj : G.Adj v2 w := (G.mem_neighborFinset v2 w).mp hw
      exact (hL_bip w v2 hadj.symm).mpr hv2_notL
    have hcard := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    omega
  have hdisj : Disjoint R L := by
    rw [Finset.disjoint_left]
    intro v hvR hvL
    exact (Finset.mem_filter.mp hvL).2 (Finset.mem_filter.mp hvR).2
  have hq8 : 8 ≤ q := by
    have hle : (R ∪ L).card ≤ Fintype.card (Fin q) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
    omega
  refine ⟨hq8, ?_⟩
  have hhand : ∑ v : Fin q, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsum_lb : 2 * q + 4 ≤ ∑ v : Fin q, G.degree v := by
    let P : Finset (Fin q) := {v1, v2}
    have hPsub : P ⊆ Finset.univ := Finset.subset_univ _
    have hsplit : ∑ v : Fin q, G.degree v =
        ∑ v ∈ P, G.degree v + ∑ v ∈ Finset.univ \ P, G.degree v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPsub]
    have hPsum : 8 ≤ ∑ v ∈ P, G.degree v := by
      rw [Finset.sum_pair hv1_ne_v2]
      omega
    have hrest : 2 * (Finset.univ \ P).card ≤ ∑ v ∈ Finset.univ \ P, G.degree v := by
      calc 2 * (Finset.univ \ P).card = ∑ _v ∈ Finset.univ \ P, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ Finset.univ \ P, G.degree v := Finset.sum_le_sum fun v _ => hdeg2 v
    have hcard_rest : (Finset.univ \ P).card = q - 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hv1_ne_v2]
    omega
  omega
