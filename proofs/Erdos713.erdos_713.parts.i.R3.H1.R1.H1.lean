import OMAReductions.R_Erdos713_erdos_713_parts_i_R3_H1_R1

open SimpleGraph
open scoped Classical

private lemma walk_color_parity {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), (c u = c v ↔ Even p.length) := by
  intro u v p
  induction p with
  | nil => simp
  | @cons a b d h q ih =>
    have hne : c a ≠ c b := c.valid h
    have hflip : c a = c d ↔ c b ≠ c d := by
      have ha := (c a).isLt
      have hb := (c b).isLt
      have hd := (c d).isLt
      constructor
      · intro heq hbd
        exact hne (heq.trans hbd.symm)
      · intro hbd
        apply Fin.ext
        have h1 : (c a).val ≠ (c b).val := fun hv => hne (Fin.ext hv)
        have h2 : (c b).val ≠ (c d).val := fun hv => hbd (Fin.ext hv)
        omega
    rw [hflip, SimpleGraph.Walk.length_cons, Nat.even_add_one]
    exact not_iff_not.mpr ih

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R3_H1_R1.H1 := by
  intro q G hbip hnotac
  obtain ⟨c⟩ := hbip
  unfold SimpleGraph.IsAcyclic at hnotac
  push Not at hnotac
  obtain ⟨u, p, hp⟩ := hnotac
  have heven : Even p.length := (walk_color_parity c p).mp rfl
  have h3 : 3 ≤ p.length := hp.three_le_length
  have h4 : 4 ≤ p.length := by
    rcases heven with ⟨k, hk⟩
    omega
  constructor
  · have hnodup : p.support.tail.Nodup := hp.support_nodup
    have hlen : p.support.tail.length = p.length := by
      simp [SimpleGraph.Walk.length_support]
    have hcard : p.support.tail.toFinset.card = p.length := by
      rw [List.toFinset_card_of_nodup hnodup, hlen]
    have hle : p.support.tail.toFinset.card ≤ Fintype.card (Fin q) :=
      Finset.card_le_univ _
    rw [hcard, Fintype.card_fin] at hle
    omega
  · have hnodup : p.edges.Nodup := hp.edges_nodup
    have hlen : p.edges.length = p.length := SimpleGraph.Walk.length_edges p
    have hcard : p.edges.toFinset.card = p.length := by
      rw [List.toFinset_card_of_nodup hnodup, hlen]
    have hsub : p.edges.toFinset ⊆ G.edgeFinset := by
      intro e he
      rw [List.mem_toFinset] at he
      exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
    have hle : p.edges.toFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
    omega
