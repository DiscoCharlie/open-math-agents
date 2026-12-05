import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    6 ≤ Fintype.card V ∧
      ∀ v : V, 5 * ((Finset.univ : Finset V).filter (G.Adj v)).card < 2 * Fintype.card V

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    6 ≤ Fintype.card V →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∀ v : V, 5 * ((Finset.univ : Finset V).filter (G.Adj v)).card < 2 * Fintype.card V) →
    (∃ v, 14 * ((Finset.univ : Finset V).filter (G.Adj v)).card < 5 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2.H1 := by
  intro h1 h2 V _ G hcf hlo hhi hlow hindep
  rcases h1 V G hcf hlo hhi hindep with ⟨h6, hdeg⟩
  exact h2 V G hcf h6 hlo hhi hdeg hlow hindep

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1
