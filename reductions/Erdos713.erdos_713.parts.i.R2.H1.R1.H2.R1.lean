import OMAReductions.R_Erdos713_erdos_713_parts_i_R2_H1_R1

/-!
# Erdős Problem 713 (i, `R2.H1.R1.H2`): exact `q = 5` classification (`G ≃g K_{2, 3}`) & `6 ≤ q` core

The parent subgoal asks for the power-law extremal limit of every multicyclic connected bipartite
graph `G` on `Fin q` with `5 ≤ q`, `q + 1 ≤ |E(G)|`, and `4 * |E(G)| ≤ q ^ 2`.

When `q = 5`, `6 ≤ |E(G)|` and `4 * |E(G)| ≤ 25` force `|E(G)| = 6`. Every proper 2-coloring
partitions `Fin 5` into classes of sizes `a + b = 5` with `6 = |E(G)| ≤ a * b`, forcing
`{a, b} = {2, 3}` and complete adjacency across the bipartition — i.e. `G ≃g K_{2, 3}`!
We prove this exact isomorphism in `H1`, separating the single solved Füredi graph `K_{2, 3}`
(`H2`, where `ex(n, K_{2, 3}) ~ (1 / √2) n^(3/2)`) from the open `6 ≤ q` core (`H3`).
-/

namespace OMA.R_Erdos713_erdos_713_parts_i_R2_H1_R1_H2_R1

open Filter SimpleGraph Topology

/-- Exact classification at `q = 5`: any bipartite graph on `Fin 5` with `6 ≤ |E|` and
`4 * |E| ≤ 25` is isomorphic to `completeBipartiteGraph (Fin 2) (Fin 3)`. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 5)) [Fintype G.edgeSet],
    G.IsBipartite → 6 ≤ G.edgeFinset.card → 4 * G.edgeFinset.card ≤ 25 →
    Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin 3))

/-- The single settled Füredi (1996) `q = 5` case: power-law extremal limit for `K_{2, 3}`. -/
def H2 : Prop :=
  ∃ α c : ℝ, 0 < c ∧
    Tendsto (fun n : ℕ =>
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 3)) : ℝ) / (n : ℝ) ^ α)
      atTop (𝓝 c)

/-- Residual multicyclic connected bipartite core for `6 ≤ q`. -/
def H3 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)) [Fintype G.edgeSet],
    6 ≤ q → G.IsBipartite → q + 1 ≤ G.edgeFinset.card → 4 * G.edgeFinset.card ≤ q ^ 2 →
    (∀ v, ¬ G.IsIsolated v) → G.Connected → ¬ G.IsAcyclic →
    Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop atTop →
    ∃ α c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ) ^ α) atTop (𝓝 c)

theorem main : H1 → H2 → H3 → OMA.R_Erdos713_erdos_713_parts_i_R2_H1_R1.H2 := by
  intro hclass hK23 hcore q G _ hq5 hbip hedge h4e hiso hconn hnot_acyc hdiv
  by_cases hq6 : 6 ≤ q
  · exact hcore q G hq6 hbip hedge h4e hiso hconn hnot_acyc hdiv
  · have hq_eq : q = 5 := by omega
    subst hq_eq
    obtain ⟨iso⟩ := hclass G hbip hedge h4e
    have heq : ∀ n : ℕ, extremalNumber n G =
        extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 3)) :=
      fun n => le_antisymm
        (IsContained.extremalNumber_le ⟨{ toHom := iso.toHom, injective' := iso.injective }⟩)
        (IsContained.extremalNumber_le ⟨{ toHom := iso.symm.toHom, injective' := iso.symm.injective }⟩)
    unfold H2 at hK23
    simpa only [heq] using hK23

end OMA.R_Erdos713_erdos_713_parts_i_R2_H1_R1_H2_R1
