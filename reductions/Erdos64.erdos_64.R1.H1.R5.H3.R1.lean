import OMAReductions.R_Erdos64_erdos_64_R1_H1_R5
import Mathlib

/-!
# Cubic Handshaking Parity & `K₄` (`|V| = 4`) Settlement (`Erdos64.R1.H1.R5.H3.R1`)

We deepen `OMA.R_Erdos64_erdos_64_R1_H1_R5.H3` (the rich, well-connected cubic-graph residual
core of `$1,000` Erdős Problem 64 on cycles of length `2 ^ k`) by settling all cubic graphs
with `Fintype.card V ≤ 4` and enforcing even order `6 ≤ Fintype.card V`:

1. **Cubic Parity, `4 ≤ |V|`, & Complete `|V| = 4` (`K₄` `4`-Cycle) Settlement (`H1`)**:
   - Every nonempty cubic graph `G` on `Fintype V` satisfies `Even (Fintype.card V)` (from
     `3 * |V| = 2 * |E|`) and `4 ≤ Fintype.card V` (a vertex plus its `3` distinct neighbors);
   - When `Fintype.card V = 4`, every vertex is adjacent to all `3` other vertices (`G ≅ K₄`),
     explicitly furnishing a `4`-cycle (`2 ^ 2`-cycle) `v₀ - v₁ - v₂ - v₃ - v₀`.
2. **Even-Order `6 ≤ |V|` Residual Core (`H2`)**: restricts the residual core strictly to cubic
   graphs with `Even (Fintype.card V)` and `6 ≤ Fintype.card V`.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R5_H3_R1

open SimpleGraph
open scoped Classical

/-- Every nonempty cubic graph has even order `≥ 4`, and every `4`-vertex cubic graph (`K₄`)
explicitly contains a `4 = 2 ^ 2`-cycle. -/
def H1 : Prop :=
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) → Even (Fintype.card V) ∧ 4 ≤ Fintype.card V) ∧
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Fintype.card V = 4 → (∀ v, G.degree v = 3) →
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k)

/-- Residual cubic-graph core restricted to even vertex counts `6 ≤ Fintype.card V`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Even (Fintype.card V) → 6 ≤ Fintype.card V → (∀ v, G.degree v = 3) →
    ¬ (∃ S : Finset V, 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V ∧
        (∑ u ∈ S, ((G.neighborFinset u) \ S).card) ≤ 3) →
    ¬ (∃ I T : Finset V, 2 ≤ I.card ∧
        (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
        (∀ u ∈ I, ∀ v, G.Adj u v → v ∈ T) ∧ T.card < I.card + 3) →
    (∀ D : Finset V, D.card = 4 →
        6 ≤ ∑ u ∈ D, ((G.neighborFinset u) ∩ D).card →
        ∃ m : V → V, ∀ v, v ∉ D → m v ∉ D ∧ G.Adj v (m v) ∧ m (m v) = v) →
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R5.H3 := by
  rintro ⟨hpar, hk4⟩ h2 V G _ _ hne hcubic hcut hindep hmatch
  obtain ⟨heven, hge4⟩ := hpar V G hne hcubic
  by_cases h4 : Fintype.card V = 4
  · exact hk4 V G h4 hcubic
  · obtain ⟨m, hm⟩ := heven
    have hge6 : 6 ≤ Fintype.card V := by omega
    exact h2 V G ⟨m, hm⟩ hge6 hcubic hcut hindep hmatch

end OMA.R_Erdos64_erdos_64_R1_H1_R5_H3_R1
