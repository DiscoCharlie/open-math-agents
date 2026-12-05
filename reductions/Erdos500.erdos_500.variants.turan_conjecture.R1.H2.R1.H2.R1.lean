import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1

/-!
# Erdős Problem 500 (`R1.H2.R1.H2`): pure-`ℕ` dyadic simultaneous induced removal core

The parent subgoal states simultaneous induced removal for the 1-edge 4-set and `K₄⁽³⁾`:
for every real `η > 0`, there exists `δ > 0` such that eventually every `K₄⁽³⁾`-free 3-graph `H`
with at most `δ * C(n, 4)` 1-edge 4-sets is within `η * C(n, 3)` edits of a `K₄⁽³⁾`-free 3-graph `G`
having NO 1-edge 4-sets.

We eliminate `ℝ`, `η > 0`, `δ > 0`, and `Filter.Eventually` completely:
1. Monotonicity in `η` restricts to dyadic tolerances `η = 1 / 2 ^ (m + 1)`.
2. Replacing `δ > 0` by an integer denominator `D ≥ 1` (`δ = 1 / D`) and cross-multiplying yields
   pure-`ℕ` conditions `D * N₁(H) ≤ n.choose 4` and `2 ^ (m + 1) * (|H \ G| + |G \ H|) ≤ n.choose 3`.
-/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1

open Filter

/-- Bridge: pure-`ℕ` dyadic simultaneous induced removal implies the parent real `η, δ` core. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ D N : ℕ, 1 ≤ D ∧ ∀ n : ℕ, N ≤ n → 4 ≤ n →
      ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
      ¬ H.ContainsCompleteHypergraph 3 4 →
      D * (((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card ≤ n.choose 4 →
      ∃ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 ∧
        ¬ G.ContainsCompleteHypergraph 3 4 ∧
        (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) ∧
        2 ^ (m + 1) * ((H \ G).card + (G \ H).card) ≤ n.choose 3) →
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
      ¬ H.ContainsCompleteHypergraph 3 4 →
      ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
      ∃ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 ∧
        ¬ G.ContainsCompleteHypergraph 3 4 ∧
        (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) ∧
        (((H \ G).card : ℝ) + ((G \ H).card : ℝ)) ≤ η * (n.choose 3 : ℝ)

/-- Pure-`ℕ` dyadic simultaneous induced removal core for 3-graphs. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ D N : ℕ, 1 ≤ D ∧ ∀ n : ℕ, N ≤ n → 4 ≤ n →
    ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 →
    D * (((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card ≤ n.choose 4 →
    ∃ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 ∧
      ¬ G.ContainsCompleteHypergraph 3 4 ∧
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) ∧
      2 ^ (m + 1) * ((H \ G).card + (G \ H).card) ≤ n.choose 3

theorem main : H1 → H2 → OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1
