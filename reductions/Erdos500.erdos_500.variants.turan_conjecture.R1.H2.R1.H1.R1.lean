import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1

/-!
# Erdős Problem 500 (Turán conjecture, `R1.H2.R1.H1`): pure-`ℕ` dyadic Razborov core

The parent subgoal states the complementary form of Razborov's theorem: for every real `ε > 0`,
eventually every `K₄⁽³⁾`-free 3-graph `G` on `Fin n` with no 4-set inducing exactly 1 triple
satisfies `(G.card : ℝ) ≤ (5 / 9 + ε) * n.choose 3`.

We eliminate `ℝ`, `ε > 0`, division, and `Filter.Eventually` completely:
taking `ε = 1 / (9 * 2 ^ m)` and cross-multiplying by `9 * 2 ^ m` gives the exact pure-`ℕ` core
`9 * 2 ^ m * G.card ≤ (5 * 2 ^ m + 1) * n.choose 3` for all `n ≥ max N 4`.
-/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H1_R1

open Filter

/-- Bridge: pure-`ℕ` dyadic Razborov density bounds imply the parent real `5 / 9 + ε` core. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ≤ n → ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
      9 * 2 ^ m * G.card ≤ (5 * 2 ^ m + 1) * n.choose 3) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
      (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)

/-- Pure-`ℕ` dyadic Razborov core: `9 * 2 ^ m * |G| ≤ (5 * 2 ^ m + 1) * C(n, 3)`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ≤ n → ∀ G : Finset (Finset (Fin n)),
    G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
    (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
    9 * 2 ^ m * G.card ≤ (5 * 2 ^ m + 1) * n.choose 3

theorem main : H1 → H2 → OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H1_R1
