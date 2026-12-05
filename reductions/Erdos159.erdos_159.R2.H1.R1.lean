import OMAReductions.R_Erdos159_erdos_159_R2

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos159_erdos_159_R2_H1_R1

def H1 : Prop :=
  ∀ (ε A : ℝ) (n m : ℕ), 0 < ε → ε ≤ 1 → 1 ≤ A → 1 ≤ n → m ≤ n →
    (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)

def H2 : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n → n < m →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ v : Fin m, 2 * (Finset.univ.filter (G.Adj v)).card ≤ n) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R2.H1 := by
  intro h1 h2
  rcases h2 with ⟨ε, A, hε0, hε1, hA, hbody⟩
  refine ⟨ε, A, hε0, hA, fun n m G hn hc4 hcf hkn hdeg => ?_⟩
  by_cases hlt : n < m
  · exact hbody n m G hn hlt hc4 hcf hkn hdeg
  · exact h1 ε A n m hε0 hε1 hA hn (by omega)

end OMA.R_Erdos159_erdos_159_R2_H1_R1
