import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H2_R1

open Filter

namespace OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (k + 2) ≤ ε) ∧
  (∀ a b : ℝ, a ≤ b → ∀ n : ℕ, 1 ≤ n →
    Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ b) ≤ Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ a))

def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 2))) < Chebyshev.psi (n : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 ε hε0 _hε1
  rcases h1 with ⟨hdyad, hmono⟩
  rcases hdyad ε hε0 with ⟨k, hk⟩
  filter_upwards [h2 k, Filter.eventually_ge_atTop 1] with n hn hn1
  exact lt_of_le_of_lt (hmono ((1 : ℝ) / (2 : ℝ) ^ (k + 2)) ε hk n hn1) hn

end OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1
