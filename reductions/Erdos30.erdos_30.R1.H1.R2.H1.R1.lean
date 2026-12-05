import OMAReductions.R_Erdos30_erdos_30_R1_H1_R2

open Filter

namespace OMA.R_Erdos30_erdos_30_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    0 < (n : ℝ) ^ ((21 : ℝ) / 40) ∧ (n : ℝ) ^ ((21 : ℝ) / 40) < (n : ℝ)

def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ≤ n →
    0 < (n : ℝ) ^ ((21 : ℝ) / 40) → (n : ℝ) ^ ((21 : ℝ) / 40) < (n : ℝ) →
    (n : ℝ) ^ ((21 : ℝ) / 40) / 2 ≤
      Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ((21 : ℝ) / 40))

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R2.H1 := by
  intro h1 h2
  rcases h2 with ⟨N, hN⟩
  unfold OMA.R_Erdos30_erdos_30_R1_H1_R2.H1
  rw [Filter.eventually_atTop]
  refine ⟨max N 2, fun n hn => ?_⟩
  have h2n : 2 ≤ n := le_trans (le_max_right N 2) hn
  rcases h1 n h2n with ⟨hpos, hlt⟩
  exact hN n (le_trans (le_max_left N 2) hn) h2n hpos hlt

end OMA.R_Erdos30_erdos_30_R1_H1_R2_H1_R1
