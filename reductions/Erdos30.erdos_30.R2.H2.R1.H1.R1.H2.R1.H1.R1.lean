import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1

open Filter

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ δ : ℝ, (21 : ℝ) / 40 < δ → δ ≤ 1 →
    (δ = 1 ∧ ∀ n : ℕ, (n : ℝ) ^ δ = (n : ℝ) ∧ (n : ℝ) - (n : ℝ) ^ δ / 8 = 7 * (n : ℝ) / 8) ∨
    ((21 : ℝ) / 40 < δ ∧ δ < 1)

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (n : ℝ) / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi (7 * (n : ℝ) / 8)

def H3 : Prop :=
  ∀ δ : ℝ, (21 : ℝ) / 40 < δ → δ < 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)

theorem main : H1 → H2 → H3 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3
  intro δ hδ1 hδ2
  rcases h1 δ hδ1 hδ2 with ⟨_, hlin⟩ | ⟨hlo, hhi⟩
  · rcases h2 with ⟨K, hK⟩
    refine ⟨K, fun n hn => ?_⟩
    rcases hlin n with ⟨h1', h2'⟩
    rw [h2', h1']
    exact hK n hn
  · exact h3 δ hlo hhi

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1
