import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H1_R1

open Filter

namespace OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  (∀ η : ℝ, 0 < η → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ η) ∧
  (∀ a b : ℝ, a ≤ b → ∀ x : ℕ, 1 ≤ x → (x : ℝ) ^ a ≤ (x : ℝ) ^ b)

def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ x : ℕ in Filter.atTop,
    Chebyshev.theta (x : ℝ) ≤ (x : ℝ) + (x : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / (2 : ℝ) ^ (k + 1)) / 2

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 η hη0 _hη1
  rcases h1 with ⟨hdyad, hmono⟩
  rcases hdyad η hη0 with ⟨k, hk⟩
  filter_upwards [h2 k, Filter.eventually_ge_atTop 1] with x hx hx1
  have hpow := hmono ((1 : ℝ) / 2 + 1 / (2 : ℝ) ^ (k + 1)) ((1 : ℝ) / 2 + η) (by linarith) x hx1
  linarith

end OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1_H1_R1
