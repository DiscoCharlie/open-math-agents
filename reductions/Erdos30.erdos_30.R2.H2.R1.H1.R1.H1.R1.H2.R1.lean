import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1

open Filter

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  (∀ η : ℝ, 0 < η → ∃ k : ℕ, (1 : ℝ) / ((k : ℝ) + 3) ≤ η) ∧
  (∀ (n p : ℕ) (η : ℝ), p.Prime → p ≤ n → (n : ℝ) - (n : ℝ) ^ η < (p : ℝ) →
    Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.theta (n : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 3)) < (p : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hrat, htheta⟩
  intro η hη0 _
  rcases hrat η hη0 with ⟨k, hk⟩
  filter_upwards [h2 k, Filter.eventually_ge_atTop 1] with n hn hn1
  rcases hn with ⟨p, hp, hpn, hlt⟩
  have hpow : (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 3)) ≤ (n : ℝ) ^ η :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hk
  exact htheta n p η hp hpn (by linarith)

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1
