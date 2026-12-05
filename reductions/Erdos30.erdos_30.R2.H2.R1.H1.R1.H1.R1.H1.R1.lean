import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1

open Filter

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n p : ℕ), p.Prime → p ≤ n → 8 * (n - p) < Nat.sqrt n →
    Chebyshev.theta ((n : ℝ) - Real.sqrt (n : ℝ) / 8) < Chebyshev.theta (n : ℝ)

def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ 8 * (n - p) < Nat.sqrt n

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  filter_upwards [h2] with n hn
  rcases hn with ⟨p, hp, hpn, hgap⟩
  exact h1 n p hp hpn hgap

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H1_R1
