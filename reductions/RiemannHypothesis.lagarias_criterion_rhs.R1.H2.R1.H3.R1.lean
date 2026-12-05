import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1

open Real Finset Filter
open scoped Topology ArithmeticFunction.sigma

namespace OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (m : ℕ), 0 < m →
    (∃ e : ℝ, 0 < e ∧ e ≤ (1 : ℝ) / 28 ∧ ∀ k : ℕ, 0 < k →
      (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    2310 ∣ m ∧ 5 ≤ m.primeFactors.card

def H2 : Prop :=
  RiemannHypothesis → ∀ m : ℕ, 5040 < m → 2310 ∣ m → 5 ≤ m.primeFactors.card →
    (∃ e : ℝ, 0 < e ∧ e ≤ (1 : ℝ) / 28 ∧ ∀ k : ℕ, 0 < k →
      (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * log (log m)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1.H3 := by
  intro h1 h2
  intro hRH m hm _ hCA
  rcases h1 m (by omega) hCA with ⟨h2310, hpf5⟩
  exact h2 hRH m hm h2310 hpf5 hCA

end OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1
