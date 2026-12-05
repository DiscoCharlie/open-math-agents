import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1

open Real
open scoped ArithmeticFunction.sigma

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 5040 < n → IsPrimePow n →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

def H2 : Prop :=
  RiemannHypothesis → ∀ n : ℕ, 5040 < n → ¬ IsPrimePow n →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1.H1 := by
  intro h1 h2 hrh n hn
  by_cases hpp : IsPrimePow n
  · exact h1 n hn hpp
  · exact h2 hrh n hn hpp

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1
