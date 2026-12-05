import OMAReductions.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1

namespace OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 → 0 < s.im →
    (∃ m k : ℕ, (1 : ℝ) / 2 + 1 / (2 : ℝ) ^ (m + 2) ≤ s.re ∧
      (k : ℝ) < s.im ∧ s.im ≤ (k + 1 : ℝ)) ∧
    s ≠ 1 ∧ ∀ n : ℕ, s ≠ -(n : ℂ)

def H2 : Prop :=
  ∀ m k : ℕ, ∀ s : ℂ,
    (1 : ℝ) / 2 + 1 / (2 : ℝ) ^ (m + 2) ≤ s.re → s.re < 1 →
    (k : ℝ) < s.im → s.im ≤ (k + 1 : ℝ) →
    s ≠ 1 → (∀ n : ℕ, s ≠ -(n : ℂ)) → riemannZeta s ≠ 0

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1.H2 := by
  intro h1 h2 s hre1 hre2 him
  rcases h1 s hre1 hre2 him with ⟨⟨m, k, hm, hk1, hk2⟩, hne1, hneneg⟩
  exact h2 m k s hm hre2 hk1 hk2 hne1 hneneg

end OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R1
