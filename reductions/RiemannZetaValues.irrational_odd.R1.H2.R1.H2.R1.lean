import OMAReductions.R_RiemannZetaValues_irrational_odd_R1_H2_R1

namespace OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1_H2_R1

def H1 : Prop :=
  (1 : ℝ) < (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) ∧
  ∀ (m : ℕ) (p q : ℕ), 1 ≤ q → 1 ≤ p →
    0 < |(q : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) - (p : ℝ)| →
    |(q : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) - (p : ℝ)| < 1 / ((m : ℝ) + 1) →
    ∃ p' q' : ℤ,
      0 < |(q' : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) - (p' : ℝ)| ∧
      |(q' : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) - (p' : ℝ)| < 1 / ((m : ℝ) + 1)

def H2 : Prop :=
  (1 : ℝ) < (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) →
  ∀ m : ℕ, ∃ p q : ℕ, 1 ≤ q ∧ 1 ≤ p ∧
    0 < |(q : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) - (p : ℝ)| ∧
    |(q : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) - (p : ℝ)| < 1 / ((m : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hz5, hlift⟩
  intro m
  rcases h2 hz5 m with ⟨p, q, hq, hp, hpos, hlt⟩
  exact hlift m p q hq hp hpos hlt

end OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1_H2_R1
