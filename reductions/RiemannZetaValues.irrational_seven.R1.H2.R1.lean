import OMAReductions.R_RiemannZetaValues_irrational_seven_R1

namespace OMA.R_RiemannZetaValues_irrational_seven_R1_H2_R1

def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ ε) ∧
  (1 : ℝ) < ∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7

def H2 : Prop :=
  (1 : ℝ) < ∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7 →
  ∀ k : ℕ, ∃ (p : ℤ) (q : ℕ),
    0 < |(q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) - (p : ℝ)| ∧
    |(q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) - (p : ℝ)| <
      (1 : ℝ) / (2 : ℝ) ^ (k + 1)

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_seven_R1.H2 := by
  intro h1 h2 ε hε
  rcases h1 with ⟨hdyad, hgt1⟩
  rcases hdyad ε hε with ⟨k, hk⟩
  rcases h2 hgt1 k with ⟨p, q, hpos, hlt⟩
  exact ⟨p, q, hpos, lt_of_lt_of_le hlt hk⟩

end OMA.R_RiemannZetaValues_irrational_seven_R1_H2_R1
