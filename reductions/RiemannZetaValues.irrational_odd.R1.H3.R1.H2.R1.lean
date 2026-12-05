import OMAReductions.R_RiemannZetaValues_irrational_odd_R1_H3_R1

namespace OMA.R_RiemannZetaValues_irrational_odd_R1_H3_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 3 ≤ n → (1 : ℝ) < ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ≤ ε)

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (1 : ℝ) < (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) →
    ∀ m : ℕ, ∃ p q : ℕ, 1 ≤ q ∧ 1 ≤ p ∧
      0 < |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) - (p : ℝ)| ∧
      |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) - (p : ℝ)| < 1 / ((m : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R1_H3_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hz, hrat⟩
  intro n hn ε hε
  rcases hrat ε hε with ⟨m, hm⟩
  rcases h2 n hn (hz n hn) m with ⟨p, q, _, _, hpos, hlt⟩
  exact ⟨(p : ℤ), (q : ℤ), by simpa using hpos, lt_of_lt_of_le (by simpa using hlt) hm⟩

end OMA.R_RiemannZetaValues_irrational_odd_R1_H3_R1_H2_R1
