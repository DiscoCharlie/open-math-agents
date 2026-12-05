import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R1

def H1 : Prop :=
  ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 →
    (∃ m : ℕ, (1 : ℝ) / 2 + 1 / (2 : ℝ) ^ (m + 2) ≤ s.re) ∧ s ≠ 1 ∧ s ≠ 0

def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ m : ℕ, ∀ s : ℂ, (1 : ℝ) / 2 + 1 / (2 : ℝ) ^ (m + 2) ≤ s.re → s.re < 1 →
      s ≠ 1 → s ≠ 0 → χ.LFunction s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1.H3 := by
  intro h1 h2 q _ hq χ hprim s hre1 hre2
  rcases h1 s hre1 hre2 with ⟨⟨m, hm⟩, hne1, hne0⟩
  exact h2 q hq χ hprim m s hm hre2 hne1 hne0

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R1
