import OMAReductions.R_Erdos67_erdos_67_R2

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1

def H1 : Prop :=
  ∀ g : ℕ → Bool,
    (∀ r : ℕ, ∃ d m : ℕ, 0 < d ∧ 0 < m ∧
      (2 ^ (r + 1) : ℤ) < |∑ k ∈ Finset.Icc 1 m, (if g (k * d) then (1 : ℤ) else -1)|) →
    ∀ C : ℝ, 2 ≤ C → ∃ d m : ℕ, 0 < d ∧ 0 < m ∧
      C < |∑ k ∈ Finset.Icc 1 m, (if g (k * d) then (1 : ℝ) else -1)|

def H2 : Prop :=
  ∀ g : ℕ → Bool, g 1 = true →
    (∃ b : ℕ → ℕ, (∀ j, 2 * (∏ i ∈ Finset.range j, b i) ≤ b j ∧ (j + 1).factorial ∣ b j) ∧
      ∀ (n : ℕ) (J : Finset ℕ), (∀ j ∈ J, n ≤ j + 1) → g (n * ∏ j ∈ J, b j) = g n) →
    ∀ r : ℕ, ∃ d m : ℕ, 0 < d ∧ 0 < m ∧
      (2 ^ (r + 1) : ℤ) < |∑ k ∈ Finset.Icc 1 m, (if g (k * d) then (1 : ℤ) else -1)|

theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_R2.H2 := by
  intro h1 h2 g hg hrec C hC
  exact h1 g (h2 g hg hrec) C hC

end OMA.R_Erdos67_erdos_67_R2_H2_R1
