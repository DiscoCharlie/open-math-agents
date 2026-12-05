import OMAReductions.R_Erdos50_erdos_50_R2_H2_R1_H2_R1

namespace OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1

open Filter Topology

def H1 : Prop :=
  ∀ (q : ℚ) (M : ℕ), ((q : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1) →
    0 < M → 2 ∣ M → q.den.Coprime M →
    Odd q.den ∧ 3 ≤ q.den ∧ 2 ≤ M

def H2 : Prop :=
  ∀ q : ℚ, let x : ℝ := q
    x ∈ Set.Ioo (1 / 2 : ℝ) 1 → Odd q.den → 3 ≤ q.den →
    (¬ ∃ d : ℕ, 0 < d ∧ x = (d.totient : ℝ) / d) →
    ∀ M : ℕ, 2 ≤ M → 2 ∣ M → (Squarefree q.den ∧ q.den.Coprime M) →
    (∀ p : ℕ, p.Prime → ((p : ℝ) - 1) / p < x → p ∣ M) →
      (∃ C > (0 : ℝ), ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ D : Finset ℕ,
        (∀ d ∈ D, 0 < d) → (∀ d ∈ D, Nat.Coprime d M) →
        (∀ d ∈ D, ∏ p ∈ d.primeFactors, p = d) →
        (∀ d ∈ D, ∀ p ∈ d.primeFactors, h * (p : ℝ) < 1) →
        (∀ d ∈ D, |(d.totient : ℝ) / d - x| ≤ h) →
        (∑ d ∈ D, (d : ℝ)⁻¹) ≤ C * h * (1 + Real.log h⁻¹)) →
      ∀ v : ℝ, 0 < v → ∃ a b : ℝ, a < b ∧ ∃ k : ℕ,
        ¬ Tendsto (fun t : ℕ =>
          let Q := (Finset.range (t + 1)).filter Nat.Prime
          let r (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
          ((t : ℝ) * r Q) * ∑ D ∈ Q.powerset.filter (fun D =>
            (∀ p ∈ D, ¬ p ∣ M) ∧ x + a / t ≤ r D ∧ r D < x + b / t ∧ k < D.card),
            ((∏ p ∈ D, p : ℕ) : ℝ)⁻¹) atTop (𝓝 (v * (b - a)))

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 q
  dsimp only
  intro hx hnot M hM0 h2M hcop hsmall hdens v hv
  rcases h1 q M hx hM0 h2M hcop.2 with ⟨hodd, hden3, hM2⟩
  exact h2 q hx hodd hden3 hnot M hM2 h2M hcop hsmall hdens v hv

end OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1
