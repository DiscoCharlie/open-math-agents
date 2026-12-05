import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1

open Complex Filter Real MeasureTheory Asymptotics
open scoped ComplexConjugate Topology

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (C : ℕ) (x y t : ℝ), 1 ≤ t →
    x ≤ (C : ℝ) * (|y| / Real.sqrt t + 1) →
    x ≤ (C : ℝ) * |y| / Real.sqrt t + (C : ℝ)

def H2 : Prop :=
  let D : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊,
      ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))
  let M : ℝ → ℂ := fun t =>
    D t + (Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) /
      Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) ^ 2 * star (D t)
  let Δ : ℝ → ℝ := fun x =>
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)) -
      x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1)
  ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
    ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - M t‖ ≤
      (C : ℝ) * (|Δ (t / (2 * Real.pi))| / Real.sqrt t + 1)

theorem main : H1 → H2 → OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1.H1, H2] at h2 ⊢
  rcases h2 with ⟨C, _, hC⟩
  exact ⟨(C : ℝ), (C : ℝ), fun t ht => h1 C _ _ t ht (hC t ht)⟩

end OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1_H1_R1
