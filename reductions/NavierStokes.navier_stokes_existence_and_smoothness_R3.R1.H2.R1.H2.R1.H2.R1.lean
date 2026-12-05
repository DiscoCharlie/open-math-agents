import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (T : ℝ) (v : ℝ³ → ℝ → ℝ³), 1 < T →
    (∃ C₁ : ℝ, ∀ t ∈ Icc 0 1, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C₁) →
    (∃ C₂ : ℝ, ∀ t ∈ Ico 1 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C₂) →
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C

def H2 : Prop :=
  ∀ (v : ℝ³ → ℝ → ℝ³),
    (∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 1,
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
    ∃ C₁ : ℝ, ∀ t ∈ Icc 0 1, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C₁

def H3 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T > (0 : ℝ), 1 < T → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ C₂ : ℝ, ∀ t ∈ Ico 1 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C₂

theorem main : H1 → H2 → H3 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  intro u₀ hu₀ T hT h1T v p hsol
  have hinit : ∃ C₁ : ℝ, ∀ t ∈ Icc 0 1, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C₁ :=
    h2 v (fun m => hsol.2.2.2.2.2 m 1 h1T)
  have htail : ∃ C₂ : ℝ, ∀ t ∈ Ico 1 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C₂ :=
    h3 u₀ hu₀ T hT h1T v p hsol
  exact h1 T v h1T hinit htail

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1
