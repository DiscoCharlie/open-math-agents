import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  (∀ C : ℝ, ∃ K : ℕ, ENNReal.ofReal C ≤ (K : ENNReal)) ∧
  (∀ T : ℝ, 1 < T → ∀ t ∈ Ico (0 : ℝ) T, t ∈ Icc (0 : ℝ) 1 ∨ t ∈ Ioo (1 : ℝ) T)

def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T > (0 : ℝ), 1 < T → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      (∃ K : ℕ, ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ (K : ENNReal)) →
      (∃ M₁ : ℝ, ∀ x, ∀ t ∈ Icc 0 1, ‖v x t‖ ≤ M₁) ∧
      (∃ M₂ : ℝ, ∀ x, ∀ t ∈ Ioo 1 T, ‖v x t‖ ≤ M₂)

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 u₀ hu₀ T hT0 hT1 v p hns hL3
  rcases h1 with ⟨hceil, hsplit⟩
  rcases hL3 with ⟨C, hC⟩
  rcases hceil C with ⟨K, hK⟩
  rcases h2 u₀ hu₀ T hT0 hT1 v p hns ⟨K, fun t ht => le_trans (hC t ht) hK⟩ with ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
  refine ⟨max M₁ M₂, fun x t ht => ?_⟩
  rcases hsplit T hT1 t ht with ht1 | ht2
  · exact le_trans (hM₁ x t ht1) (le_max_left _ _)
  · exact le_trans (hM₂ x t ht2) (le_max_right _ _)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H2_R1
