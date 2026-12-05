import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2

open Filter Set
open scoped Manifold ContDiff EuclideanGeometry Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  let Φ := fun (w : ℝ → ℝ) (t : ℝ) =>
    w t * (4 * t + 1) ^ (-(3 / 4) : ℝ) + 2 * Real.pi * (4 * t + 1) ^ (1 / 4 : ℝ)
  ∀ a : ℝ, 0 ≤ a →
    ∃ (n : ℕ) (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ),
      t 0 = 0 ∧ t n = 0 ∧ Monotone t ∧ w 0 0 = a ∧ 0 ≤ w n (t n) ∧
      (∀ i < n, ContinuousOn (w i) (Icc (t i) (t (i + 1)))) ∧
      (∀ i < n, ∀ x ∈ Ico (t i) (t (i + 1)), ∀ r > 0,
        ∃ᶠ y in 𝓝[>] x, (y - x)⁻¹ * (Φ (w i) y - Φ (w i) x) < r) ∧
      (∀ i < n, w (i + 1) (t (i + 1)) ≤ w i (t (i + 1)))

def H2 : Prop :=
  let Φ := fun (w : ℝ → ℝ) (t : ℝ) =>
    w t * (4 * t + 1) ^ (-(3 / 4) : ℝ) + 2 * Real.pi * (4 * t + 1) ^ (1 / 4 : ℝ)
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [CompactSpace M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M]
    [SimplyConnectedSpace M],
    ∃ a : ℝ, 0 ≤ a ∧ ∀ T > 0,
      (∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
        ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) ∨
      ∃ (n : ℕ) (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ),
        t 0 = 0 ∧ t n = T ∧ Monotone t ∧ w 0 0 = a ∧ 0 ≤ w n (t n) ∧
        (∀ i < n, ContinuousOn (w i) (Icc (t i) (t (i + 1)))) ∧
        (∀ i < n, ∀ x ∈ Ico (t i) (t (i + 1)), ∀ r > 0,
          ∃ᶠ y in 𝓝[>] x, (y - x)⁻¹ * (Φ (w i) y - Φ (w i) x) < r) ∧
        (∀ i < n, w (i + 1) (t (i + 1)) ≤ w i (t (i + 1)))

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2
  dsimp only [OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2.H2, H1, H2] at h1 h2 ⊢
  intro M _ _ _ _ _ _ _
  rcases h2 M with ⟨a, ha0, hall⟩
  refine ⟨a, ha0, fun T hT => ?_⟩
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · exact Or.inr (h1 a ha0)
  · exact hall T hTpos

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2_H2_R1
