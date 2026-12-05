import OMAReductions.R_Erdos588_erdos_588_R2_H3_R1

open scoped Classical

namespace OMA.R_Erdos588_erdos_588_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ m : ℕ, (1 : ℝ) / (2 : ℝ) ^ m ≤ η

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ m : ℕ,
    ∃ D : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
        (∀ v ∈ V, v ≠ 0) →
        (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
        (∀ w : Fin 3 → ℝ, w ≠ 0 →
          (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ k) →
        (∀ w ∈ W, w ≠ 0 ∧
          (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = k) →
        (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ t : ℝ, w₁ ≠ t • w₂) →
        (∀ v ∈ V, ((1 : ℝ) / (2 : ℝ) ^ m) * (V.card : ℝ) ≤
          (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card) →
        ((1 : ℝ) / (2 : ℝ) ^ m) * (V.card : ℝ) ^ 2 < (W.card : ℝ) →
        ∃ W' : Finset (Fin 3 → ℝ), W' ⊆ W ∧
          ∃ F : MvPolynomial (Fin 3) ℝ,
            (∃ v : Fin 3 → ℝ, MvPolynomial.eval v F ≠ 0) ∧
            F.totalDegree ≤ D ∧
            (∀ (t : ℝ) (v : Fin 3 → ℝ),
              MvPolynomial.eval (fun i => t * v i) F =
                t ^ F.totalDegree * MvPolynomial.eval v F) ∧
            δ * (V.card : ℝ) ^ 2 < (W'.card : ℝ) ∧
            (∀ w ∈ W', 3 ≤ (V.filter (fun v =>
              w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 ∧ MvPolynomial.eval v F = 0)).card)

theorem main : H1 → H2 → OMA.R_Erdos588_erdos_588_R2_H3_R1.H2 := by
  intro h1 h2 k hk η hη
  rcases h1 η hη with ⟨m, hm⟩
  rcases h2 k hk m with ⟨D, δ, hδ, N, hN⟩
  refine ⟨D, δ, hδ, N, fun V W hV h1V h2V h3V h4W h5W hdeg hW => ?_⟩
  have hV0 : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
  have hsq : (0 : ℝ) ≤ (V.card : ℝ) ^ 2 := by positivity
  refine hN V W hV h1V h2V h3V h4W h5W (fun v hv => le_trans (mul_le_mul_of_nonneg_right hm hV0) (hdeg v hv))
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm hsq) hW)

end OMA.R_Erdos588_erdos_588_R2_H3_R1_H2_R1
