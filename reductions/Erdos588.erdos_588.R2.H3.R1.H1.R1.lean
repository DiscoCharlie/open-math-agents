import OMAReductions.R_Erdos588_erdos_588_R2_H3_R1

open scoped Classical

namespace OMA.R_Erdos588_erdos_588_R2_H3_R1_H1_R1

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, (1 : ℝ) / (2 : ℝ) ^ m ≤ δ

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ D m : ℕ, ∃ N : ℕ,
    ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
      (∀ v ∈ V, v ≠ 0) →
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
      (∀ w : Fin 3 → ℝ, w ≠ 0 →
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ k) →
      (∀ w ∈ W, w ≠ 0 ∧
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = k) →
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ t : ℝ, w₁ ≠ t • w₂) →
      ∀ F : MvPolynomial (Fin 3) ℝ,
        (∃ v : Fin 3 → ℝ, MvPolynomial.eval v F ≠ 0) →
        F.totalDegree ≤ D →
        (∀ (t : ℝ) (v : Fin 3 → ℝ),
          MvPolynomial.eval (fun i => t * v i) F =
            t ^ F.totalDegree * MvPolynomial.eval v F) →
        (∀ w ∈ W, 3 ≤ (V.filter (fun v =>
          w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 ∧ MvPolynomial.eval v F = 0)).card) →
        (W.card : ℝ) ≤ ((1 : ℝ) / (2 : ℝ) ^ m) * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos588_erdos_588_R2_H3_R1.H1 := by
  intro h1 h2 k hk D δ hδ
  rcases h1 δ hδ with ⟨m, hm⟩
  rcases h2 k hk D m with ⟨N, hN⟩
  refine ⟨N, fun V W hV h1V h2V h3V h4W h5W F hF0 hFd hFh h3F => ?_⟩
  have hle := hN V W hV h1V h2V h3V h4W h5W F hF0 hFd hFh h3F
  have hsq : (0 : ℝ) ≤ (V.card : ℝ) ^ 2 := by positivity
  exact le_trans hle (mul_le_mul_of_nonneg_right hm hsq)

end OMA.R_Erdos588_erdos_588_R2_H3_R1_H1_R1
