import OMAReductions.R_Erdos67_erdos_67_R1_H1_R1_H1_R1

namespace OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1

open Filter Complex

def H1 : Prop :=
  ∀ (N₀ : ℕ) (X : ℝ), 16 ≤ N₀ → (N₀ : ℝ) ≤ X →
    1 < Real.log X ∧ 0 < Real.sqrt (Real.log X)

def H2 : Prop :=
  ∃ K N₀ : ℕ, 1 ≤ K ∧ 16 ≤ N₀ ∧ ∀ X h : ℝ, (N₀ : ℝ) ≤ X → 1 < Real.log X →
    10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
      (K : ℝ) * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  rcases h2 with ⟨K, N₀, hK, hN0, hmain⟩
  refine ⟨(K : ℝ), by exact_mod_cast (by omega : 0 < K), (N₀ : ℝ), fun X h hX hh1 hh2 => ?_⟩
  exact hmain X h hX (h1 N₀ X hN0 hX).1 hh1 hh2

end OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1
