import OMAReductions.R_Erdos99_erdos_99_R1_H2_R1

namespace OMA.R_Erdos99_erdos_99_R1_H2_R1_H2_R1

open Filter Metric
open scoped InnerProductSpace

def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))), 3 ≤ n → A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * Real.sqrt n →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    1 < diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
    diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 ≤ 4 * (n : ℝ)

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    1 < diam (A : Set (EuclideanSpace ℝ (Fin 2))) →
    diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 ≤ 4 * (n : ℝ) →
    (∀ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
        0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (∃ p ∈ A, ∃ q ∈ A, ∃ x ∈ A, ∃ y ∈ A,
      dist p q = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist x y = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ ((x = p ∧ y = q) ∨ (x = q ∧ y = p))) →
    ∃ B : Finset (EuclideanSpace ℝ (Fin 2)), B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set (EuclideanSpace ℝ (Fin 2))) <
        diam (A : Set (EuclideanSpace ℝ (Fin 2)))

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h2] with n hn A hcard hsep hunit hcap hjam htri htwo
  rcases h1 n A hn.1 hcard hsep hunit hcap htri with ⟨hd1, hdsq⟩
  exact hn.2 A hcard hsep hunit hd1 hdsq hjam htri htwo

end OMA.R_Erdos99_erdos_99_R1_H2_R1_H2_R1
