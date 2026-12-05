import OMAReductions.R_Erdos89_erdos_89_R1_H2_R3_H2_R1

namespace OMA.R_Erdos89_erdos_89_R1_H2_R3_H2_R1_H2_R1

open Finset Filter EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  let X := {p : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (p i)}
  ∀ (S : Finset X) (k : ℕ) (o u v : Fin 2 → ℝ) (A : Finset ℝ),
    0 < k → k * A.card < S.card →
    (∀ x ∈ S, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
      ∀ i : Fin 2, x.val i = o i + (a - b) * u i + (a - c) * v i) →
    1 ≤ A.card ∧ k + 1 ≤ S.card

def H2 : Prop :=
  let X := {p : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (p i)}
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (S : Finset X) (k : ℕ), 0 < k → k + 1 ≤ S.card →
    (S.card : ℝ) ≤ Real.exp ((k : ℝ) ^ 2) →
    distinctDistances S = minimalDistinctDistances X S.card →
    (∀ T ⊆ S, S.card ≤ 2 * T.card → ¬ (∃ (f : X → ℤ × ℤ) (a b c : ℝ),
      ∀ x ∈ T, ∀ y ∈ T,
        dist x y ^ 2 = a * (f x - f y).1 ^ 2 + b * (f x - f y).1 * (f x - f y).2 + c * (f x - f y).2 ^ 2)) →
    (∃ (o u v : Fin 2 → ℝ) (A : Finset ℝ),
      1 ≤ A.card ∧ A.card ≤ distinctDistances S + 1 ∧ k * A.card < S.card ∧
      ∀ x ∈ S, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
        ∀ i : Fin 2, x.val i = o i + (a - b) * u i + (a - c) * v i) →
    S.card ≤ k * C * (distinctDistances S + 1)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨C, _, hC⟩
  refine ⟨C, fun S k hk hsize hmin hnolat hchart => ?_⟩
  rcases hchart with ⟨o, u, v, A, hA1, hA2, hrep⟩
  rcases h1 S k o u v A hk hA2 hrep with ⟨hApos, hSk⟩
  exact hC S k hk hSk hsize hmin hnolat ⟨o, u, v, A, hApos, hA1, hA2, hrep⟩

end OMA.R_Erdos89_erdos_89_R1_H2_R3_H2_R1_H2_R1
