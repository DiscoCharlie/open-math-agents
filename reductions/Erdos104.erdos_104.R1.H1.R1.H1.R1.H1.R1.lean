import OMAReductions.R_Erdos104_erdos_104_R1_H1_R1_H1_R1

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

namespace OMA.R_Erdos104_erdos_104_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k ≤ c

def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ Q : Finset ℝ², N ≤ Q.card →
    (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) →
    ∀ T : Finset (Sphere ℝ²),
      (∀ s ∈ T, s.radius = 1 ∧ (Q.filter fun p => p ∈ s).card = 3 ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → (1 / 2 : ℝ) ≤ dist a b ∧ dist a b ≠ 2)) →
      ¬ (∀ p ∈ Q, ((1 : ℝ) / (2 : ℝ) ^ k) * (Q.card : ℝ) ≤ ((T.filter (fun s => p ∈ s)).card : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 c hc
  rcases h1 c hc with ⟨k, hk⟩
  rcases h2 k with ⟨N, hN⟩
  refine ⟨N, fun Q hQ hbox T hT hdeg => ?_⟩
  apply hN Q hQ hbox T hT
  intro p hp
  have hQ0 : (0 : ℝ) ≤ (Q.card : ℝ) := Nat.cast_nonneg _
  exact le_trans (mul_le_mul_of_nonneg_right hk hQ0) (hdeg p hp)

end OMA.R_Erdos104_erdos_104_R1_H1_R1_H1_R1_H1_R1
