import OMAReductions.R_Erdos104_erdos_104_R1_H1_R1_H2_R1

namespace OMA.R_Erdos104_erdos_104_R1_H1_R1_H2_R1_H1_R1

open Finset EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  (∀ r s : ℕ, ∃ N : ℕ, ∀ Q : Finset ℝ²,
    N ≤ Q.card → (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) → ∀ T : Finset (Sphere ℝ²),
    (∀ c ∈ T, (c.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ c}.ncard = 3 ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ c → b ∈ c → dist a b ≠ 2) ∧
      (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ a ∈ c ∧ b ∈ c ∧ dist a b < (1 / 2 : ℝ))) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ c → b ∈ c → (1 : ℝ) / 2 ^ (r + 1) ≤ dist a b)) →
    2 ^ (s + 1) * T.card ≤ Q.card ^ 2) →
  ∀ d e : ℝ, 0 < d → 0 < e → ∃ N : ℕ, ∀ Q : Finset ℝ²,
    N ≤ Q.card → (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) → ∀ T : Finset (Sphere ℝ²),
    (∀ c ∈ T, (c.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ c}.ncard = 3 ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ c → b ∈ c → dist a b ≠ 2) ∧
      (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ a ∈ c ∧ b ∈ c ∧ dist a b < (1 / 2 : ℝ))) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ c → b ∈ c → d ≤ dist a b)) →
    (T.card : ℝ) ≤ e * (Q.card : ℝ) ^ 2

def H2 : Prop :=
  ∀ r s : ℕ, ∃ N : ℕ, ∀ Q : Finset ℝ²,
    N ≤ Q.card → (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) → ∀ T : Finset (Sphere ℝ²),
    (∀ c ∈ T, (c.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ c}.ncard = 3 ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ c → b ∈ c → dist a b ≠ 2) ∧
      (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ a ∈ c ∧ b ∈ c ∧ dist a b < (1 / 2 : ℝ))) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ c → b ∈ c → (1 : ℝ) / 2 ^ (r + 1) ≤ dist a b)) →
    2 ^ (s + 1) * T.card ≤ Q.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R1_H1_R1_H2_R1.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos104_erdos_104_R1_H1_R1_H2_R1_H1_R1
