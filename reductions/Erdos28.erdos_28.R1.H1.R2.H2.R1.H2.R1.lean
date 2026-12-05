import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2_H2_R1

open Finset AdditiveCombinatorics
open scoped Classical

namespace OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset ℕ) (B : Set ℕ), 0 < m →
    let T : Set ℕ := {x | x % m ∈ F ∧ x / m ∈ B}
    (∀ n, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
    0 ∈ F ∧ 0 ∈ B ∧ (∀ r < m, ∃ a ∈ F, ∃ b ∈ F, a + b = r) ∧ m ≤ F.card ^ 2

def H2 : Prop :=
  ∀ G : ℕ, ∃ C : ℕ, ∀ (m : ℕ) (F : Finset ℕ) (B : Set ℕ),
    0 < m → F ⊆ range m →
    0 ∈ F → 0 ∈ B → (∀ r < m, ∃ a ∈ F, ∃ b ∈ F, a + b = r) → m ≤ F.card ^ 2 →
    let T : Set ℕ := {x | x % m ∈ F ∧ x / m ∈ B}
    (∀ n, ∃ a ∈ T, ∃ b ∈ T, a + b = n) → (∀ n, sumRep T n ≤ G) → F.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2
  intro G
  rcases h2 G with ⟨C, hC⟩
  refine ⟨C, fun m F B hm hF hbas hrep => ?_⟩
  rcases h1 m F B hm hbas with ⟨h0F, h0B, hcov, hsq⟩
  exact hC m F B hm hF h0F h0B hcov hsq hbas hrep

end OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1
