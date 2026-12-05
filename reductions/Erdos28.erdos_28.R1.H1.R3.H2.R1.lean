import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3

open Finset AdditiveCombinatorics
open scoped Pointwise

namespace OMA.R_Erdos28_erdos_28_R1_H1_R3_H2_R1

def H1 : Prop :=
  ∀ (L : ℕ) (S : Finset ℕ),
    (∀ n ≤ L, ∃ a ∈ S, ∃ b ∈ S, a + b = n) →
    0 ∈ S ∧ L + 1 ≤ S.card ^ 2

def H2 : Prop :=
  let obstruction := fun (g L : ℕ) => ∀ S : Finset ℕ, S ⊆ Iic L →
    (∀ n ≤ L, ∃ a ∈ S, ∃ b ∈ S, a + b = n) → ∃ n ≤ L, g < sumRep (S : Set ℕ) n
  ∀ g D : ℕ, 7 ≤ g → obstruction g D → ∃ L ≥ D, ∀ S : Finset ℕ, S ⊆ Iic L →
    0 ∈ S → L + 1 ≤ S.card ^ 2 →
    (∀ n ≤ L, ∃ a ∈ S, ∃ b ∈ S, a + b = n) →
    (∀ b M : ℕ, b ≤ g → obstruction b M → ∀ (P : Finset ℕ) (s : ℕ),
      g + 2 - b ≤ sumRep (P : Set ℕ) s → M + s ≤ L →
      ∃ n ≤ M, ¬ ∃ x y : ℕ, (∀ p ∈ P, x + p ∈ S) ∧
        (∀ p ∈ P, y + p ∈ S) ∧ x + y = n) →
    ∃ n ≤ L, g + 1 < sumRep (S : Set ℕ) n

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R1_H1_R3.H2 := by
  intro h1 h2
  dsimp only [H2, OMA.R_Erdos28_erdos_28_R1_H1_R3.H2] at h2 ⊢
  intro g D hg hobs
  rcases h2 g D hg hobs with ⟨L, hLD, hL⟩
  refine ⟨L, hLD, fun S hsub hcov hforb => ?_⟩
  rcases h1 L S hcov with ⟨h0, hsq⟩
  exact hL S hsub h0 hsq hcov hforb

end OMA.R_Erdos28_erdos_28_R1_H1_R3_H2_R1
