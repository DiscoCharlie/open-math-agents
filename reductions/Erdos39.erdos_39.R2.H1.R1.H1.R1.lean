import OMAReductions.R_Erdos39_erdos_39_R2_H1_R1

open Finset

namespace OMA.R_Erdos39_erdos_39_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a b u v : ℕ, b < a → v < u → a + v ≠ u + b → a - b ≠ u - v

def H2 : Prop :=
  ∃ B : ℕ → Finset ℕ,
    (∀ j, B j ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1))) ∧
    (∀ j, IsSidon ((B j : Finset ℕ) : Set ℕ)) ∧
    (∀ j, 2 ^ j ≤ (B j).card ^ 2 * (j + 2) ^ 4) ∧
    ∀ i j, i < j → ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ B j, ∀ v ∈ B j, b < a → v < u → a + v ≠ u + b

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R2_H1_R1.H1 := by
  intro h1 h2
  rcases h2 with ⟨B, hsub, hsid, hcard, hdiff⟩
  refine ⟨B, hsub, hsid, hcard, fun i j hij a ha b hb u hu v hv hba hvu => ?_⟩
  exact h1 a b u v hba hvu (hdiff i j hij a ha b hb u hu v hv hba hvu)

end OMA.R_Erdos39_erdos_39_R2_H1_R1_H1_R1
