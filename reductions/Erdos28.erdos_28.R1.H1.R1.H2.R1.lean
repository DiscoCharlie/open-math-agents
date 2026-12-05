import OMAReductions.R_Erdos28_erdos_28_R1_H1_R1

open AdditiveCombinatorics

namespace OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (d : ℕ) (T : Finset ℕ),
    (∀ n ≤ d, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
    0 ∈ T ∧ d + 1 ≤ T.card ^ 2

def H2 : Prop :=
  let boundedLength := fun g : ℕ => ∃ K : ℕ, ∀ (d : ℕ) (T : Finset ℕ),
    d ∈ T → T ⊆ Finset.Iic d → (∀ n ≤ d, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
    (∀ n, sumRep (T : Set ℕ) n ≤ g) → T.card ≤ K
  let boundedLengthRich := fun g : ℕ => ∃ K : ℕ, ∀ (d : ℕ) (T : Finset ℕ),
    d ∈ T → 0 ∈ T → d + 1 ≤ T.card ^ 2 → T ⊆ Finset.Iic d →
    (∀ n ≤ d, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
    (∀ n, sumRep (T : Set ℕ) n ≤ g) → T.card ≤ K
  ∀ r : ℕ, 2 ≤ r → boundedLength (2 * r + 1) → boundedLengthRich (2 * (r + 1) + 1)

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H2, OMA.R_Erdos28_erdos_28_R1_H1_R1.H2] at h2 ⊢
  intro r hr hbase
  rcases h2 r hr hbase with ⟨K, hK⟩
  refine ⟨K, fun d T hd hsub hcov hrep => ?_⟩
  rcases h1 d T hcov with ⟨h0, hsq⟩
  exact hK d T hd h0 hsq hsub hcov hrep

end OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1
