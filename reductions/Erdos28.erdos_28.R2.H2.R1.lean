import OMAReductions.R_Erdos28_erdos_28_R2

namespace OMA.R_Erdos28_erdos_28_R2_H2_R1

open Filter Set AdditiveCombinatorics Finset
open scoped Classical Pointwise BigOperators

def H1 : Prop :=
  ∀ (B : Set ℕ), 1 ≤ sumRep B 1 →
    (∀ᶠ N : ℕ in atTop, 4 * N ≤ ((Finset.Iic N).filter (· ∈ B)).card ^ 2) →
    (1 : ℕ) ∈ B ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      4 * N ≤ ((Finset.Iic N).filter (· ∈ B)).card ^ 2

def H2 : Prop :=
  ∀ (B : Set ℕ) (M N₀ : ℕ), 6 ≤ M → 1 ≤ N₀ → (0 : ℕ) ∈ B → (1 : ℕ) ∈ B →
    (∀ n, 1 ≤ sumRep B n ∧ sumRep B n ≤ M) →
    (∀ K, ∃ n ≥ K, 6 ≤ sumRep B n) →
    (∀ N, N + 1 ≤ ((Finset.Iic N).filter (· ∈ B)).card ^ 2 ∧
      ((Finset.Iic N).filter (· ∈ B)).card ^ 2 ≤ M * (2 * N + 1)) →
    (∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Iic N → (S : Set ℕ) ⊆ B →
      ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 ≤ M * S.card ^ 2) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, a + k * d ∈ B) →
    (∀ N : ℕ, N₀ ≤ N → 4 * N ≤ ((Finset.Iic N).filter (· ∈ B)).card ^ 2) →
    False

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R2.H2 := by
  intro h1 h2 B M hM h0 hrep h6 hcnt henergy hap hdense
  rcases h1 B (hrep 1).1 hdense with ⟨h1B, N₀, hN0, hNdense⟩
  exact h2 B M N₀ hM hN0 h0 h1B hrep h6 hcnt henergy hap hNdense

end OMA.R_Erdos28_erdos_28_R2_H2_R1
