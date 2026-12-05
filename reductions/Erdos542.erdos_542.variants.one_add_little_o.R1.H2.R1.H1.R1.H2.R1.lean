import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1

open Finset Filter
open scoped Topology

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ,
    (∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ A : Finset ℕ, Erdos542.IsLcmFree n A → p ∈ A →
        ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + (1 : ℝ) / ((k : ℝ) + 1)) →
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → p ∈ A →
        ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → ∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    ∀ A : Finset ℕ, Erdos542.IsLcmFree n A → p ∈ A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + (1 : ℝ) / ((k : ℝ) + 1)

theorem main : H1 → H2 →
    OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  intro p hp h11
  exact h1 p (h2 p hp h11)

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1_H2_R1
