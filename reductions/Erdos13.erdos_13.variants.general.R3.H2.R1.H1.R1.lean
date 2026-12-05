import OMAReductions.R_Erdos13_erdos_13_variants_general_R3_H2_R1

open Finset

namespace OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (C N a : ℕ), 3 * a ≤ N + 3 * C → (a : ℝ) ≤ (N : ℝ) / 3 + (C : ℝ)

def H2 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, 1 ≤ N → ∀ A ⊆ Icc 1 N, A.Nonempty →
    (∀ a ∈ A, ∀ x ∈ A, ∀ y ∈ A, a < x → a < y → ¬ (a ∣ x + y)) →
    3 * A.card ≤ N + 3 * C

theorem main : H1 → H2 → OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1.H1 := by
  intro h1 h2
  rcases h2 with ⟨C, hC⟩
  refine ⟨(C : ℝ), fun N A hsub hfree => ?_⟩
  by_cases hne : A.Nonempty
  · have hN1 : 1 ≤ N := by
      rcases hne with ⟨x, hx⟩
      have hx' := hsub hx
      rw [mem_Icc] at hx'
      omega
    exact h1 C N A.card (hC N hN1 A hsub hne hfree)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

end OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1_H1_R1
