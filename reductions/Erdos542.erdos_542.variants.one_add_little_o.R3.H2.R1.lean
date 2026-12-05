import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R3

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, ∃ j : ℕ, (1 : ℝ) / (((2 ^ j : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1)

def H2 : Prop :=
  ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ, A.Nonempty → Erdos542.IsLcmFree n A →
    ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + 1 / (((2 ^ j : ℕ) : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3.H2 := by
  intro h1 h2 k
  rcases h1 k with ⟨j, hj⟩
  rcases h2 j with ⟨N, hN⟩
  refine ⟨N, fun n hn A hA => ?_⟩
  by_cases hne : A.Nonempty
  · exact le_trans (hN n hn A hne hA) (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [Finset.sum_empty]
    positivity

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1
