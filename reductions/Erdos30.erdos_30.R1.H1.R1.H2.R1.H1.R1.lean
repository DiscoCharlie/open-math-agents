import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H2_R1

open Filter

namespace OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n p : ℕ, n - Nat.sqrt n ≤ p → p ≤ n → (n : ℝ) - Real.sqrt (n : ℝ) ≤ (p : ℝ)

def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ n - Nat.sqrt n ≤ p ∧ p ≤ n

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  rcases h2 with ⟨N, hN⟩
  unfold OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1.H1
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨p, hp, hlo, hhi⟩
  exact ⟨p, hp, h1 n p hlo hhi, hhi⟩

end OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H1_R1
