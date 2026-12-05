import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1

open ArithmeticFunction.sigma Finset
open scoped Classical

namespace OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (L U : ℕ) (S : Finset ℕ), 25 ≤ L → S.Nonempty → S ⊆ Icc L U → 24 < L ∧ L ≤ U

def H2 : Prop :=
  ∃ (L U T : ℕ) (S : Finset ℕ), 25 ≤ L ∧ S.Nonempty ∧ S ⊆ Icc L U ∧
    (∀ n ∈ S, ∀ k : ℕ, 0 < k → k ≤ n → k ≤ T →
      (k + 3) ^ 6 ≤ 139 ^ 6 * (n - k) → σ 0 (n - k) ≤ k + 2) ∧
    (∑ m ∈ range (U + 1),
      (min U (m + σ 0 m - 3) + 1 - max L (m + T + 1))) < S.card

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨L, U, T, S, h25, hne, hsub, hsig, hsum⟩
  exact ⟨L, U, T, S, (h1 L U S h25 hne hsub).1, hsub, hsig, hsum⟩

end OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R1
