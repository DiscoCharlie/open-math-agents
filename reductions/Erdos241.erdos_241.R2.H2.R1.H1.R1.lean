import OMAReductions.R_Erdos241_erdos_241_R2_H2_R1

namespace OMA.R_Erdos241_erdos_241_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, k ≤ 2 ^ j ∧
    ∀ N F : ℕ, (2 ^ j) ^ 3 * N ≤ (2 ^ j + 1) ^ 3 * F →
      k ^ 3 * N ≤ (k + 1) ^ 3 * F

def H2 : Prop :=
  ∀ j : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (2 ^ j) ^ 3 * N ≤ (2 ^ j + 1) ^ 3 * Erdos241.f N 3 ^ 3

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R2_H2_R1.H1 := by
  intro h1 h2 k hk
  rcases h1 k hk with ⟨j, _, himp⟩
  rcases h2 j with ⟨M, hM⟩
  exact ⟨M, fun N hN => himp N (Erdos241.f N 3 ^ 3) (hM N hN)⟩

end OMA.R_Erdos241_erdos_241_R2_H2_R1_H1_R1
