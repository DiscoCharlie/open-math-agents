import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1

namespace OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  (∀ J : ℕ, ∃ k : ℕ, J ≤ 2 ^ (k + 7)) ∧
  (∀ j : ℕ, 2 * 2 ^ (4 * j) = 2 ^ (4 * j + 1) ∧ 2 ^ (6 * j) = 2 ^ (4 * j) * 2 ^ (2 * j))

def H2 : Prop :=
  ∀ k : ℕ, ∃ j : ℕ, 2 ^ (k + 7) ≤ j ∧
    Erdos687.Y (2 ^ (4 * j + 1)) < 2 ^ (4 * j) * 2 ^ (2 * j)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 J _hJ
  rcases h1 with ⟨hdyad, hpow⟩
  rcases hdyad J with ⟨k, hk⟩
  rcases h2 k with ⟨j, hj, hlt⟩
  rcases hpow j with ⟨h1p, h2p⟩
  exact ⟨j, le_trans hk hj, by rwa [h1p, h2p]⟩

end OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1_H2_R1
