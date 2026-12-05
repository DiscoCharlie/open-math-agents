import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1

namespace OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  (∀ P : ℕ → Prop, (∃ j : ℕ, 100 ≤ j ∧ P j) → ∀ J : ℕ, J ≤ 100 → ∃ j ≥ J, P j) ∧
  (∀ j : ℕ, 2 * 2 ^ (4 * j) = 2 ^ (4 * j + 1) ∧ 2 ^ (6 * j) = 2 ^ (4 * j) * 2 ^ (2 * j))

def H2 : Prop :=
  ∃ j : ℕ, 100 ≤ j ∧ Erdos687.Y (2 ^ (4 * j + 1)) < 2 ^ (4 * j) * 2 ^ (2 * j)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2
  rcases h1 with ⟨hdrop, hpow⟩
  apply hdrop (fun j => Erdos687.Y (2 * 2 ^ (4 * j)) < 2 ^ (6 * j))
  rcases h2 with ⟨j, hj, hlt⟩
  rcases hpow j with ⟨h1p, h2p⟩
  exact ⟨j, hj, by rwa [h1p, h2p]⟩

end OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1_H1_R1
