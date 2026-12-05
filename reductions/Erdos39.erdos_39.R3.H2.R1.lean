import OMAReductions.R_Erdos39_erdos_39_R3

namespace OMA.R_Erdos39_erdos_39_R3_H2_R1

def H1 : Prop :=
  ∀ A : Set ℕ,
    (∀ j : ℕ, ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      N ^ (2 ^ (j + 2) - 2) ≤ C ^ (2 * 2 ^ (j + 2)) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * 2 ^ (j + 2))) →
    A.Infinite ∧ ∀ k : ℕ, 2 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      N ^ (k - 2) ≤ C ^ (2 * k) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * k)

def H2 : Prop :=
  ∃ A : Set ℕ, IsSidon A ∧
    ∀ j : ℕ, ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      N ^ (2 ^ (j + 2) - 2) ≤ C ^ (2 * 2 ^ (j + 2)) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * 2 ^ (j + 2))

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R3.H2 := by
  intro h1 h2
  rcases h2 with ⟨A, hSidon, hdyad⟩
  rcases h1 A hdyad with ⟨hInf, hall⟩
  exact ⟨A, hInf, hSidon, hall⟩

end OMA.R_Erdos39_erdos_39_R3_H2_R1
