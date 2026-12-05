import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1

namespace OMA.R_Erdos564_erdos_564_R2_H2_R1_H1_R1

open Filter Combinatorics

def H1 : Prop :=
  (∃ D N : ℕ, 1 ≤ D ∧ 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ f : Finset (Fin (hypergraphRamsey 3 n)) → Fin 3,
      ∃ S : Finset (Fin (hypergraphRamsey 3 n)), n ≤ D * S.card ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin (hypergraphRamsey 3 n)),
          e ⊆ S → e.card = 3 → f e = b) →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, c * n ≤ k ∧
    ∀ f : Finset (Fin (hypergraphRamsey 3 n)) → Fin 3,
      ∃ S : Finset (Fin (hypergraphRamsey 3 n)), k ≤ S.card ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin (hypergraphRamsey 3 n)),
          e ⊆ S → e.card = 3 → f e = b

def H2 : Prop :=
  ∃ D N : ℕ, 1 ≤ D ∧ 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ f : Finset (Fin (hypergraphRamsey 3 n)) → Fin 3,
      ∃ S : Finset (Fin (hypergraphRamsey 3 n)), n ≤ D * S.card ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin (hypergraphRamsey 3 n)),
          e ⊆ S → e.card = 3 → f e = b

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R2_H2_R1.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos564_erdos_564_R2_H2_R1_H1_R1
