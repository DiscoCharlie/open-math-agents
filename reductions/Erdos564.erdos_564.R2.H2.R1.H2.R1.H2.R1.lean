import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1_H2_R1

namespace OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∃ C K : ℕ, 1 ≤ C ∧ ∀ k : ℕ, K ≤ k → ∀ m : ℕ, k ≤ m →
    (∀ f : Finset (Fin m) → Fin 3,
      ∃ S : Finset (Fin m), S.card = k ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), k ≤ C * S.card ∧
        ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
  ∃ C K : ℕ, 1 ≤ C ∧ ∀ k : ℕ, K ≤ k → ∀ m : ℕ,
    (∀ f : Finset (Fin m) → Fin 3,
      ∃ S : Finset (Fin m), S.card = k ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∃ l : ℕ, k ≤ C * l ∧
      ∀ f : Finset (Fin m) → Fin 4,
        ∃ S : Finset (Fin m), l ≤ S.card ∧
          ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b

def H2 : Prop :=
  ∃ C K : ℕ, 1 ≤ C ∧ ∀ k : ℕ, K ≤ k → ∀ m : ℕ, k ≤ m →
    (∀ f : Finset (Fin m) → Fin 3,
      ∃ S : Finset (Fin m), S.card = k ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), k ≤ C * S.card ∧
        ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1_H2_R1
