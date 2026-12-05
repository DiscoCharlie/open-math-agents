import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3

namespace OMA.R_Erdos564_erdos_564_R1_H1_R3_H2_R1

open Filter

def H1 : Prop :=
  (∃ d K : ℕ, 1 ≤ d ∧ 3 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    ∃ f : Finset (Fin (2 ^ (2 ^ (k / d)))) → Fin 3,
      ∀ S : Finset (Fin (2 ^ (2 ^ (k / d)))), S.card = k →
        ∀ b : Fin 3, ∃ e : Finset (Fin (2 ^ (2 ^ (k / d)))), e ⊆ S ∧ e.card = 3 ∧ f e ≠ b) →
  ∃ d : ℕ, 0 < d ∧ ∀ᶠ k : ℕ in atTop,
    ¬ (∀ f : Finset (Fin (2 ^ (2 ^ (k / d)))) → Fin 3,
      ∃ S : Finset (Fin (2 ^ (2 ^ (k / d)))), S.card = k ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin (2 ^ (2 ^ (k / d)))), e ⊆ S → e.card = 3 → f e = b)

def H2 : Prop :=
  ∃ d K : ℕ, 1 ≤ d ∧ 3 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    ∃ f : Finset (Fin (2 ^ (2 ^ (k / d)))) → Fin 3,
      ∀ S : Finset (Fin (2 ^ (2 ^ (k / d)))), S.card = k →
        ∀ b : Fin 3, ∃ e : Finset (Fin (2 ^ (2 ^ (k / d)))), e ⊆ S ∧ e.card = 3 ∧ f e ≠ b

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R1_H1_R3.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos564_erdos_564_R1_H1_R3_H2_R1
