import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1_H2_R1

namespace OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k m : ℕ,
    (∀ f : Finset (Fin m) → Fin 3, ∃ S : Finset (Fin m), S.card = k ∧
      ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    k ≤ m

def H2 : Prop :=
  ∃ D K : ℕ, 1 ≤ D ∧ 1 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ m : ℕ, k ≤ m →
    (∀ f : Finset (Fin m) → Fin 3, ∃ S : Finset (Fin m), S.card = k ∧
      ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∃ r : ℕ, k ≤ D * r ∧
      ∀ g : Finset (Fin m) → Fin 4, ∃ S : Finset (Fin m), S.card = r ∧
        ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → g e = b

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨D, K, hD, _hK, hbody⟩
  refine ⟨D, K, hD, fun k hk m h3 => ?_⟩
  exact hbody k hk m (h1 k m h3) h3

end OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1_H2_R1
