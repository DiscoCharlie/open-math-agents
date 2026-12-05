import OMAReductions.R_Erdos595_erdos_595_R3_H1_R2

open SimpleGraph

namespace OMA.R_Erdos595_erdos_595_R3_H1_R2_H2_R1

def H1 : Prop :=
  ∀ (U : Type) (G : SimpleGraph U) (c : U → U → ℕ) (R : Set U) (P : Set ℕ),
    P.Infinite →
    (∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ P →
      ¬ ∃ d : U → ℕ, (∀ x ∈ R, d x ∈ s) ∧
        ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y)) →
    R.Infinite ∧ ∀ p ∈ P, ∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ c x y = p

def H2 : Prop :=
  (∃ (U : Type) (G : SimpleGraph U), G.CliqueFree 4 ∧
    ∀ c : U → U → ℕ, (∀ x y, c x y = c y x) →
      (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
      ∃ (R : Set U) (P : Set ℕ),
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) ∧
        R.Infinite ∧
        P.Infinite ∧
        (∀ p ∈ P, ∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ c x y = p) ∧
        ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ P →
          ¬ ∃ d : U → ℕ, (∀ x ∈ R, d x ∈ s) ∧
            ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y)) →
  ∃ (W : Type) (H : SimpleGraph W), H.CliqueFree 4 ∧
    ∀ c : W → W → ℕ, (∀ x y, c x y = c y x) →
      (∀ x y z, H.Adj x y → H.Adj x z → H.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
      ∃ R : Set W,
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, H.Adj x y → H.Adj x z → ¬ H.Adj y z) ∧
        ¬ ∃ d : W → ℕ, ∀ x ∈ R, ∀ y ∈ R, H.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

theorem main : H1 → H2 → OMA.R_Erdos595_erdos_595_R3_H1_R2.H2 := by
  intro h1 h2
  intro hprem
  apply h2
  rcases hprem with ⟨U, G, hcf, hall⟩
  refine ⟨U, G, hcf, fun c hsym htri => ?_⟩
  rcases hall c hsym htri with ⟨R, P, hRtf, hPinf, hfin⟩
  rcases h1 U G c R P hPinf hfin with ⟨hRinf, hcov⟩
  exact ⟨R, P, hRtf, hRinf, hPinf, hcov, hfin⟩

end OMA.R_Erdos595_erdos_595_R3_H1_R2_H2_R1
