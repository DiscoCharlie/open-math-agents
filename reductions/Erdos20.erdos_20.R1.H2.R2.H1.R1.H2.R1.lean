import OMAReductions.R_Erdos20_erdos_20_R1_H2_R2_H1_R1

namespace OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ L : ℕ, ∃ k : ℕ, L ≤ 2 ^ k

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ D : ℕ, 1 ≤ D ∧ ∀ k : ℕ, ∃ N : ℕ, 2 ^ k ≤ N ∧
    ∀ μ : Fin N → ℕ, (∑ a : Fin N, μ a = N) →
      ∀ V : Finset (Fin N → Fin N), V.Nonempty →
        (∀ v ∈ V, ∀ a : Fin N,
          (Finset.univ.filter (fun j : Fin N => v j = a)).card = μ a) →
        (∀ w : Fin r → Fin N → Fin N, (∀ i, w i ∈ V) →
          (∀ j, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
          ∀ a b, w a = w b) → V.card ≤ D ^ N

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 r hr
  rcases h2 r hr with ⟨D, hD, hbody⟩
  refine ⟨D, hD, fun L => ?_⟩
  rcases h1 L with ⟨k, hk⟩
  rcases hbody k with ⟨N, hN, hV⟩
  refine ⟨N, le_trans hk hN, fun μ hμ V hfreq hsf => ?_⟩
  by_cases hne : V.Nonempty
  · exact hV μ hμ V hne hfreq hsf
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact Nat.zero_le _

end OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1
