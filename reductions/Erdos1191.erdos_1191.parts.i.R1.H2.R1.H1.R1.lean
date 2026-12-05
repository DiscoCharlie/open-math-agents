import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R1

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (K : ℕ) (S : Finset ℕ), (↑S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) → S.card ≤ 2 ^ K

def H2 : Prop :=
  ∀ L R₀ : ℕ, 16 ≤ R₀ → R₀ ≤ 85 → 1 ≤ L →
    ∃ K : ℕ, 2 * R₀ + L ≤ K ∧
      ∀ S : Finset ℕ, S.Nonempty → S.card ≤ 2 ^ K →
        (↑S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) → IsSidon (↑S : Set ℕ) →
        ∃ R ∈ Set.Icc R₀ (2 * R₀),
          2 ^ L * (S.filter (fun a => 2 ^ R < a ∧ a ≤ 2 ^ (R + L))).card ^ 2 * (R + L) ≤
            2 ^ (R + L)

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R1.H1 := by
  intro h1 h2 L R₀ hlo hhi hL
  rcases h2 L R₀ hlo hhi hL with ⟨K, hK, hbody⟩
  refine ⟨K, hK, fun S hsub hsid => ?_⟩
  by_cases hne : S.Nonempty
  · exact hbody S hne (h1 K S hsub) hsub hsid
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨R₀, ⟨le_rfl, by omega⟩, ?_⟩
    simp

end OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R1_H1_R1
