import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1

open Filter

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ δ : ℝ, (1 : ℝ) / 2 < δ → δ ≤ (21 : ℝ) / 40 →
    (∃ k : ℕ, (1 : ℝ) / 2 + 1 / (2 : ℝ) ^ (k + 5) ≤ δ) ∧
    ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ δ / 8 ∧ (n : ℝ) ^ δ / 8 < (n : ℝ)) ∧
  (∀ P : ℕ → Prop, (∀ᶠ n : ℕ in atTop, 1 ≤ n → P n) → ∃ K : ℕ, ∀ n : ℕ, K ≤ n → P n)

def H2 : Prop :=
  ∀ k : ℕ, ∀ δ : ℝ, (1 : ℝ) / 2 + 1 / (2 : ℝ) ^ (k + 5) ≤ δ → δ ≤ (21 : ℝ) / 40 →
    ∀ᶠ n : ℕ in atTop, 1 ≤ n → 0 < (n : ℝ) ^ δ / 8 → (n : ℝ) ^ δ / 8 < (n : ℝ) →
      (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 δ hδ1 hδ2
  rcases h1 with ⟨hinfo, hev⟩
  rcases hinfo δ hδ1 hδ2 with ⟨⟨k, hk⟩, hbounds⟩
  apply hev
  filter_upwards [h2 k δ hk hδ2] with n hn hn1
  rcases hbounds n hn1 with ⟨hpos, hlt⟩
  exact hn hn1 hpos hlt

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H2_R1
