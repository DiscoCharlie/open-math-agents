import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1

open Erdos3 Filter Real Asymptotics

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1

def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (D M N₀ : ℕ), 1 ≤ D → 1 ≤ M →
    (∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
      (f N : ℝ) ≤ (M : ℝ) * ((N : ℝ) * exp (-(log (log N) ^ ((1 : ℝ) / (D : ℝ)))))) →
    (fun N ↦ (f N : ℝ)) =O[atTop] fun N : ℕ ↦
      (N : ℝ) * exp (-(log (log N) ^ ((1 : ℝ) / (D : ℝ))))

def H2 : Prop :=
  ∀ l : ℕ, 5 ≤ l → ∃ D M N₀ : ℕ, 1 ≤ D ∧ 1 ≤ M ∧
    ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
      (r l N : ℝ) ≤ (M : ℝ) * ((N : ℝ) * exp (-(log (log N) ^ ((1 : ℝ) / (D : ℝ)))))

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_gowers_R1.H1 := by
  intro h1 h2
  intro l hl
  rcases h2 l hl with ⟨D, M, N₀, hD, hM, hbound⟩
  exact ⟨1 / (D : ℝ), by positivity, h1 (r l) D M N₀ hD hM hbound⟩

end OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1
